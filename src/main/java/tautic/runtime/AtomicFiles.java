package tautic.runtime;

import java.util.concurrent.*;
import java.util.function.Function;
import java.io.IOException;
import java.io.BufferedReader;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.file.StandardOpenOption;
import java.util.function.BiFunction;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;

/** Shared by the interpreter and standalone JARs. Requires a local directory
 * controlled by the caller. Atomic publication does not imply crash durability. */
public final class AtomicFiles {
    private AtomicFiles() {}

    // Readers may overlap. All file mutations (including compare/replace)
    // are exclusive with respect to every path, including filesystem aliases.
    private static final java.util.concurrent.locks.ReentrantReadWriteLock files =
        new java.util.concurrent.locks.ReentrantReadWriteLock(true);

    public static <T> T access(boolean writing, java.util.function.Supplier<T> operation) {
        java.util.concurrent.locks.Lock lock = writing ? files.writeLock() : files.readLock();
        lock.lock();
        try {
            if (Thread.currentThread().isInterrupted()) throw new CancellationException();
            return operation.get();
        } finally { lock.unlock(); }
    }

    // Slot zero holds the error or null. Results never leave a worker until
    // the whole wave joins. A failed wave prevents all subsequent launches.
    // A worker already owns one slot of the outermost group. Nested joins
    // run on that slot, including when all other workers are also joining.
    private static final ThreadLocal<Boolean> worker = new ThreadLocal<>();

    public static <T> String[] parallel(int width, java.util.List<T> tasks, Function<T,String> run) {
        if (width < 1 || width > 64) return new String[]{"width"};
        String[] out = new String[tasks.size()+1];
        if (tasks.isEmpty()) return out;
        if (worker.get() != null) {
            int i = 0;
            try {
                for (T task : tasks) {
                    if (Thread.currentThread().isInterrupted()) { out[0] = "cancel"; break; }
                    out[i+1] = run.apply(task);
                    ++i;
                }
            } catch (RuntimeException e) {
                out[0] = "child:" + i + ":" + e.getMessage();
            }
            return out;
        }
        ExecutorService pool = Executors.newFixedThreadPool(Math.min(width, tasks.size()));
        CompletionService<Void> done = new ExecutorCompletionService<>(pool);
        boolean interrupted = false;
        try {
            for (int start = 0; start < tasks.size();) {
                int count = Math.min(width, tasks.size()-start);
                for (int i = 0; i < count; i++) {
                    final int index = start+i;
                    done.submit(() -> {
                        worker.set(true);
                        try { out[index+1] = run.apply(tasks.get(index)); }
                        catch (RuntimeException e) {
                            throw new RuntimeException("child:" + index + ":" + e.getMessage(), e);
                        } finally {
                            worker.remove();
                        }
                        return null;
                    });
                }
                for (int i = 0; i < count; i++) done.take().get();
                start += count;
            }
        } catch (RejectedExecutionException e) {
            out[0] = "worker";
        } catch (ExecutionException e) {
            out[0] = e.getCause().getMessage();
            if (out[0] == null) out[0] = "worker";
        } catch (InterruptedException e) {
            interrupted = true;
        } finally {
            pool.shutdownNow();
            while (!pool.isTerminated()) {
                try { pool.awaitTermination(1, TimeUnit.DAYS); }
                catch (InterruptedException e) { interrupted = true; }
            }
            if (interrupted) {
                out[0] = "cancel";
                Thread.currentThread().interrupt();
            }
        }
        return out;
    }

    // Each descriptor is (number of consecutive tasks, maximum in flight).
    // The existing executor owns cancellation, nested I/O and the final join.
    public static <T> String[] dispatch(int width, java.util.List<T> tasks,
            java.util.List<int[]> limits, Function<T,String> run) {
        if (limits.isEmpty()) return parallel(width, tasks, run);
        int groups = limits.size(), total = 0, capacity = 0;
        int[] next = new int[groups], end = new int[groups], active = new int[groups];
        int[] cap = new int[groups], cursor = {0};
        for (int g = 0; g < groups; ++g) {
            int[] spec = limits.get(g);
            if (spec[0] < 1 || spec[0] > tasks.size() - total || spec[1] < 1 || spec[1] > 64)
                return new String[]{"width"};
            next[g] = total;
            end[g] = total += spec[0];
            cap[g] = spec[1];
            capacity += Math.min(spec[0], spec[1]);
        }
        if (total != tasks.size() || width < 1 || width > 64) return new String[]{"width"};
        String[] result = new String[total + 1];
        int workers = worker.get() == null ? Math.min(width, capacity) : 1;
        String[] status = parallel(workers, java.util.Collections.nCopies(workers, 0), ignored -> {
            while (!Thread.currentThread().isInterrupted()) {
                int index, group;
                synchronized (cursor) {
                    if (result[0] != null) return "";
                    group = cursor[0];
                    while (next[group] == end[group] || active[group] == cap[group]) {
                        group = (group + 1) % groups;
                        // Every future vacancy has a running worker to refill it.
                        if (group == cursor[0]) return "";
                    }
                    cursor[0] = (group + 1) % groups;
                    index = next[group]++;
                    ++active[group];
                }
                try {
                    result[index+1] = run.apply(tasks.get(index));
                } catch (RuntimeException failure) {
                    synchronized (cursor) {
                        if (result[0] == null) result[0] = "child:" + index + ":" + failure.getMessage();
                    }
                    throw failure;
                } finally {
                    synchronized (cursor) { --active[group]; }
                }
            }
            throw new CancellationException();
        });
        if (result[0] == null || "cancel".equals(status[0])) result[0] = status[0];
        return result;
    }

    // Each child owns one file and a bounded mailbox. Boolean.TRUE signals EOF.
    private static String scan(String name, BlockingQueue<Object> queue, String[] state,
                               BiFunction<String,String,String> step) throws InterruptedException {
        String error = "read:" + name;
        try {
            Path path = Path.of(name);
            if (!Files.isRegularFile(path)) throw new IOException();
            try (var input = new java.io.BufferedInputStream(Files.newInputStream(path))) {
                byte[] bytes = new byte[65536];
                var decoder = java.nio.charset.StandardCharsets.UTF_8.newDecoder();
                int n = 0;
                for (;;) {
                    if (Thread.currentThread().isInterrupted()) throw new InterruptedException();
                    int c = input.read();
                    if (c == 0) throw new IOException();
                    if (c < 0 && n == 0) break;
                    if (c == '\n' || c < 0) {
                        if (c == '\n' && n > 0 && bytes[n-1] == '\r') --n;
                        String line = decoder.decode(java.nio.ByteBuffer.wrap(bytes, 0, n)).toString();
                        if (queue != null) queue.put(line);
                        else {
                            state[0] = step.apply(state[0], line);
                            if (state[0] == null) return "stop:" + name;
                        }
                        if (c < 0) break;
                        n = 0;
                    } else {
                        if (n == bytes.length) {
                            error = "line:" + name;
                            throw new IOException();
                        }
                        bytes[n++] = (byte)c;
                    }
                }
            }
            return null;
        } catch (IOException | java.nio.file.InvalidPathException | SecurityException e) {
            return error;
        }
    }

    // Only the parent calls step, in input order, even if later children finish first.
    public static String[] streamGroup(java.util.List<String> paths, int width, String seed,
                                       BiFunction<String, String, String> step) {
        if (width < 1 || width > 64) return new String[]{null, "width"};
        if (worker.get() != null) {
            String[] state = { seed, null };
            try {
                for (String name : paths) {
                    String error = scan(name, null, state, step);
                    if (error != null) return new String[]{null, error};
                }
                return state;
            } catch (InterruptedException stop) {
                Thread.currentThread().interrupt();
                return new String[]{null, "cancel"};
            }
        }
        ExecutorService pool = Executors.newFixedThreadPool(width);
        String error = null;
        boolean interrupted = false;
        try {
            batches: for (int base = 0; base < paths.size(); base += width) {
                var queues = new java.util.ArrayList<BlockingQueue<Object>>();
                for (int i = base; i < paths.size() && i - base < width; ++i) {
                    String path = paths.get(i);
                    BlockingQueue<Object> q = new ArrayBlockingQueue<>(4);
                    queues.add(q);
                    pool.execute(() -> {
                        try {
                            String failure;
                            try { failure = scan(path, q, null, null); }
                            catch (RuntimeException e) { failure = "read:" + path; }
                            q.put(failure == null ? Boolean.TRUE : new IOException(failure));
                        } catch (InterruptedException stop) { Thread.currentThread().interrupt(); }
                    });
                }
                for (int i = 0; i < queues.size(); ++i) {
                    for (;;) {
                        Object item = queues.get(i).take();
                        if (item == Boolean.TRUE) break;
                        if (item instanceof IOException ex) { error = ex.getMessage(); break batches; }
                        seed = step.apply(seed, (String)item);
                        if (seed == null) { error = "stop:" + paths.get(base + i); break batches; }
                    }
                }
            }
        } catch (InterruptedException stop) {
            interrupted = true;
        } finally {
            pool.shutdownNow();
            while (!pool.isTerminated()) {
                try { pool.awaitTermination(1, TimeUnit.DAYS); }
                catch (InterruptedException stop) { interrupted = true; }
            }
            if (interrupted) Thread.currentThread().interrupt();
        }
        if (interrupted) error = "cancel";
        return new String[]{error == null ? seed : null, error};
    }

    public static String[] readBoth(String left, String right) {
        return readBoth(left, right, path -> {
            Path file = Path.of(path);
            if (!Files.isRegularFile(file)) return null;
            try (BufferedReader in = Files.newBufferedReader(file)) {
                StringBuilder text = new StringBuilder();
                char[] chunk = new char[8192];
                while (!Thread.currentThread().isInterrupted()) {
                    int count = in.read(chunk);
                    if (count < 0) return text.toString();
                    for (int i = 0; i < count; i++) if (chunk[i] == 0) return null;
                    text.append(chunk, 0, count);
                }
            } catch (IOException failure) {
                return null;
            }
            return null;
        });
    }

    // A separate executor bounds each scope to two children. Termination,
    // not just Future cancellation, is the barrier before the parent resumes.
    public static String[] readBoth(String left, String right, Function<String, String> reader) {
        if (worker.get() != null) {
            try {
                String a = reader.apply(left);
                if (a == null || Thread.currentThread().isInterrupted()) return null;
                String b = reader.apply(right);
                return b == null ? null : new String[]{a,b};
            } catch (RuntimeException failure) {
                return null;
            }
        }
        ExecutorService pool = Executors.newFixedThreadPool(2);
        boolean interrupted = false;
        String[] result = new String[2];
        boolean success = false;
        try {
            CompletionService<Integer> done = new ExecutorCompletionService<>(pool);
            done.submit(() -> { result[0] = reader.apply(left); return 0; });
            done.submit(() -> { result[1] = reader.apply(right); return 1; });
            success = result[done.take().get()] != null && result[done.take().get()] != null;
        } catch (InterruptedException stop) {
            interrupted = true;
        } catch (ExecutionException failed) {
            if (failed.getCause() instanceof Error fatal) throw fatal;
        } finally {
            pool.shutdownNow();
            while (!pool.isTerminated()) {
                try { pool.awaitTermination(1, TimeUnit.DAYS); }
                catch (InterruptedException stop) { interrupted = true; }
            }
            if (interrupted) Thread.currentThread().interrupt();
        }
        return success && !interrupted ? result : null;
    }

    // Null signals a read error or cancellation. No handle escapes the callback.
    public static String foldLines(String name, String seed, BiFunction<String, String, String> step) {
        try (BufferedReader input = Files.newBufferedReader(Path.of(name))) {
            StringBuilder line = new StringBuilder();
            String acc = seed;
            for (;;) {
                if (Thread.currentThread().isInterrupted()) return null;
                int ch = input.read();
                if (ch == 0) return null;
                if (ch < 0) return line.isEmpty() ? acc : step.apply(acc, line.toString());
                if (ch != '\n') { line.append((char)ch); continue; }
                int n = line.length();
                if (n > 0 && line.charAt(n - 1) == '\r') line.setLength(n - 1);
                acc = step.apply(acc, line.toString());
                if (acc == null) return null;
                line.setLength(0);
            }
        } catch (IOException | java.nio.file.InvalidPathException | SecurityException failure) {
            return null;
        }
    }

    // Cooperating writers keep the sibling lock file. Unlinking it would allow
    // a second process to lock a different inode. Also serialize same-JVM calls.
    public static synchronized int compareReplace(String name, String expected, String content) {
        int result = -1;
        try (FileChannel channel = FileChannel.open(Path.of(name + ".tautic.lock"),
                StandardOpenOption.CREATE, StandardOpenOption.WRITE);
             FileLock lock = channel.lock()) {
            if (!Files.readString(Path.of(name)).equals(expected)) return 0;
            if (!Thread.currentThread().isInterrupted() && replace(name, content)) result = 1;
        } catch (IOException | RuntimeException failure) {
            // A failure closing the lock cannot undo a successful publication.
        }
        return result;
    }

    public static boolean replace(String name, String content) {
        return stage(name, content, false);
    }

    // Private temporary files can be populated concurrently. Only the final
    // publication conflicts with other operations on the destination.
    public static boolean parallelReplace(String name, String content) {
        return stage(name, content, true);
    }

    private static boolean stage(String name, String content, boolean shared) {
        Path pending = null;
        try {
            if (name.isEmpty()) return false;
            Path destination = Path.of(name).toAbsolutePath();
            Path parent = destination.getParent();
            if (parent == null) return false;
            pending = Files.createTempFile(parent, ".tautic-", ".tmp");
            Files.writeString(pending, content);
            if (shared) files.writeLock().lock();
            try {
                if (shared && Thread.currentThread().isInterrupted()) return false;
                Files.move(pending, destination, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
            } finally {
                if (shared) files.writeLock().unlock();
            }
            pending = null;
            return true;
        } catch (IOException | RuntimeException failure) {
            // Never fall back to truncating the destination.
            return false;
        } finally {
            if (pending != null) {
                try {
                    Files.deleteIfExists(pending);
                } catch (IOException | RuntimeException ignored) {
                    // Best effort if the directory became inaccessible.
                }
            }
        }
    }
}
