package tautic.runtime;

import java.io.IOException;
import java.net.BindException;
import java.net.ConnectException;
import java.net.Inet4Address;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.NoRouteToHostException;
import java.net.StandardSocketOptions;
import java.net.UnknownHostException;
import java.nio.ByteBuffer;
import java.nio.channels.CancelledKeyException;
import java.nio.channels.ClosedChannelException;
import java.nio.channels.ClosedSelectorException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicLong;

/** TCP sockets by number. The results are those of {@code net.c} for native programs. */
final class Sockets {
  private static final int ROOM = 65536;
  private static final ConcurrentHashMap<Long, SelectableChannel> OPEN = new ConcurrentHashMap<>();
  private static final ConcurrentHashMap<Long, Tls> PRIVATE = new ConcurrentHashMap<>();
  private static final ConcurrentHashMap<Long, Dial> DIALS = new ConcurrentHashMap<>();
  /** The selectors of `ready` that wait for a dialed connection, too. */
  private static final Set<Selector> WAITING = ConcurrentHashMap.newKeySet();
  /** What the listeners with TLS give to their connections. */
  private static final ConcurrentHashMap<Long, javax.net.ssl.SSLContext> SERVERS = new ConcurrentHashMap<>();
  private static final AtomicLong NEXT = new AtomicLong(1);

  private Sockets() {}

  static final class Failure extends Exception {
    private static final long serialVersionUID = 1;
    final String reason;
    Failure(String reason) { super(reason, null, false, false); this.reason = reason; }
  }

  static String reason(IOException e) {
    String text = String.valueOf(e.getMessage()).toLowerCase(java.util.Locale.ROOT);
    if (e instanceof UnknownHostException) return "unknown host";
    if (e instanceof NoRouteToHostException || text.contains("unreachable")) return "unreachable";
    if (e instanceof ClosedChannelException) return "closed";
    if (text.contains("permission denied") || text.contains("access permissions")) return "denied";
    if (text.contains("timed out")) return "timeout";
    if (text.contains("cannot assign") || text.contains("can't assign") || text.contains("not valid in its context")) return "failed";
    if (e instanceof BindException) return "in use";
    if (e instanceof ConnectException) return "refused";
    if (text.contains("reset") || text.contains("broken pipe") || text.contains("abort")) return "closed";
    return "failed";
  }

  private static long until(long wait) { return wait > 0 && wait < 1L << 50 ? System.nanoTime() / 1_000_000 + wait : Long.MAX_VALUE; }

  /** Waits until the channel is ready. The selector also ends its wait when the thread is interrupted. */
  private static void await(Selector selector, long until) throws IOException, Failure {
    if (Thread.currentThread().isInterrupted()) throw new Failure("closed");
    long left = until == Long.MAX_VALUE ? 0 : until - System.nanoTime() / 1_000_000;
    if (until != Long.MAX_VALUE && left <= 0) throw new Failure("timeout");
    selector.select(left);
    selector.selectedKeys().clear();
    // Closing the channel cancels its key.
    if (selector.keys().isEmpty()) throw new Failure("closed");
  }

  private static void check(String host, long port) throws Failure {
    if (port < 0 || port > 65535 || host.isEmpty() || host.indexOf(0) >= 0) throw new Failure("invalid");
    if (host.length() >= 256 || !host.chars().allMatch(c -> c < 128)) throw new Failure("unknown host");
  }

  private static String[] opened(SelectableChannel channel, String second) {
    long id = NEXT.getAndIncrement();
    OPEN.put(id, channel);
    return new String[] { Long.toString(id), second };
  }

  private static String[] connected(SocketChannel channel) throws IOException {
    channel.configureBlocking(false);
    channel.setOption(StandardSocketOptions.TCP_NODELAY, true);
    return opened(channel, peer(channel));
  }

  private static String peer(SocketChannel channel) throws IOException {
    String peer = ((InetSocketAddress) channel.getRemoteAddress()).getAddress().getHostAddress();
    int zone = peer.indexOf('%');
    return zone < 0 ? peer : peer.substring(0, zone);
  }

  static String[] connect(String host, long port, long wait) throws IOException, Failure {
    long until = until(wait);
    if (port == 0) throw new Failure("invalid");
    check(host, port);
    try (Selector selector = Selector.open()) {
      return connected(reach(host, port, until, selector));
    }
  }

  /** A connection to one of the addresses of the host. */
  private static SocketChannel reach(String host, long port, long until, Selector selector) throws IOException, Failure {
    String reason = "unknown host";
    for (InetAddress address : InetAddress.getAllByName(host)) {
      SocketChannel channel = SocketChannel.open();
      try {
        channel.configureBlocking(false);
        if (!channel.connect(new InetSocketAddress(address, (int) port))) {
          channel.register(selector, SelectionKey.OP_CONNECT);
          while (!channel.finishConnect()) await(selector, until);
        }
        return channel;
      } catch (IOException e) {
        channel.close();
        reason = reason(e);
      } catch (Failure e) {
        channel.close();
        reason = e.reason;
      } catch (ClosedSelectorException e) {
        channel.close();
        throw new Failure("closed");
      }
    }
    throw new Failure(reason);
  }

  static String[] listen(String host, long port) throws IOException, Failure {
    check(host, port);
    InetAddress[] all = InetAddress.getAllByName(host);
    InetAddress address = Arrays.stream(all).filter(a -> a instanceof Inet4Address).findFirst().orElse(all[0]);
    ServerSocketChannel channel = ServerSocketChannel.open();
    try {
      channel.configureBlocking(false);
      if (!System.getProperty("os.name", "").startsWith("Windows")) channel.setOption(StandardSocketOptions.SO_REUSEADDR, true);
      channel.bind(new InetSocketAddress(address, (int) port), 1024);
      return opened(channel, Integer.toString(((InetSocketAddress) channel.getLocalAddress()).getPort()));
    } catch (IOException e) {
      channel.close();
      throw e;
    }
  }

  private static <T extends SelectableChannel> T find(long id, Class<T> kind) throws Failure {
    SelectableChannel channel = OPEN.get(id);
    if (channel == null) throw new Failure(DIALS.containsKey(id) ? "failed" : "closed");
    if (!kind.isInstance(channel)) throw new Failure("failed");
    return kind.cast(channel);
  }

  static String[] accept(long id, long wait) throws IOException, Failure {
    long until = until(wait);
    ServerSocketChannel listener = find(id, ServerSocketChannel.class);
    try (Selector selector = Selector.open()) {
      listener.register(selector, SelectionKey.OP_ACCEPT);
      while (true) {
        SocketChannel channel = listener.accept();
        if (channel != null) {
          String[] opened = connected(channel);
          var server = SERVERS.get(id);
          if (server != null) PRIVATE.put(Long.parseLong(opened[0]), new Tls(channel, server));
          return opened;
        }
        await(selector, until);
      }
    } catch (ClosedSelectorException e) {
      throw new Failure("closed");
    }
  }

  static byte[] receive(long id, long limit, long wait) throws IOException, Failure {
    long until = until(wait);
    if (limit < 1) throw new Failure("invalid");
    SocketChannel channel = find(id, SocketChannel.class);
    Tls tls = PRIVATE.get(id);
    if (tls != null) {
      byte[] bytes = tls.receive((int) Math.min(limit, ROOM));
      if (bytes == null) try (Selector selector = Selector.open()) {
        channel.register(selector, SelectionKey.OP_READ);
        while ((bytes = tls.receive((int) Math.min(limit, ROOM))) == null) await(selector, until);
      }
      return bytes;
    }
    ByteBuffer room = ByteBuffer.allocate((int) Math.min(limit, ROOM));
    int n = channel.read(room);
    if (n == 0) try (Selector selector = Selector.open()) {
      channel.register(selector, SelectionKey.OP_READ);
      while ((n = channel.read(room)) == 0) await(selector, until);
    }
    return Arrays.copyOf(room.array(), Math.max(n, 0));
  }

  static void send(long id, byte[] bytes, long wait) throws IOException, Failure {
    long until = until(wait);
    SocketChannel channel = find(id, SocketChannel.class);
    Tls tls = PRIVATE.get(id);
    if (tls != null) {
      int at = tls.send(bytes, 0);
      if (at < bytes.length) try (Selector selector = Selector.open()) {
        while ((at += tls.send(bytes, at)) < bytes.length) {
          channel.register(selector, tls.writes());
          await(selector, until);
        }
      }
      return;
    }
    ByteBuffer rest = ByteBuffer.wrap(bytes);
    channel.write(rest);
    if (rest.hasRemaining()) try (Selector selector = Selector.open()) {
      channel.register(selector, SelectionKey.OP_WRITE);
      while (true) {
        channel.write(rest);
        if (!rest.hasRemaining()) return;
        await(selector, until);
      }
    }
  }

  static int sendSome(long id, byte[] bytes) throws IOException, Failure {
    SocketChannel channel = find(id, SocketChannel.class);
    Tls tls = PRIVATE.get(id);
    return tls != null ? tls.send(bytes, 0) : channel.write(ByteBuffer.wrap(bytes));
  }

  /** Makes a connection private. */
  static void startTls(long id, String host, String roots, long wait) throws IOException, Failure {
    long until = until(wait);
    if (host.isEmpty() || host.length() >= 256 || !host.chars().allMatch(c -> c > 0 && c < 128)) throw new Failure("invalid");
    SocketChannel channel = find(id, SocketChannel.class);
    if (PRIVATE.containsKey(id)) throw new Failure("invalid");
    Tls tls;
    try (Selector selector = Selector.open()) {
      tls = secure(channel, host, roots, until, selector);
    }
    if (PRIVATE.putIfAbsent(id, tls) != null) throw new Failure("invalid");
    if (!OPEN.containsKey(id)) PRIVATE.remove(id);
  }

  /** Makes the connections private that a listener accepts from now on. */
  static void serveTls(long id, String certificate, String key) throws Failure {
    find(id, ServerSocketChannel.class);
    SERVERS.put(id, Tls.server(certificate, key));
    if (!OPEN.containsKey(id)) SERVERS.remove(id);
  }

  private static Tls secure(SocketChannel channel, String host, String roots, long until, Selector selector) throws IOException, Failure {
    Tls tls = new Tls(channel, host, roots);
    try {
      SelectionKey key = channel.register(selector, 0);
      for (int op; (op = tls.handshake()) != 0;) {
        key.interestOps(op);
        await(selector, until);
      }
    } catch (CancelledKeyException e) {
      throw new Failure("closed");
    }
    return tls;
  }

  /** A connection that another thread makes. Nothing can interrupt the lookup of a host, so whoever asks
   *  for the state ends it when its time is over. */
  private static final class Dial implements Runnable {
    private static final ThreadPoolExecutor THREADS = new ThreadPoolExecutor(64, 64, 1, TimeUnit.SECONDS, new LinkedBlockingQueue<>(), task -> {
      Thread thread = new Thread(task);
      // The end of the program does not wait for it.
      thread.setDaemon(true);
      return thread;
    });
    static { THREADS.allowCoreThreadTimeOut(true); }

    final long id, port, until;
    final String host, roots;
    final boolean secure;
    // Closing it ends what the other thread waits for.
    final Selector selector;
    private boolean done;
    private String reason, peer;

    Dial(long id, String host, long port, boolean secure, String roots, long until) throws IOException {
      this.id = id;
      this.host = host;
      this.port = port;
      this.secure = secure;
      this.roots = roots;
      this.until = until;
      selector = Selector.open();
    }

    synchronized boolean over() {
      if (!done && until != Long.MAX_VALUE && System.nanoTime() / 1_000_000 >= until) fail("timeout");
      return done;
    }
    synchronized String reason() { return reason; }
    synchronized String peer() { return peer; }
    synchronized void fail(String why) {
      if (done) return;
      done = true;
      reason = why;
      try { selector.close(); } catch (IOException e) { /* Nobody uses it any more. */ }
      WAITING.forEach(Selector::wakeup);
    }
    /** Returns whether the program still waits for the connection. */
    private synchronized boolean keep(SocketChannel channel, Tls tls) throws IOException {
      if (over()) return false;
      channel.setOption(StandardSocketOptions.TCP_NODELAY, true);
      peer = Sockets.peer(channel);
      if (tls != null) PRIVATE.put(id, tls);
      OPEN.put(id, channel);
      done = true;
      selector.close();
      WAITING.forEach(Selector::wakeup);
      return true;
    }

    @Override public void run() {
      if (over()) return;
      SocketChannel channel = null;
      boolean kept = false;
      try {
        channel = reach(host, port, until, selector);
        kept = keep(channel, secure ? secure(channel, host, roots, until, selector) : null);
      } catch (Failure e) {
        fail(e.reason);
      } catch (IOException e) {
        fail(Sockets.reason(e));
      } catch (ClosedSelectorException e) {
        fail("closed");
      } catch (RuntimeException e) {
        fail("failed");
      } finally {
        if (channel != null && !kept) try { channel.close(); } catch (IOException e) { /* It is of no use. */ }
      }
    }
  }

  /** Returns a number at once and connects in another thread. */
  static String[] dial(String host, long port, boolean secure, String roots, long wait) throws IOException, Failure {
    long until = until(wait);
    if (port == 0) throw new Failure("invalid");
    check(host, port);
    Dial dial = new Dial(NEXT.getAndIncrement(), host, port, secure, roots, until);
    DIALS.put(dial.id, dial);
    Dial.THREADS.execute(dial);
    return new String[] { Long.toString(dial.id) };
  }

  /** The address of the other side. A failure is told once and closes the socket. */
  static String[] dialed(long id) throws Failure {
    Dial dial = DIALS.get(id);
    if (dial == null) throw new Failure(OPEN.containsKey(id) ? "failed" : "closed");
    if (!dial.over()) throw new Failure("pending");
    if (dial.reason() == null) return new String[] { dial.peer() };
    DIALS.remove(id);
    throw new Failure(dial.reason());
  }

  private static Dial dialing(String id) {
    try {
      Dial dial = DIALS.get(Long.parseLong(id));
      return dial == null || dial.over() ? null : dial;
    } catch (NumberFormatException e) {
      return null;
    }
  }

  /** The sockets that are ready, in the order of the arguments. */
  static String[] ready(String reading, String writing, long timeout) throws IOException {
    long until = until(timeout);
    ArrayList<String> ready = new ArrayList<>();
    String[][] ids = { split(reading), split(writing) };
    Selector selector = Selector.open();
    try {
      for (boolean first = true, dialing = true;; first = false) {
        if (dialing) {
          // From here on, the end of a dial wakes the selector.
          for (String[] some : ids) for (String id : some) if (first && dialing(id) != null) WAITING.add(selector);
          dialing = false;
          for (int w = 0; w < 2; w++) for (String id : ids[w]) {
            if (dialing(id) != null) dialing = true;
            else register(channel(id), w == 0 || greeting(id), selector);
          }
        }
        boolean now = false;
        long end = until;
        for (String[] some : ids) for (String id : some) if (channel(id) == null) {
          Dial dial = dialing(id);
          if (dial == null) now = true;
          else end = Math.min(end, dial.until);
        }
        // The bytes can be a part of a record, which is of no use to the program yet.
        java.util.HashSet<String> arrived = new java.util.HashSet<>();
        for (String id : ids[0]) if (channel(id) != null && secure(id) != null && secure(id).arrived()) now |= arrived.add(id);
        // A server has to wait for the client before it can send.
        java.util.HashSet<String> greeting = new java.util.HashSet<>(), greeted = new java.util.HashSet<>();
        for (String id : ids[1]) if (greeting(id)) {
          secure(id).arrived();
          if (greeting(id)) greeting.add(id);
          else now |= greeted.add(id);
        }
        long left = end == Long.MAX_VALUE ? 0 : end - System.nanoTime() / 1_000_000;
        if (now || (end != Long.MAX_VALUE && left <= 0)) selector.selectNow();
        else selector.select(left);
        for (int w = 0; w < 2; w++) for (String id : ids[w]) {
          SelectableChannel channel = channel(id);
          if (channel == null) {
            if (dialing(id) == null && channel(id) == null) ready.add(id);
            continue;
          }
          if (w == 0 && secure(id) != null) {
            if (arrived.contains(id)) ready.add(id);
            continue;
          }
          if (w == 1 && (greeting.contains(id) || greeted.contains(id))) {
            if (greeted.contains(id)) ready.add(id);
            continue;
          }
          SelectionKey key = channel.keyFor(selector);
          // It has connected just now, and the next round looks at it.
          if (key == null && dialing) continue;
          if (key == null || !key.isValid() || (key.readyOps() & (w == 0 ? SelectionKey.OP_READ | SelectionKey.OP_ACCEPT : SelectionKey.OP_WRITE)) != 0) ready.add(id);
        }
        if (!ready.isEmpty() || Thread.currentThread().isInterrupted() ||
            (until != Long.MAX_VALUE && System.nanoTime() / 1_000_000 >= until)) return ready.toArray(String[]::new);
        selector.selectedKeys().clear();
      }
    } finally {
      WAITING.remove(selector);
      selector.close();
    }
  }
  private static void register(SelectableChannel channel, boolean reading, Selector selector) {
    if (channel == null) return;
    int op = channel instanceof ServerSocketChannel ? SelectionKey.OP_ACCEPT : reading ? SelectionKey.OP_READ : SelectionKey.OP_WRITE;
    try {
      SelectionKey key = channel.keyFor(selector);
      if (key == null) channel.register(selector, op);
      else key.interestOpsOr(op);
    } catch (ClosedChannelException | CancelledKeyException e) { /* It counts as ready. */ }
  }
  private static String[] split(String ids) { return ids.isEmpty() ? new String[0] : ids.split(","); }
  private static SelectableChannel channel(String id) {
    try { return OPEN.get(Long.parseLong(id)); } catch (NumberFormatException e) { return null; }
  }

  private static boolean greeting(String id) {
    Tls tls = channel(id) == null ? null : secure(id);
    return tls != null && tls.greeting();
  }
  private static Tls secure(String id) { return PRIVATE.get(Long.parseLong(id)); }

  static void close(long id) throws IOException, Failure {
    Dial dial = DIALS.remove(id);
    if (dial != null) {
      dial.fail("closed");
      if (dial.reason() != null) return;
    }
    SelectableChannel channel = OPEN.remove(id);
    if (channel == null) throw new Failure("closed");
    SERVERS.remove(id);
    Tls tls = PRIVATE.remove(id);
    if (tls != null) tls.goodbye();
    channel.close();
  }
}
