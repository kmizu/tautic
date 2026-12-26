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
import java.nio.channels.ClosedChannelException;
import java.nio.channels.ClosedSelectorException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;

/** TCP sockets by number. The results are those of {@code net.c} for native programs. */
final class Sockets {
  private static final int ROOM = 65536;
  private static final ConcurrentHashMap<Long, SelectableChannel> OPEN = new ConcurrentHashMap<>();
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

  private static InetAddress[] addresses(String host, long port) throws IOException, Failure {
    if (port < 0 || port > 65535 || host.isEmpty() || host.indexOf(0) >= 0) throw new Failure("invalid");
    if (host.length() >= 256 || !host.chars().allMatch(c -> c < 128)) throw new Failure("unknown host");
    return InetAddress.getAllByName(host);
  }

  private static String[] opened(SelectableChannel channel, String second) {
    long id = NEXT.getAndIncrement();
    OPEN.put(id, channel);
    return new String[] { Long.toString(id), second };
  }

  private static String[] connected(SocketChannel channel) throws IOException {
    channel.configureBlocking(false);
    channel.setOption(StandardSocketOptions.TCP_NODELAY, true);
    String peer = ((InetSocketAddress) channel.getRemoteAddress()).getAddress().getHostAddress();
    int zone = peer.indexOf('%');
    return opened(channel, zone < 0 ? peer : peer.substring(0, zone));
  }

  static String[] connect(String host, long port, long wait) throws IOException, Failure {
    long until = until(wait);
    if (port == 0) throw new Failure("invalid");
    String reason = "unknown host";
    for (InetAddress address : addresses(host, port)) {
      SocketChannel channel = SocketChannel.open();
      try (Selector selector = Selector.open()) {
        channel.configureBlocking(false);
        if (!channel.connect(new InetSocketAddress(address, (int) port))) {
          channel.register(selector, SelectionKey.OP_CONNECT);
          while (!channel.finishConnect()) await(selector, until);
        }
        return connected(channel);
      } catch (IOException e) {
        channel.close();
        reason = reason(e);
      } catch (Failure e) {
        channel.close();
        reason = e.reason;
      }
    }
    throw new Failure(reason);
  }

  static String[] listen(String host, long port) throws IOException, Failure {
    InetAddress[] all = addresses(host, port);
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
    if (channel == null) throw new Failure("closed");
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
        if (channel != null) return connected(channel);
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
    return find(id, SocketChannel.class).write(ByteBuffer.wrap(bytes));
  }

  /** The sockets that are ready, in the order of the arguments. */
  static String[] ready(String reading, String writing, long timeout) throws IOException {
    long until = until(timeout);
    ArrayList<String> ready = new ArrayList<>();
    String[][] ids = { split(reading), split(writing) };
    try (Selector selector = Selector.open()) {
      for (int w = 0; w < 2; w++) for (String id : ids[w]) {
        SelectableChannel channel = channel(id);
        if (channel == null) continue;
        int op = channel instanceof ServerSocketChannel ? SelectionKey.OP_ACCEPT : w == 0 ? SelectionKey.OP_READ : SelectionKey.OP_WRITE;
        try {
          SelectionKey key = channel.keyFor(selector);
          if (key == null) channel.register(selector, op);
          else key.interestOpsOr(op);
        } catch (ClosedChannelException e) { /* It counts as ready below. */ }
      }
      while (true) {
        boolean now = false;
        for (String[] some : ids) for (String id : some) now |= channel(id) == null;
        long left = until == Long.MAX_VALUE ? 0 : until - System.nanoTime() / 1_000_000;
        if (now || (until != Long.MAX_VALUE && left <= 0)) selector.selectNow();
        else selector.select(left);
        for (int w = 0; w < 2; w++) for (String id : ids[w]) {
          SelectableChannel channel = channel(id);
          SelectionKey key = channel == null ? null : channel.keyFor(selector);
          if (key == null || !key.isValid() || (key.readyOps() & (w == 0 ? SelectionKey.OP_READ | SelectionKey.OP_ACCEPT : SelectionKey.OP_WRITE)) != 0) ready.add(id);
        }
        if (!ready.isEmpty() || Thread.currentThread().isInterrupted() ||
            (until != Long.MAX_VALUE && System.nanoTime() / 1_000_000 >= until)) return ready.toArray(String[]::new);
        selector.selectedKeys().clear();
      }
    }
  }
  private static String[] split(String ids) { return ids.isEmpty() ? new String[0] : ids.split(","); }
  private static SelectableChannel channel(String id) {
    try { return OPEN.get(Long.parseLong(id)); } catch (NumberFormatException e) { return null; }
  }

  static void close(long id) throws IOException, Failure {
    SelectableChannel channel = OPEN.remove(id);
    if (channel == null) throw new Failure("closed");
    channel.close();
  }
}
