package tautic.runtime;

import java.lang.foreign.AddressLayout;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Optional;

/**
 * Calls of C functions for {@code tautic run} and compiled JARs. {@code foreign.c} does the same in native programs,
 * and {@code Foreign.scala} explains the signatures.
 */
final class ForeignCalls {
  private ForeignCalls() {}

  /** A reason from {@code CTypes.taut}. */
  private static final class Refused extends Exception {
    Refused(String reason) { super(reason, null, false, false); }
  }

  private static final Linker LINKER = Linker.nativeLinker();
  private static final AddressLayout ADDRESS = ValueLayout.ADDRESS;
  private static final HashMap<String, Optional<SymbolLookup>> LIBRARIES = new HashMap<>();
  private static final HashMap<String, MethodHandle> FUNCTIONS = new HashMap<>();

  /** An open pointer. The pointers it was made from have to stay open longer. */
  private record Handle(MemorySegment address, String type, String library, List<Long> parents) {}
  private static final LinkedHashMap<Long, Handle> HANDLES = new LinkedHashMap<>();
  private static long lastHandle;

  private static Optional<SymbolLookup> library(String name) {
    if (name.equals("c") || name.equals("m")) return Optional.of(LINKER.defaultLookup());
    ArrayList<String> files = new ArrayList<>(List.of(System.mapLibraryName(name)));
    if (System.mapLibraryName("x").endsWith(".so"))
      for (int i = 0; i < 10; i++) files.add(System.mapLibraryName(name) + "." + i);
    else files.add(name + ".dll");
    for (String file : files) {
      try {
        return Optional.of(SymbolLookup.libraryLookup(file, Arena.global()));
      } catch (IllegalArgumentException missing) {
        // Try the next name.
      }
    }
    return Optional.empty();
  }

  private static synchronized MethodHandle function(String library, String name, MemoryLayout result, List<MemoryLayout> params) throws Refused {
    String key = library + " " + name + " " + result + params;
    MethodHandle known = FUNCTIONS.get(key);
    if (known != null) return known;
    Optional<SymbolLookup> lib = LIBRARIES.get(library);
    if (lib == null) LIBRARIES.put(library, lib = library(library));
    MemorySegment address = lib.flatMap(l -> l.find(name)).orElseThrow(() -> new Refused("missing"));
    MemoryLayout[] all = params.toArray(new MemoryLayout[0]);
    MethodHandle made = LINKER.downcallHandle(address, result == null ? FunctionDescriptor.ofVoid(all) : FunctionDescriptor.of(result, all));
    FUNCTIONS.put(key, made);
    return made;
  }

  private static ValueLayout layout(String type) {
    return switch (type) {
      case "i32", "u32" -> ValueLayout.JAVA_INT;
      case "i64", "u64", "size" -> ValueLayout.JAVA_LONG;
      case "long", "ulong" -> (ValueLayout) LINKER.canonicalLayouts().get("long");
      case "f64" -> ValueLayout.JAVA_DOUBLE;
      default -> ADDRESS;
    };
  }
  private static boolean unsigned(String type) { return type.equals("u32") || type.equals("u64") || type.equals("ulong") || type.equals("size"); }

  /** An integer as the type of `layout`, which has 32 or 64 bits. */
  private static Object whole(String type, BigInteger n) throws Refused {
    int bits = (int) layout(type).byteSize() * 8;
    if (unsigned(type) ? n.signum() < 0 || n.bitLength() > bits : n.bitLength() >= bits) throw new Refused("range");
    if (bits == 32) return n.intValue();
    return n.longValue();
  }
  private static BigInteger whole(String type, Object value) {
    BigInteger n = BigInteger.valueOf(((Number) value).longValue());
    return unsigned(type) && n.signum() < 0 ? n.add(BigInteger.ONE.shiftLeft((int) layout(type).byteSize() * 8)) : n;
  }
  private static Object load(String type, MemorySegment at) {
    ValueLayout l = layout(type);
    if (l.byteSize() == 4) return at.get(ValueLayout.JAVA_INT, 0);
    return type.equals("f64") ? (Object) at.get(ValueLayout.JAVA_DOUBLE, 0) : (Object) at.get(ValueLayout.JAVA_LONG, 0);
  }

  private static Handle open(Object number, String type) throws Refused {
    Handle h = HANDLES.get(((BigInteger) number).bitLength() < 64 ? ((BigInteger) number).longValue() : -1L);
    if (h == null || !h.type.equals(type)) throw new Refused("closed");
    return h;
  }

  private static void close(Handle h) {
    String closer = h.type.substring(h.type.lastIndexOf(':') + 1);
    if (closer.equals("-")) return;
    try {
      function(h.library, closer, null, List.of(ADDRESS)).invokeWithArguments(h.address);
    } catch (Throwable e) {
      throw new IllegalStateException("Cannot close a C pointer with " + closer, e);
    }
  }

  /** Closes what was made from a pointer, the newest first. */
  private static void closeMadeFrom(long id) {
    while (true) {
      Long next = null;
      for (var e : HANDLES.entrySet()) if (e.getValue().parents.contains(id)) next = e.getKey();
      if (next == null) return;
      closeMadeFrom(next);
      close(HANDLES.remove(next));
    }
  }

  private static void closeAll() {
    synchronized (HANDLES) {
      while (!HANDLES.isEmpty()) close(HANDLES.pollLastEntry().getValue());
    }
  }

  static HostOps.Reply call(String signature, Object[] values) {
    String[] parts = signature.split(" ");
    try {
      // One at a time, because most C libraries do not expect several threads to share a pointer.
      if (!signature.contains("ptr:")) return HostOps.Reply.values(call(parts, values));
      synchronized (HANDLES) {
        return HostOps.Reply.values(call(parts, values));
      }
    } catch (Refused e) {
      return HostOps.Reply.failed(e.getMessage());
    }
  }

  private static Object[] call(String[] parts, Object[] values) throws Refused {
    String library = parts[0], symbol = parts[1], result = parts[2];
    try (Arena arena = Arena.ofConfined()) {
      ArrayList<MemoryLayout> types = new ArrayList<>();
      ArrayList<Object> args = new ArrayList<>();
      ArrayList<Long> used = new ArrayList<>(), taken = new ArrayList<>();
      // Each `out` parameter has its type, the memory with its value and, for a room, the memory to fill.
      record Out(String type, MemorySegment at, MemorySegment room) {}
      ArrayList<Out> outs = new ArrayList<>();
      int next = 0;
      for (int i = 3; i < parts.length; i++) {
        String type = parts[i];
        if (type.startsWith(">")) {
          MemorySegment at = arena.allocate(8, 8);
          outs.add(new Out(type.substring(1), at, null));
          types.add(ADDRESS);
          args.add(at);
          continue;
        }
        if (type.startsWith("=")) {
          int colon = type.indexOf(':');
          String of = type.substring(1, colon);
          BigInteger n = new BigInteger(type.substring(colon + 1));
          types.add(layout(of));
          args.add(of.equals("address") ? MemorySegment.ofAddress(n.longValue()) : whole(of, n));
          continue;
        }
        Object value = values[next++];
        if (type.startsWith("?")) type = type.substring(1);
        boolean own = type.startsWith("own:");
        if (own) type = type.substring(4);
        if (type.startsWith("room:")) {
          String length = type.substring(5);
          BigInteger size = (BigInteger) value;
          if (size.signum() < 0 || size.bitLength() > 31) throw new Refused("range");
          MemorySegment room = arena.allocate(Math.max(1, size.longValue())), at = arena.allocate(8, 8);
          Object n = whole(length, size);
          if (n instanceof Integer small) at.set(ValueLayout.JAVA_INT, 0, small);
          else at.set(ValueLayout.JAVA_LONG, 0, (Long) n);
          outs.add(new Out(type, at, room));
          types.add(ADDRESS);
          args.add(room);
          types.add(ADDRESS);
          args.add(at);
        } else if (type.startsWith("sized:")) {
          String length = type.substring(type.lastIndexOf(':') + 1);
          byte[] bytes = value == null ? new byte[0] : value instanceof String s ? s.getBytes(StandardCharsets.UTF_8) : (byte[]) value;
          MemorySegment at = MemorySegment.NULL;
          if (value != null) {
            at = arena.allocate(bytes.length + 1L);
            MemorySegment.copy(bytes, 0, at, ValueLayout.JAVA_BYTE, 0, bytes.length);
          }
          types.add(ADDRESS);
          args.add(at);
          types.add(layout(length));
          args.add(whole(length, BigInteger.valueOf(bytes.length)));
        } else if (type.equals("str")) {
          if (value != null && ((String) value).indexOf(0) >= 0) throw new Refused("text");
          types.add(ADDRESS);
          args.add(value == null ? MemorySegment.NULL : arena.allocateFrom((String) value));
        } else if (type.startsWith("ptr:")) {
          types.add(ADDRESS);
          if (value == null) args.add(MemorySegment.NULL);
          else {
            args.add(open(value, type).address);
            (own ? taken : used).add(((BigInteger) value).longValue());
          }
        } else {
          types.add(layout(type));
          args.add(type.equals("f64") ? (Object) Double.longBitsToDouble(((BigInteger) value).longValue()) : whole(type, (BigInteger) value));
        }
      }
      MethodHandle f = function(library, symbol, result.equals("void") ? null : layout(result.startsWith("?") ? result.substring(1) : result), types);
      String[] sized = result.contains("sized:") ? result.split(":") : null;
      MethodHandle size = sized == null ? null : function(library, sized[3], layout(sized[2]), types);
      for (int i = 0; i < taken.size(); i++) if (taken.indexOf(taken.get(i)) < i || used.contains(taken.get(i))) throw new Refused("closed");
      for (long id : taken) closeMadeFrom(id);
      // What was made from another argument may have been closed with it.
      for (long id : used) if (!HANDLES.containsKey(id)) throw new Refused("closed");
      for (long id : taken) HANDLES.remove(id);

      Object returned = f.invokeWithArguments(args);
      ArrayList<Object> replies = new ArrayList<>();
      ArrayList<Long> made = new ArrayList<>();
      boolean missing = false;
      if (!result.equals("void")) {
        boolean optional = result.startsWith("?");
        String type = optional ? result.substring(1) : result;
        Object reply;
        if (sized != null) {
          MemorySegment at = (MemorySegment) returned;
          long n = whole(sized[2], size.invokeWithArguments(args)).longValue();
          reply = at.equals(MemorySegment.NULL) ? null : bytes(at, n, sized[1]);
        } else reply = reply(type, returned, library, used, made);
        missing |= reply == null && !optional;
        replies.add(reply);
      }
      for (Out out : outs) {
        boolean optional = out.type.startsWith("?");
        String type = optional ? out.type.substring(1) : out.type;
        Object reply;
        if (out.room != null) {
          String length = type.substring(5);
          reply = bytes(out.room, Math.clamp(whole(length, load(length, out.at)).longValue(), 0, out.room.byteSize()), "bytes");
        } else reply = reply(type, layout(type) == ADDRESS ? out.at.get(ADDRESS, 0) : load(type, out.at), library, used, made);
        missing |= reply == null && !optional;
        replies.add(reply);
      }
      if (missing) {
        for (long id : made.reversed()) close(HANDLES.remove(id));
        throw new Refused("null");
      }
      return replies.toArray();
    } catch (Refused | RuntimeException | Error e) {
      throw e;
    } catch (Throwable e) {
      throw new IllegalStateException(e);
    }
  }

  private static Object bytes(MemorySegment at, long n, String kind) {
    byte[] bytes = at.reinterpret(Math.max(0, n)).toArray(ValueLayout.JAVA_BYTE);
    return kind.equals("str") ? (Object) new String(bytes, StandardCharsets.UTF_8) : bytes;
  }

  private static Object reply(String type, Object value, String library, List<Long> used, List<Long> made) {
    if (type.equals("f64")) return new BigInteger(Long.toUnsignedString(Double.doubleToLongBits((Double) value)));
    if (!(value instanceof MemorySegment at)) return whole(type, value);
    if (at.equals(MemorySegment.NULL)) return null;
    if (type.equals("str")) return at.reinterpret(Long.MAX_VALUE).getString(0);
    if (lastHandle == 0) Runtime.getRuntime().addShutdownHook(new Thread(ForeignCalls::closeAll));
    long id = ++lastHandle;
    HANDLES.put(id, new Handle(at, type, library, List.copyOf(used)));
    made.add(id);
    return BigInteger.valueOf(id);
  }
}
