package tautic.runtime;

import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

/** The bytes of Bytes.taut in a JAR. They never change, so that parts can share an array. Appending
  * writes behind the last byte that anyone uses if there is room, and otherwise makes an array of
  * twice the size. So adding many small parts takes time in proportion to their size. */
public final class PackedBytes {
  /** An array that several values share. The bytes before `used` never change. */
  private static final class Store {
    final byte[] array;
    int used;
    Store(byte[] array, int used) {
      this.array = array;
      this.used = used;
    }
  }

  public static final PackedBytes EMPTY = of(new byte[0]);

  private final Store store;
  private final int from;
  private final int size;

  private PackedBytes(Store store, int from, int size) {
    this.store = store;
    this.from = from;
    this.size = size;
  }

  /** The caller must not change the array afterwards. */
  public static PackedBytes of(byte[] array) { return new PackedBytes(new Store(array, array.length), 0, array.length); }

  public int size() { return size; }
  public byte[] toArray() { return Arrays.copyOfRange(store.array, from, from + size); }

  /** The byte at an index from 0 on, which must be less than the size. */
  public int at(int index) { return store.array[from + index] & 255; }
  public int get(scala.math.BigInt index) {
    return index.signum() < 0 || !index.isValidInt() || index.toInt() >= size ? -1 : at(index.toInt());
  }

  private int within(scala.math.BigInt index) {
    return index.signum() < 0 ? 0 : index.isValidInt() ? Math.min(index.toInt(), size) : size;
  }

  public PackedBytes slice(scala.math.BigInt first, scala.math.BigInt until) {
    int low = within(first), count = within(until) - low;
    if (count <= 0) return EMPTY;
    if (count == size) return this;
    // A small part must not keep a large array in memory.
    if (count < store.array.length / 8) return of(Arrays.copyOfRange(store.array, from + low, from + low + count));
    return new PackedBytes(store, from + low, count);
  }

  public PackedBytes concat(PackedBytes other) {
    if (other.size == 0) return this;
    if (size == 0) return other;
    int all = Math.addExact(size, other.size), end = from + size;
    synchronized (store) {
      if (store.used == end && other.size <= store.array.length - end) {
        System.arraycopy(other.store.array, other.from, store.array, end, other.size);
        store.used = end + other.size;
        return new PackedBytes(store, from, all);
      }
    }
    byte[] array = new byte[(int) Math.min(Math.max(all * 2L, 32), Math.max(all, Integer.MAX_VALUE - 8))];
    System.arraycopy(store.array, from, array, 0, size);
    System.arraycopy(other.store.array, other.from, array, size, other.size);
    return new PackedBytes(new Store(array, all), 0, all);
  }

  /** The first index from `start` on where `part` begins, or -1. */
  public int indexOf(PackedBytes part, scala.math.BigInt start) {
    if (start.$greater(scala.math.BigInt.apply(size))) return -1;
    for (int i = within(start); i <= size - part.size; i++) {
      int at = from + i;
      if (Arrays.equals(store.array, at, at + part.size, part.store.array, part.from, part.from + part.size)) return i;
    }
    return -1;
  }

  /** The definition in Encoding.taut also gives bytes for half of a surrogate pair. */
  public static PackedBytes ofText(String text) {
    boolean halves = text.codePoints().anyMatch(c -> 0xd800 <= c && c <= 0xdfff);
    if (!halves) return of(text.getBytes(StandardCharsets.UTF_8));
    var out = new java.io.ByteArrayOutputStream();
    text.codePoints().forEach(c -> {
      if (0xd800 <= c && c <= 0xdfff) {
        out.write(0xe0 | c >> 12);
        out.write(0x80 | c >> 6 & 63);
        out.write(0x80 | c & 63);
      } else out.writeBytes(Character.toString(c).getBytes(StandardCharsets.UTF_8));
    });
    return of(out.toByteArray());
  }

  /** The text with these UTF-8 bytes, or null. */
  public String text() {
    try {
      return StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(store.array, from, size)).toString();
    } catch (CharacterCodingException e) {
      return null;
    }
  }
}
