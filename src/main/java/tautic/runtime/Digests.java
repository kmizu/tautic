package tautic.runtime;

import java.math.BigInteger;
import java.security.DigestException;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;

/** Faster versions of functions of Hash.taut, for `tautic run` and JAR files. Proofs never use them. */
public final class Digests {
  private Digests() {}

  private static MessageDigest start() {
    try { return MessageDigest.getInstance("SHA-256"); }
    catch (NoSuchAlgorithmException e) { throw new IllegalStateException(e); }
  }

  public static byte[] sha256(byte[] bytes) { return start().digest(bytes); }

  public static byte[] hmac(byte[] key, byte[] message) { return new Keyed(key).of(message); }

  /** One block of PBKDF2, which is 32 bytes. */
  public static byte[] pbkdf2(byte[] password, byte[] salt, BigInteger rounds) {
    Keyed keyed = new Keyed(password);
    byte[] first = java.util.Arrays.copyOf(salt, salt.length + 4);
    first[salt.length + 3] = 1;
    byte[] last = keyed.of(first);
    byte[] sum = last.clone();
    // Nobody can wait for more rounds than a long holds.
    long count = rounds.min(BigInteger.valueOf(Long.MAX_VALUE)).longValue();
    for (long i = 1; i < count; i++) {
      keyed.replace(last);
      for (int k = 0; k < 32; k++) sum[k] ^= last[k];
    }
    return sum;
  }

  /** More rounds for the last digest and the sum of all, which follow each other in `work`. */
  public static byte[] pbkdf2More(byte[] password, byte[] work, BigInteger rounds) {
    byte[] last = java.util.Arrays.copyOf(work, Math.min(32, work.length));
    byte[] sum = java.util.Arrays.copyOfRange(work, last.length, work.length);
    long count = rounds.min(BigInteger.valueOf(Long.MAX_VALUE)).longValue();
    if (rounds.signum() > 0) {
      Keyed keyed = new Keyed(password);
      last = keyed.of(last);
      if (sum.length > 32) sum = java.util.Arrays.copyOf(sum, 32);
      for (long i = 0; ; ) {
        for (int k = 0; k < sum.length; k++) sum[k] ^= last[k];
        if (++i >= count) break;
        keyed.replace(last);
      }
    }
    byte[] all = java.util.Arrays.copyOf(last, last.length + sum.length);
    System.arraycopy(sum, 0, all, last.length, sum.length);
    return all;
  }

  /** HMAC with one key. `javax.crypto` refuses an empty key. */
  private static final class Keyed {
    private final MessageDigest digest = start();
    private final byte[] inner = new byte[64];
    private final byte[] outer = new byte[64];

    Keyed(byte[] key) {
      byte[] small = key.length > 64 ? sha256(key) : key;
      for (int i = 0; i < 64; i++) {
        byte b = i < small.length ? small[i] : 0;
        inner[i] = (byte) (b ^ 0x36);
        outer[i] = (byte) (b ^ 0x5c);
      }
    }

    byte[] of(byte[] message) {
      digest.update(inner);
      byte[] middle = digest.digest(message);
      digest.update(outer);
      return digest.digest(middle);
    }

    /** Replaces a message of 32 bytes by its code. */
    void replace(byte[] message) {
      try {
        digest.update(inner);
        digest.update(message);
        digest.digest(message, 0, 32);
        digest.update(outer);
        digest.update(message);
        digest.digest(message, 0, 32);
      } catch (DigestException e) { throw new IllegalStateException(e); }
    }
  }
}
