/* Hash.taut: SHA-256 (FIPS 180-4), HMAC (RFC 2104) and PBKDF2 (RFC 8018). As in the definitions, only
 * the lowest 8 bits of a number in a list count. */
typedef struct { uint32_t h[8]; } taut_sha;

static const uint32_t taut_sha_constants[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 };
static const taut_sha taut_sha_start = { { 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 } };

#define TAUT_ROTR(x, n) ((x) >> (n) | (x) << (32 - (n)))
/* Adds a block of 16 words to the state. */
static void taut_sha_block(taut_sha *s, const uint32_t *block) {
  uint32_t w[64], v[8];
  memcpy(w, block, 64);
  for (int i = 16; i < 64; i++) {
    uint32_t a = w[i - 15], b = w[i - 2];
    w[i] = w[i - 16] + (TAUT_ROTR(a, 7) ^ TAUT_ROTR(a, 18) ^ a >> 3) + w[i - 7] + (TAUT_ROTR(b, 17) ^ TAUT_ROTR(b, 19) ^ b >> 10);
  }
  memcpy(v, s->h, 32);
  for (int i = 0; i < 64; i++) {
    uint32_t a = v[0], e = v[4];
    uint32_t x = v[7] + (TAUT_ROTR(e, 6) ^ TAUT_ROTR(e, 11) ^ TAUT_ROTR(e, 25)) + ((e & v[5]) ^ (~e & v[6])) + taut_sha_constants[i] + w[i];
    uint32_t y = (TAUT_ROTR(a, 2) ^ TAUT_ROTR(a, 13) ^ TAUT_ROTR(a, 22)) + ((a & v[1]) ^ (a & v[2]) ^ (v[1] & v[2]));
    v[7] = v[6]; v[6] = v[5]; v[5] = e; v[4] = v[3] + x;
    v[3] = v[2]; v[2] = v[1]; v[1] = a; v[0] = x + y;
  }
  for (int i = 0; i < 8; i++) s->h[i] += v[i];
}
#undef TAUT_ROTR

static void taut_sha_bytes(taut_sha *s, const unsigned char *p) {
  uint32_t w[16];
  for (int i = 0; i < 16; i++, p += 4) w[i] = (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
  taut_sha_block(s, w);
}

/* Takes the rest of a message of which `before` bytes, whole blocks, are in the state already. */
static taut_sha taut_sha_finish(taut_sha s, uint64_t before, const unsigned char *p, size_t n) {
  unsigned char last[128] = { 0 };
  uint64_t bits = (before + n) * 8;
  for (; n >= 64; n -= 64, p += 64) taut_sha_bytes(&s, p);
  if (n) memcpy(last, p, n);
  last[n] = 0x80;
  size_t size = n < 56 ? 64 : 128;
  for (int i = 0; i < 8; i++) last[size - 1 - i] = (unsigned char)(bits >> 8 * i);
  taut_sha_bytes(&s, last);
  if (size == 128) taut_sha_bytes(&s, last + 64);
  return s;
}

/* The digest of a digest, as the end of a message that began with one block. */
static taut_sha taut_sha_again(taut_sha s, const taut_sha *digest) {
  uint32_t w[16] = { 0 };
  memcpy(w, digest->h, 32);
  w[8] = 0x80000000;
  w[15] = (64 + 32) * 8;
  taut_sha_block(&s, w);
  return s;
}

/* The states after the first blocks of the two digests of HMAC. */
typedef struct { taut_sha inner, outer; } taut_mac;
static taut_mac taut_mac_start(taut_str key) {
  unsigned char block[64] = { 0 };
  if (key.n > 64) {
    taut_sha s = taut_sha_finish(taut_sha_start, 0, (const unsigned char *)key.p, key.n);
    for (int i = 0; i < 32; i++) block[i] = (unsigned char)(s.h[i / 4] >> (24 - i % 4 * 8));
  } else if (key.n) memcpy(block, key.p, key.n);
  taut_mac m = { taut_sha_start, taut_sha_start };
  for (int i = 0; i < 64; i++) block[i] ^= 54;
  taut_sha_bytes(&m.inner, block);
  for (int i = 0; i < 64; i++) block[i] ^= 54 ^ 92;
  taut_sha_bytes(&m.outer, block);
  return m;
}
static taut_sha taut_mac_of(const taut_mac *m, taut_str message) {
  taut_sha inner = taut_sha_finish(m->inner, 64, (const unsigned char *)message.p, message.n);
  return taut_sha_again(m->outer, &inner);
}

static V taut_digest_before(const taut_sha *s, V list) {
  for (int i = 32; i-- > 0;) list = taut_cons(WORD(s->h[i / 4] >> (24 - i % 4 * 8) & 255), list);
  return list;
}
static V taut_digest_list(const taut_sha *s) { return taut_digest_before(s, WORD(taut_tag_nil)); }

V taut_hash_sha256(V list) {
  V bytes = taut_bytes_of(list);
  taut_str s = taut_str_of(bytes);
  taut_sha digest = taut_sha_finish(taut_sha_start, 0, (const unsigned char *)s.p, s.n);
  taut_drop(bytes);
  return taut_digest_list(&digest);
}

V taut_hash_hmac(V key, V message) {
  V k = taut_bytes_of(key), m = taut_bytes_of(message);
  taut_mac mac = taut_mac_start(taut_str_of(k));
  taut_sha digest = taut_mac_of(&mac, taut_str_of(m));
  taut_drop(k);
  taut_drop(m);
  return taut_digest_list(&digest);
}

/* Nobody can wait for more rounds than a word holds. */
static uint64_t taut_rounds(V n) {
  if (!IS_WORD(n)) return PTR(taut_head, n)->tag ? 0 : UINT64_MAX;
  return (int64_t)n >> 1 > 0 ? (uint64_t)((int64_t)n >> 1) : 0;
}
static void taut_mac_rounds(const taut_mac *mac, uint64_t count, taut_sha *last, taut_sha *sum) {
  taut_sha now = *last;
  while (count-- > 0) {
    now = taut_sha_again(mac->inner, &now);
    now = taut_sha_again(mac->outer, &now);
    for (int i = 0; i < 8; i++) sum->h[i] ^= now.h[i];
  }
  *last = now;
}

V taut_hash_pbkdf2(V password, V salt, V rounds) {
  /* The number of the only block of the key follows the salt. */
  V one = taut_text_copy("\0\0\0\1", 4, 1);
  V key = taut_bytes_of(password), s = taut_bytes_of(salt);
  V whole = taut_bytes_concat(s, one);
  taut_mac mac = taut_mac_start(taut_str_of(key));
  taut_sha last = taut_mac_of(&mac, taut_str_of(whole)), sum = last;
  taut_drop(key);
  taut_drop(one);
  taut_drop(whole);
  uint64_t count = taut_rounds(rounds);
  if (count > 1) taut_mac_rounds(&mac, count - 1, &last, &sum);
  return taut_digest_list(&sum);
}

V taut_hash_pbkdf2_more(V password, V work, V rounds) {
  uint64_t count = taut_rounds(rounds);
  V w = taut_bytes_of(work);
  if (!count) {
    taut_drop(password);
    return taut_bytes_to_list(w);
  }
  V key = taut_bytes_of(password);
  taut_str s = taut_str_of(w);
  taut_mac mac = taut_mac_start(taut_str_of(key));
  size_t n = s.n < 32 ? s.n : 32, m = s.n - n < 32 ? s.n - n : 32;
  /* The first digest can have any length, and the sum can be short. */
  taut_sha last = taut_mac_of(&mac, (taut_str){ .p = s.p, .n = n }), sum = last;
  for (size_t i = 0; i < m; i++) sum.h[i / 4] ^= (uint32_t)(unsigned char)s.p[n + i] << (24 - i % 4 * 8);
  taut_drop(key);
  taut_drop(w);
  taut_mac_rounds(&mac, count - 1, &last, &sum);
  V list = WORD(taut_tag_nil);
  for (size_t i = m; i-- > 0;) list = taut_cons(WORD(sum.h[i / 4] >> (24 - i % 4 * 8) & 255), list);
  return taut_digest_before(&last, list);
}
