/* TLS, by the library of the system: OpenSSL on Linux, Secure Transport on macOS and
 * Schannel on Windows. The functions here only turn plain bytes into encrypted ones and back. net.c moves
 * the encrypted bytes, so that waiting works as for a plain socket. The caller holds `lock`. */
#ifdef _WIN32
#define SECURITY_WIN32
#include <wincrypt.h>
#include <security.h>
#include <schannel.h>
#include <ncrypt.h>
#undef TEXT
#define TEXT(v) PTR(taut_text, v)
#endif
typedef struct { uint8_t *p; size_t at, n, cap; } taut_buffer;
typedef struct {
  taut_lock lock;
  /* `in` has arrived and `out` has to leave, both encrypted. `plain` waits for the program. */
  taut_buffer in, out, plain;
  const char *broken;
  /* `ready` after the handshake. That of a client is over before the program uses the connection. That of
   * a server goes on while it waits for the first bytes. */
  uint8_t ready, ended;
  /* net.c explains these. */
  uint8_t owed, last;
  char host[256];
#if defined(_WIN32)
  CredHandle credentials;
  CtxtHandle context;
  SecPkgContext_StreamSizes sizes;
  HCERTSTORE roots;
  uint8_t has_credentials, has_context;
  struct taut_identity *server;
#elif defined(__APPLE__)
  void *context, *roots;
  /* Of a server that has not heard from the client. */
  uint8_t silent;
#else
  void *context, *ssl, *arrived, *leaving;
#endif
} taut_tls;
/* The largest number of plain bytes in one record. */
enum { TLS_RECORD = 16384 };
/* The results of a step. */
enum { TLS_MORE, TLS_DONE, TLS_ENDED, TLS_FAILED };

static uint8_t *taut_buffer_room(taut_buffer *b, size_t n) {
  if (b->at) {
    memmove(b->p, b->p + b->at, b->n - b->at);
    b->n -= b->at;
    b->at = 0;
  }
  if (b->cap - b->n < n) {
    b->cap = b->n + n > 2 * b->cap ? b->n + n : 2 * b->cap;
    b->p = realloc(b->p, b->cap);
    if (!b->p) abort();
  }
  return b->p + b->n;
}
static void taut_buffer_add(taut_buffer *b, const void *p, size_t n) {
  if (!n) return;
  memcpy(taut_buffer_room(b, n), p, n);
  b->n += n;
}
static size_t taut_buffer_size(const taut_buffer *b) { return b->n - b->at; }
static int taut_tls_fail(taut_tls *t, const char *reason) {
  if (!t->broken) t->broken = reason;
  return TLS_FAILED;
}

#if defined(_WIN32) || defined(__APPLE__)
/* The next part of a PEM text that starts with `begin` as DER in `der`, or 0. */
static const char taut_pem_certificate[] = "-----BEGIN CERTIFICATE-----", taut_pem_key[] = "-----BEGIN PRIVATE KEY-----";
static int taut_pem_next(const char **at, const char *end, const char *begin, taut_buffer *der) {
  size_t mark = strlen(begin);
  const char *p = *at;
  while ((size_t)(end - p) >= mark && memcmp(p, begin, mark)) ++p;
  if ((size_t)(end - p) < mark) return 0;
  uint32_t bits = 0;
  int count = 0;
  der->at = der->n = 0;
  for (p += mark; p < end && *p != '-'; p++) {
    char c = *p;
    int v = c >= 'A' && c <= 'Z' ? c - 'A' : c >= 'a' && c <= 'z' ? c - 'a' + 26 : c >= '0' && c <= '9' ? c - '0' + 52 : c == '+' ? 62 : c == '/' ? 63 : -1;
    if (v < 0) continue;
    bits = bits << 6 | (uint32_t)v;
    count += 6;
    if (count >= 8) {
      uint8_t b = (uint8_t)(bits >> (count -= 8));
      taut_buffer_add(der, &b, 1);
    }
  }
  *at = p;
  return 1;
}

/* A part of a DER text. */
typedef struct { const uint8_t *p; size_t n; } taut_der;
/* Takes the next value, which has to have this tag, from the front of `from`. */
static int taut_der_next(taut_der *from, uint8_t tag, taut_der *value) {
  if (from->n < 2 || from->p[0] != tag) return 0;
  size_t n = from->p[1], head = 2;
  if (n > 127) {
    size_t more = n & 127;
    if (!more || more > 4 || from->n < 2 + more) return 0;
    for (n = 0; head < 2 + more; head++) n = n << 8 | from->p[head];
  }
  if (from->n - head < n) return 0;
  *value = (taut_der){ from->p + head, n };
  *from = (taut_der){ value->p + n, from->n - head - n };
  return 1;
}
/* A private key in PKCS #8. `number` is the secret of a key for an elliptic curve, and `inner` is what an
 * RSA key has, in PKCS #1. `algorithm` also names the curve. */
typedef struct { int elliptic; taut_der algorithm, inner, number; } taut_private;
static int taut_private_read(const taut_buffer *der, taut_private *key) {
  static const uint8_t rsa[] = { 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1 }, curve[] = { 0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1 };
  taut_der all = { der->p, der->n }, body, version, algorithm, name, ec;
  if (!taut_der_next(&all, 0x30, &body) || !taut_der_next(&body, 2, &version) || !taut_der_next(&body, 0x30, &algorithm)) return 0;
  key->algorithm = algorithm;
  if (!taut_der_next(&algorithm, 6, &name) || !taut_der_next(&body, 4, &key->inner)) return 0;
  key->elliptic = name.n == sizeof curve && !memcmp(name.p, curve, sizeof curve);
  if (!key->elliptic) return name.n == sizeof rsa && !memcmp(name.p, rsa, sizeof rsa);
  all = key->inner;
  return taut_der_next(&all, 0x30, &ec) && taut_der_next(&ec, 2, &version) && taut_der_next(&ec, 4, &key->number);
}
#endif

#if defined(_WIN32)
/* SCH_CREDENTIALS and TLS_PARAMETERS, which some headers do not have. Windows before 2019 does not
 * know them either, and then uses TLS 1.2 through the older SCHANNEL_CRED. */
typedef struct { DWORD a; void *b; DWORD disabled, c; void *d; DWORD e; } taut_tls_parameters;
typedef struct {
  DWORD version, format, count;
  void *certificates;
  HCERTSTORE store;
  DWORD mappers;
  void *mapper;
  DWORD lifespan, flags, parameter_count;
  taut_tls_parameters *parameters;
} taut_tls_credentials;

static const char *taut_tls_start(taut_tls *t, const char *roots, size_t size) {
  if (size) {
    const char *at = roots, *end = roots + size;
    taut_buffer der = { 0 };
    int ok = 1, count = 0;
    t->roots = CertOpenStore(CERT_STORE_PROV_MEMORY, 0, 0, CERT_STORE_CREATE_NEW_FLAG, NULL);
    for (; ok && taut_pem_next(&at, end, taut_pem_certificate, &der); count++)
      ok = der.n && CertAddEncodedCertificateToStore(t->roots, X509_ASN_ENCODING, der.p, (DWORD)der.n, CERT_STORE_ADD_ALWAYS, NULL);
    free(der.p);
    if (!ok || !count) return "invalid";
  }
  DWORD flags = SCH_CRED_MANUAL_CRED_VALIDATION | SCH_CRED_NO_DEFAULT_CREDS | 0x400000 /* SCH_USE_STRONG_CRYPTO */;
  /* The versions before TLS 1.2. */
  taut_tls_parameters old = { .disabled = 0x8 | 0x20 | 0x80 | 0x200 };
  taut_tls_credentials now = { .version = 5, .flags = flags, .parameter_count = 1, .parameters = &old };
  SCHANNEL_CRED before = { .dwVersion = SCHANNEL_CRED_VERSION, .dwFlags = flags, .grbitEnabledProtocols = 0x800 };
  char package[] = "Microsoft Unified Security Protocol Provider";
  t->has_credentials =
    AcquireCredentialsHandleA(NULL, package, SECPKG_CRED_OUTBOUND, NULL, &now, NULL, NULL, &t->credentials, NULL) == SEC_E_OK ||
    AcquireCredentialsHandleA(NULL, package, SECPKG_CRED_OUTBOUND, NULL, &before, NULL, NULL, &t->credentials, NULL) == SEC_E_OK;
  return t->has_credentials ? NULL : "unavailable";
}
/* Whether the certificate belongs to the host and one of the roots has signed it. */
static int taut_tls_trusted(taut_tls *t) {
  PCCERT_CONTEXT leaf = NULL;
  if (QueryContextAttributesA(&t->context, SECPKG_ATTR_REMOTE_CERT_CONTEXT, &leaf) != SEC_E_OK || !leaf) return 0;
  HCERTCHAINENGINE engine = NULL;
  /* The size without the fields that came later, which every version accepts. */
  CERT_CHAIN_ENGINE_CONFIG config = { .cbSize = offsetof(CERT_CHAIN_ENGINE_CONFIG, hExclusiveTrustedPeople) + sizeof(HCERTSTORE),
    .hExclusiveRoot = t->roots };
  char usage[] = szOID_PKIX_KP_SERVER_AUTH, *usages[] = { usage };
  CERT_CHAIN_PARA para = { .cbSize = sizeof para, .RequestedUsage = { .dwType = USAGE_MATCH_TYPE_OR, .Usage = { 1, usages } } };
  PCCERT_CHAIN_CONTEXT chain = NULL;
  WCHAR host[256];
  int i = 0, ok = 0;
  do host[i] = (WCHAR)(unsigned char)t->host[i]; while (t->host[i++]);
  if ((!t->roots || CertCreateCertificateChainEngine(&config, &engine)) &&
      CertGetCertificateChain(engine, leaf, NULL, leaf->hCertStore, &para, 0, NULL, &chain)) {
    SSL_EXTRA_CERT_CHAIN_POLICY_PARA server = { .cbSize = sizeof server, .dwAuthType = AUTHTYPE_SERVER, .pwszServerName = host };
    CERT_CHAIN_POLICY_PARA policy = { .cbSize = sizeof policy, .pvExtraPolicyPara = &server };
    CERT_CHAIN_POLICY_STATUS status = { .cbSize = sizeof status };
    ok = CertVerifyCertificateChainPolicy(CERT_CHAIN_POLICY_SSL, chain, &policy, &status) && !status.dwError;
    CertFreeCertificateChain(chain);
  }
  if (engine) CertFreeCertificateChainEngine(engine);
  CertFreeCertificateContext(leaf);
  return ok;
}

/* What a server shows to its clients. Schannel runs in another process, which finds the key by its name. So the key
 * is in the store of the user until nobody needs it, or until the program ends. */
typedef struct taut_identity {
  CredHandle credentials;
  HCERTSTORE store;
  PCCERT_CONTEXT certificate;
  NCRYPT_KEY_HANDLE key;
  uint32_t users;
  uint8_t has_credentials;
  struct taut_identity *next;
} taut_identity;
static taut_lock taut_identities_lock = TAUT_LOCK_INIT;
static taut_identity *taut_identities;

static void taut_identities_end(void) {
  LOCK(&taut_identities_lock);
  for (taut_identity *i = taut_identities; i; i = i->next) {
    if (i->key) NCryptDeleteKey(i->key, NCRYPT_SILENT_FLAG);
    i->key = 0;
  }
  UNLOCK(&taut_identities_lock);
}
static void taut_tls_server_free(void *server) {
  taut_identity *i = server, **at = &taut_identities;
  LOCK(&taut_identities_lock);
  int last = !--i->users;
  if (last) {
    while (*at != i) at = &(*at)->next;
    *at = i->next;
  }
  UNLOCK(&taut_identities_lock);
  if (!last) return;
  if (i->has_credentials) FreeCredentialsHandle(&i->credentials);
  if (i->certificate) CertFreeCertificateContext(i->certificate);
  if (i->store) CertCloseStore(i->store, 0);
  if (i->key) NCryptDeleteKey(i->key, NCRYPT_SILENT_FLAG);
  free(i);
}
static void taut_der_put(taut_buffer *to, uint8_t tag, const void *p, size_t n) {
  uint8_t head[4] = { tag, (uint8_t)n };
  size_t size = 2;
  if (n > 127) {
    size = n > 255 ? 4 : 3;
    head[1] = (uint8_t)(0x80 | (size - 2));
    if (n > 255) head[2] = (uint8_t)(n >> 8);
    head[size - 1] = (uint8_t)n;
  }
  taut_buffer_add(to, head, size);
  taut_buffer_add(to, p, n);
}
/* The same key for an elliptic curve, together with its public half. Windows needs that, and many files lack it. */
static void taut_private_complete(taut_buffer *der, const taut_private *key, const CRYPT_BIT_BLOB *public) {
  taut_buffer bits = { 0 }, half = { 0 }, inner = { 0 }, wrapped = { 0 }, body = { 0 }, all = { 0 };
  taut_buffer_add(&bits, "", 1);
  taut_buffer_add(&bits, public->pbData, public->cbData);
  taut_der_put(&half, 3, bits.p, bits.n);
  taut_der_put(&inner, 2, "\1", 1);
  taut_der_put(&inner, 4, key->number.p, key->number.n);
  taut_der_put(&inner, 0xa1, half.p, half.n);
  taut_der_put(&wrapped, 0x30, inner.p, inner.n);
  taut_der_put(&body, 2, "", 1);
  taut_der_put(&body, 0x30, key->algorithm.p, key->algorithm.n);
  taut_der_put(&body, 4, wrapped.p, wrapped.n);
  taut_der_put(&all, 0x30, body.p, body.n);
  free(bits.p); free(half.p); free(inner.p); free(wrapped.p); free(body.p); free(der->p);
  *der = all;
}
/* Whether a signature with the key is right for the certificate. */
static int taut_identity_matches(taut_identity *i, int elliptic) {
  BCRYPT_KEY_HANDLE public = NULL;
  BCRYPT_PKCS1_PADDING_INFO rsa = { BCRYPT_SHA256_ALGORITHM }, *padding = elliptic ? NULL : &rsa;
  DWORD flags = elliptic ? 0 : BCRYPT_PAD_PKCS1, n = 0;
  UCHAR hash[32] = { 1, 2, 3 }, signature[2048];
  int ok = CryptImportPublicKeyInfoEx2(X509_ASN_ENCODING, &i->certificate->pCertInfo->SubjectPublicKeyInfo, 0, NULL, &public) &&
    !NCryptSignHash(i->key, padding, hash, sizeof hash, signature, sizeof signature, &n, flags | NCRYPT_SILENT_FLAG) &&
    !BCryptVerifySignature(public, padding, hash, sizeof hash, signature, n, flags);
  if (public) BCryptDestroyKey(public);
  return ok;
}
static const char *taut_identity_key(taut_identity *i, const char *text, size_t size) {
  taut_buffer der = { 0 };
  taut_private key;
  const char *reason = NULL;
  if (!taut_pem_next(&text, text + size, taut_pem_key, &der) || !taut_private_read(&der, &key)) {
    free(der.p);
    return "invalid";
  }
  int elliptic = key.elliptic;
  if (elliptic) taut_private_complete(&der, &key, &i->certificate->pCertInfo->SubjectPublicKeyInfo.PublicKey);
  WCHAR name[40], provider[] = L"Microsoft Software Key Storage Provider", format[] = L"PKCS8_PRIVATEKEY";
  uint64_t random[2] = { taut_random(), taut_random() };
  for (int k = 0; k < 32; k++) name[k] = (WCHAR)"0123456789abcdef"[random[k / 16] >> 4 * (k % 16) & 15];
  memcpy(name + 32, L"-tautic", 8 * sizeof(WCHAR));
  NCryptBuffer named = { sizeof name, 45 /* the name of a key in PKCS #8 */, name };
  NCryptBufferDesc options = { 0, 1, &named };
  NCRYPT_PROV_HANDLE store = 0;
  SECURITY_STATUS s = NCryptOpenStorageProvider(&store, provider, 0);
  if (!s) s = NCryptImportKey(store, 0, format, &options, &i->key, der.p, (DWORD)der.n, NCRYPT_SILENT_FLAG);
  free(der.p);
  if (store) NCryptFreeObject(store);
  CRYPT_KEY_PROV_INFO info = { .pwszContainerName = name, .pwszProvName = provider };
  if (s) {
    i->key = 0;
    /* Without a profile, such as in some services, there is no place for the key. */
    reason = s == NTE_BAD_DATA || s == NTE_BAD_KEY || s == NTE_INVALID_PARAMETER || s == NTE_NOT_SUPPORTED ? "invalid" : "unavailable";
  } else if (!taut_identity_matches(i, elliptic)) reason = "invalid";
  else if (!CertSetCertificateContextProperty(i->certificate, CERT_KEY_PROV_INFO_PROP_ID, 0, &info)) reason = "failed";
  return reason;
}
static const char *taut_identity_open(taut_identity *i, const char *certificates, size_t n, const char *key, size_t m) {
  const char *at = certificates, *end = certificates + n;
  taut_buffer der = { 0 };
  int ok = 1, count = 0;
  i->store = CertOpenStore(CERT_STORE_PROV_MEMORY, 0, 0, CERT_STORE_CREATE_NEW_FLAG, NULL);
  /* Schannel takes the certificates between that of the server and an authority only from here. */
  HCERTSTORE between = CertOpenStore(CERT_STORE_PROV_SYSTEM_A, 0, 0, CERT_SYSTEM_STORE_CURRENT_USER, "CA");
  for (; ok && taut_pem_next(&at, end, taut_pem_certificate, &der); count++) {
    PCCERT_CONTEXT one = NULL;
    ok = der.n && CertAddEncodedCertificateToStore(i->store, X509_ASN_ENCODING, der.p, (DWORD)der.n, CERT_STORE_ADD_ALWAYS, &one);
    if (!ok) break;
    if (!count) i->certificate = one;
    else {
      if (between && !CertCompareCertificateName(X509_ASN_ENCODING, &one->pCertInfo->Subject, &one->pCertInfo->Issuer))
        CertAddCertificateContextToStore(between, one, CERT_STORE_ADD_USE_EXISTING, NULL);
      CertFreeCertificateContext(one);
    }
  }
  free(der.p);
  if (between) CertCloseStore(between, 0);
  if (!ok || !count) return "invalid";
  const char *reason = taut_identity_key(i, key, m);
  if (reason) return reason;
  DWORD flags = SCH_CRED_NO_SYSTEM_MAPPER | 0x400000 /* SCH_USE_STRONG_CRYPTO */;
  taut_tls_parameters old = { .disabled = 0x4 | 0x10 | 0x40 | 0x100 };
  taut_tls_credentials now = { .version = 5, .count = 1, .certificates = &i->certificate, .flags = flags, .parameter_count = 1, .parameters = &old };
  SCHANNEL_CRED before = { .dwVersion = SCHANNEL_CRED_VERSION, .cCreds = 1, .paCred = &i->certificate, .dwFlags = flags, .grbitEnabledProtocols = 0x400 };
  char package[] = "Microsoft Unified Security Protocol Provider";
  i->has_credentials =
    AcquireCredentialsHandleA(NULL, package, SECPKG_CRED_INBOUND, NULL, &now, NULL, NULL, &i->credentials, NULL) == SEC_E_OK ||
    AcquireCredentialsHandleA(NULL, package, SECPKG_CRED_INBOUND, NULL, &before, NULL, NULL, &i->credentials, NULL) == SEC_E_OK;
  return i->has_credentials ? NULL : "unavailable";
}
static const char *taut_tls_server(const char *certificates, size_t n, const char *key, size_t m, void **out) {
  static int registered;
  taut_identity *i = calloc(1, sizeof *i);
  if (!i) abort();
  i->users = 1;
  LOCK(&taut_identities_lock);
  i->next = taut_identities;
  taut_identities = i;
  if (!registered) registered = !atexit(taut_identities_end);
  UNLOCK(&taut_identities_lock);
  const char *reason = taut_identity_open(i, certificates, n, key, m);
  if (reason) taut_tls_server_free(i);
  else *out = i;
  return reason;
}
/* Prepares a connection of a server. Its handshake begins with the first bytes of the client. */
static int taut_tls_serve(taut_tls *t, void *server) {
  t->server = server;
  LOCK(&taut_identities_lock);
  ++t->server->users;
  UNLOCK(&taut_identities_lock);
  t->credentials = t->server->credentials;
  return 1;
}
/* The next message of the handshake. */
static SECURITY_STATUS taut_tls_token(taut_tls *t, SecBufferDesc *in) {
  DWORD flags = ISC_REQ_SEQUENCE_DETECT | ISC_REQ_REPLAY_DETECT | ISC_REQ_CONFIDENTIALITY | ISC_REQ_EXTENDED_ERROR |
    ISC_REQ_ALLOCATE_MEMORY | ISC_REQ_STREAM | ISC_REQ_MANUAL_CRED_VALIDATION | ISC_REQ_USE_SUPPLIED_CREDS, got;
  SecBuffer out = { 0, SECBUFFER_TOKEN, NULL };
  SecBufferDesc outs = { SECBUFFER_VERSION, 1, &out };
  SECURITY_STATUS s = t->server
    ? AcceptSecurityContext(&t->credentials, t->has_context ? &t->context : NULL, in, ASC_REQ_SEQUENCE_DETECT | ASC_REQ_REPLAY_DETECT |
        ASC_REQ_CONFIDENTIALITY | ASC_REQ_EXTENDED_ERROR | ASC_REQ_ALLOCATE_MEMORY | ASC_REQ_STREAM, 0, t->has_context ? NULL : &t->context, &outs, &got, NULL)
    : InitializeSecurityContextA(&t->credentials, t->has_context ? &t->context : NULL, t->host, flags, 0, 0, in, 0,
    t->has_context ? NULL : &t->context, &outs, &got, NULL);
  if (s == SEC_E_OK || s == SEC_I_CONTINUE_NEEDED) t->has_context = 1;
  if (out.pvBuffer) {
    taut_buffer_add(&t->out, out.pvBuffer, out.cbBuffer);
    FreeContextBuffer(out.pvBuffer);
  }
  return s;
}
/* Keeps the last `extra` bytes of the input. */
static void taut_tls_rest(taut_tls *t, SecBuffer *buffers, int n) {
  size_t extra = 0;
  for (int i = 1; i < n; i++) if (buffers[i].BufferType == SECBUFFER_EXTRA) extra = buffers[i].cbBuffer;
  t->in.at = t->in.n - extra;
}
static int taut_tls_handshake(taut_tls *t) {
  if (!t->has_context && !t->server && taut_tls_token(t, NULL) != SEC_I_CONTINUE_NEEDED) return taut_tls_fail(t, "failed");
  while (taut_buffer_size(&t->in)) {
    /* The kinds of records. For anything else, Schannel can wait for more bytes that never come. */
    if (t->in.p[t->in.at] < 20 || t->in.p[t->in.at] > 24) return taut_tls_fail(t, "failed");
    SecBuffer in[2] = { { (DWORD)taut_buffer_size(&t->in), SECBUFFER_TOKEN, t->in.p + t->in.at }, { 0, SECBUFFER_EMPTY, NULL } };
    SecBufferDesc ins = { SECBUFFER_VERSION, 2, in };
    SECURITY_STATUS s = taut_tls_token(t, &ins);
    if (s == SEC_E_INCOMPLETE_MESSAGE) return TLS_MORE;
    /* The server asks for a certificate of the client. The next call says that there is none. */
    if (s == SEC_I_INCOMPLETE_CREDENTIALS) continue;
    if (s != SEC_E_OK && s != SEC_I_CONTINUE_NEEDED) return taut_tls_fail(t, "failed");
    taut_tls_rest(t, in, 2);
    if (s == SEC_E_OK) {
      if (!t->server && !taut_tls_trusted(t)) return taut_tls_fail(t, "untrusted");
      if (QueryContextAttributesA(&t->context, SECPKG_ATTR_STREAM_SIZES, &t->sizes) != SEC_E_OK) return taut_tls_fail(t, "failed");
      t->ready = 1;
      return TLS_DONE;
    }
  }
  return TLS_MORE;
}
static int taut_tls_open(taut_tls *t) {
  if (!t->ready) return taut_tls_handshake(t);
  if (!taut_buffer_size(&t->in)) return TLS_MORE;
  SecBuffer b[4] = { { (DWORD)taut_buffer_size(&t->in), SECBUFFER_DATA, t->in.p + t->in.at }, { 0, SECBUFFER_EMPTY, NULL },
    { 0, SECBUFFER_EMPTY, NULL }, { 0, SECBUFFER_EMPTY, NULL } };
  SecBufferDesc all = { SECBUFFER_VERSION, 4, b };
  SECURITY_STATUS s = DecryptMessage(&t->context, &all, 0, NULL);
  if (s == SEC_E_INCOMPLETE_MESSAGE) return TLS_MORE;
  if (s == SEC_I_CONTEXT_EXPIRED) return TLS_ENDED;
  if (s != SEC_E_OK && s != SEC_I_RENEGOTIATE) return taut_tls_fail(t, "failed");
  for (int i = 1; i < 4; i++) if (b[i].BufferType == SECBUFFER_DATA) taut_buffer_add(&t->plain, b[i].pvBuffer, b[i].cbBuffer);
  taut_tls_rest(t, b, 4);
  /* A message of the handshake, such as a new key. The older way, a whole new handshake, is refused. */
  if (s == SEC_I_RENEGOTIATE) {
    if (!taut_buffer_size(&t->in)) return taut_tls_fail(t, "failed");
    t->ready = 0;
  }
  return TLS_DONE;
}
static int taut_tls_seal(taut_tls *t, const uint8_t *p, size_t n) {
  /* Schannel needs the answer to the other side first. */
  if (!t->ready) return taut_tls_fail(t, "failed");
  while (n) {
    size_t part = n < t->sizes.cbMaximumMessage ? n : t->sizes.cbMaximumMessage, head = t->sizes.cbHeader;
    uint8_t *to = taut_buffer_room(&t->out, head + part + t->sizes.cbTrailer);
    memcpy(to + head, p, part);
    SecBuffer b[4] = { { (DWORD)head, SECBUFFER_STREAM_HEADER, to }, { (DWORD)part, SECBUFFER_DATA, to + head },
      { t->sizes.cbTrailer, SECBUFFER_STREAM_TRAILER, to + head + part }, { 0, SECBUFFER_EMPTY, NULL } };
    SecBufferDesc all = { SECBUFFER_VERSION, 4, b };
    if (EncryptMessage(&t->context, 0, &all, 0) != SEC_E_OK) return taut_tls_fail(t, "failed");
    t->out.n += b[0].cbBuffer + b[1].cbBuffer + b[2].cbBuffer;
    p += part;
    n -= part;
  }
  return TLS_DONE;
}
static void taut_tls_finish(taut_tls *t) {
  DWORD type = SCHANNEL_SHUTDOWN;
  SecBuffer b = { sizeof type, SECBUFFER_TOKEN, &type };
  SecBufferDesc all = { SECBUFFER_VERSION, 1, &b };
  if (ApplyControlToken(&t->context, &all) == SEC_E_OK) taut_tls_token(t, NULL);
}
static void taut_tls_release(taut_tls *t) {
  if (t->has_context) DeleteSecurityContext(&t->context);
  if (t->has_credentials) FreeCredentialsHandle(&t->credentials);
  if (t->roots) CertCloseStore(t->roots, 0);
  if (t->server) taut_tls_server_free(t->server);
}

#else
#include <dlfcn.h>
/* The libraries are loaded at the first use, so that a program without TLS does not need them. */
static taut_lock taut_tls_loading = TAUT_LOCK_INIT;
static int taut_tls_loaded;
static int taut_tls_symbols(void *library, const char *const *names, void **to, size_t n) {
  for (size_t i = 0; i < n; i++) if (!(to[i] = dlsym(library, names[i]))) return 0;
  return 1;
}
#define TLS_LOAD(library, list) taut_tls_symbols(library, list##_names, (void **)&list, sizeof(list##_names) / sizeof(*list##_names))

#if defined(__APPLE__)
#define CF_FUNCTIONS(X) \
  X(void *, CFDataCreate, (void *, const uint8_t *, long)) \
  X(void *, CFStringCreateWithBytes, (void *, const uint8_t *, long, uint32_t, uint8_t)) \
  X(void *, CFArrayCreateMutable, (void *, long, const void *)) \
  X(void, CFArrayAppendValue, (void *, const void *)) \
  X(void *, CFArrayGetValueAtIndex, (void *, long)) \
  X(void *, CFDictionaryCreate, (void *, const void **, const void **, long, const void *, const void *)) \
  X(long, CFDataGetLength, (void *)) \
  X(const uint8_t *, CFDataGetBytePtr, (void *)) \
  X(void, CFRelease, (void *))
#define SEC_FUNCTIONS(X) \
  X(void *, SSLCreateContext, (void *, int, int)) \
  X(int32_t, SSLSetIOFuncs, (void *, int32_t (*)(void *, void *, size_t *), int32_t (*)(void *, const void *, size_t *))) \
  X(int32_t, SSLSetConnection, (void *, void *)) \
  X(int32_t, SSLSetProtocolVersionMin, (void *, int)) \
  X(int32_t, SSLSetPeerDomainName, (void *, const char *, size_t)) \
  X(int32_t, SSLSetSessionOption, (void *, int, uint8_t)) \
  X(int32_t, SSLHandshake, (void *)) \
  X(int32_t, SSLCopyPeerTrust, (void *, void **)) \
  X(int32_t, SSLRead, (void *, void *, size_t, size_t *)) \
  X(int32_t, SSLWrite, (void *, const void *, size_t, size_t *)) \
  X(int32_t, SSLClose, (void *)) \
  X(int32_t, SSLSetCertificate, (void *, void *)) \
  X(void *, SecCertificateCopyKey, (void *)) \
  X(void *, SecKeyCreateWithData, (void *, void *, void **)) \
  X(void *, SecKeyCopyExternalRepresentation, (void *, void **)) \
  X(void *, SecKeyCreateSignature, (void *, const void *, void *, void **)) \
  X(uint8_t, SecKeyVerifySignature, (void *, const void *, void *, void *, void **)) \
  X(void *, SecPolicyCreateSSL, (uint8_t, void *)) \
  X(int32_t, SecTrustSetPolicies, (void *, void *)) \
  X(int32_t, SecTrustSetAnchorCertificates, (void *, void *)) \
  X(uint8_t, SecTrustEvaluateWithError, (void *, void **)) \
  X(void *, SecCertificateCreateWithData, (void *, void *))
#define MEMBER(result, name, arguments) result (*name) arguments;
#define NAME(result, name, arguments) #name,
static struct { CF_FUNCTIONS(MEMBER) } taut_cf;
static struct { SEC_FUNCTIONS(MEMBER) } taut_sec;
static const char *const taut_cf_names[] = { CF_FUNCTIONS(NAME) }, *const taut_sec_names[] = { SEC_FUNCTIONS(NAME) };
static const void *taut_cf_array;
/* What a server needs in addition. The first two are tables of functions and the others point to texts. The function
 * that joins a certificate and its key is not in the documentation of Apple, and without it a server gets `unavailable`. */
static const char *const taut_apple_names[] = { "kCFTypeDictionaryKeyCallBacks", "kCFTypeDictionaryValueCallBacks", "kSecAttrKeyType", "kSecAttrKeyClass",
  "kSecAttrKeyClassPrivate", "kSecAttrKeyTypeRSA", "kSecAttrKeyTypeECSECPrimeRandom", "kSecKeyAlgorithmRSASignatureMessagePKCS1v15SHA256",
  "kSecKeyAlgorithmECDSASignatureMessageX962SHA256" };
static const void **taut_apple[sizeof taut_apple_names / sizeof *taut_apple_names];
enum { MAC_KEYS, MAC_VALUES, MAC_TYPE, MAC_CLASS, MAC_PRIVATE, MAC_RSA, MAC_CURVE, MAC_SIGN_RSA, MAC_SIGN_CURVE };
static void *(*taut_apple_identity)(void *, void *, void *);
enum { SSL_WOULD_BLOCK = -9803, SSL_CLOSED = -9805, SSL_SERVER_SEEN = -9841 };

static int taut_tls_load(void) {
  LOCK(&taut_tls_loading);
  if (!taut_tls_loaded) {
    void *cf = dlopen("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation", RTLD_NOW | RTLD_LOCAL);
    void *sec = dlopen("/System/Library/Frameworks/Security.framework/Security", RTLD_NOW | RTLD_LOCAL);
    taut_tls_loaded = cf && sec && TLS_LOAD(cf, taut_cf) && TLS_LOAD(sec, taut_sec) &&
      (taut_cf_array = dlsym(cf, "kCFTypeArrayCallBacks")) ? 1 : -1;
    int all = taut_tls_loaded > 0;
    for (size_t i = 0; all && i < sizeof taut_apple / sizeof *taut_apple; i++) all = (taut_apple[i] = dlsym(i < 2 ? cf : sec, taut_apple_names[i])) != NULL;
    if (all) *(void **)&taut_apple_identity = dlsym(sec, "SecIdentityCreate");
  }
  UNLOCK(&taut_tls_loading);
  return taut_tls_loaded > 0;
}
static int32_t taut_tls_pull(void *connection, void *to, size_t *n) {
  taut_tls *t = connection;
  size_t want = *n, have = taut_buffer_size(&t->in);
  *n = want < have ? want : have;
  memcpy(to, t->in.p + t->in.at, *n);
  t->in.at += *n;
  return *n < want ? SSL_WOULD_BLOCK : 0;
}
static int32_t taut_tls_push(void *connection, const void *from, size_t *n) {
  taut_buffer_add(&((taut_tls *)connection)->out, from, *n);
  return 0;
}
/* Appends the certificates of a PEM text to `to`. Returns their number, or 0 if one is wrong. */
static int taut_apple_certificates(void *to, const char *at, size_t n) {
  const char *end = at + n;
  taut_buffer der = { 0 };
  int ok = 1, count = 0;
  for (; ok && taut_pem_next(&at, end, taut_pem_certificate, &der); count++) {
    void *data = taut_cf.CFDataCreate(NULL, der.p, (long)der.n);
    void *certificate = taut_sec.SecCertificateCreateWithData(NULL, data);
    taut_cf.CFRelease(data);
    if ((ok = certificate != NULL)) {
      taut_cf.CFArrayAppendValue(to, certificate);
      taut_cf.CFRelease(certificate);
    }
  }
  free(der.p);
  return ok ? count : 0;
}
/* The key of a PEM text, which has to belong to the certificate with the public key `public`, or NULL. */
static void *taut_apple_key(const char *text, size_t size, void *public) {
  taut_buffer der = { 0 }, plain = { 0 };
  taut_private read;
  void *key = NULL, *half = NULL;
  if (taut_pem_next(&text, text + size, taut_pem_key, &der) && taut_private_read(&der, &read) &&
      (!read.elliptic || (half = taut_sec.SecKeyCopyExternalRepresentation(public, NULL)))) {
    if (read.elliptic) {
      /* The public half and then the secret number with leading zeros. */
      size_t n = (size_t)taut_cf.CFDataGetLength(half), width = n / 2;
      while (read.number.n > width) { ++read.number.p; --read.number.n; }
      taut_buffer_add(&plain, taut_cf.CFDataGetBytePtr(half), n);
      while (plain.n < n + width - read.number.n) taut_buffer_add(&plain, "", 1);
      taut_buffer_add(&plain, read.number.p, read.number.n);
    } else taut_buffer_add(&plain, read.inner.p, read.inner.n);
    const void *names[] = { *taut_apple[MAC_TYPE], *taut_apple[MAC_CLASS] };
    const void *values[] = { *taut_apple[read.elliptic ? MAC_CURVE : MAC_RSA], *taut_apple[MAC_PRIVATE] };
    void *about = taut_cf.CFDictionaryCreate(NULL, names, values, 2, taut_apple[MAC_KEYS], taut_apple[MAC_VALUES]);
    void *data = taut_cf.CFDataCreate(NULL, plain.p, (long)plain.n);
    key = taut_sec.SecKeyCreateWithData(data, about, NULL);
    const void *how = *taut_apple[read.elliptic ? MAC_SIGN_CURVE : MAC_SIGN_RSA];
    void *signature = key ? taut_sec.SecKeyCreateSignature(key, how, data, NULL) : NULL;
    int ok = signature && taut_sec.SecKeyVerifySignature(public, how, data, signature, NULL);
    if (signature) taut_cf.CFRelease(signature);
    if (key && !ok) { taut_cf.CFRelease(key); key = NULL; }
    taut_cf.CFRelease(data);
    taut_cf.CFRelease(about);
  }
  if (half) taut_cf.CFRelease(half);
  free(der.p);
  free(plain.p);
  return key;
}
/* An array with the certificate and its key as one value, and then the other certificates. */
static const char *taut_tls_server(const char *certificates, size_t n, const char *key, size_t m, void **out) {
  if (!taut_tls_load() || !taut_apple_identity) return "unavailable";
  void *read = taut_cf.CFArrayCreateMutable(NULL, 0, taut_cf_array), *identity = NULL;
  const char *reason = "invalid";
  int count = taut_apple_certificates(read, certificates, n);
  if (count) {
    void *first = taut_cf.CFArrayGetValueAtIndex(read, 0), *public = taut_sec.SecCertificateCopyKey(first);
    void *private = public ? taut_apple_key(key, m, public) : NULL;
    if (private && !(identity = taut_apple_identity(NULL, first, private))) reason = "failed";
    if (private) taut_cf.CFRelease(private);
    if (public) taut_cf.CFRelease(public);
  }
  if (identity) {
    *out = taut_cf.CFArrayCreateMutable(NULL, 0, taut_cf_array);
    taut_cf.CFArrayAppendValue(*out, identity);
    for (int i = 1; i < count; i++) taut_cf.CFArrayAppendValue(*out, taut_cf.CFArrayGetValueAtIndex(read, i));
    taut_cf.CFRelease(identity);
    reason = NULL;
  }
  taut_cf.CFRelease(read);
  return reason;
}
static void taut_tls_server_free(void *server) { taut_cf.CFRelease(server); }
static int taut_apple_open(taut_tls *t, int client) {
  void *c = t->context = taut_sec.SSLCreateContext(NULL, client, 0 /* stream */);
  return c && !taut_sec.SSLSetIOFuncs(c, taut_tls_pull, taut_tls_push) && !taut_sec.SSLSetConnection(c, t) &&
    !taut_sec.SSLSetProtocolVersionMin(c, 8 /* TLS 1.2 */);
}
/* Prepares a connection of a server. Its handshake begins with the first bytes of the client. */
static int taut_tls_serve(taut_tls *t, void *server) {
  t->silent = 1;
  return taut_apple_open(t, 0) && !taut_sec.SSLSetCertificate(t->context, server);
}
static const char *taut_tls_start(taut_tls *t, const char *roots, size_t size) {
  if (!taut_tls_load()) return "unavailable";
  if (size) {
    t->roots = taut_cf.CFArrayCreateMutable(NULL, 0, taut_cf_array);
    if (!taut_apple_certificates(t->roots, roots, size)) return "invalid";
  }
  int ok = taut_apple_open(t, 1) && !taut_sec.SSLSetPeerDomainName(t->context, t->host, strlen(t->host)) &&
    !taut_sec.SSLSetSessionOption(t->context, 0 /* stop to check the certificate */, 1);
  return ok ? NULL : "failed";
}
/* Whether the certificate belongs to the host and one of the roots has signed it. */
static int taut_tls_trusted(taut_tls *t) {
  void *trust = NULL;
  if (taut_sec.SSLCopyPeerTrust(t->context, &trust) || !trust) return 0;
  void *host = taut_cf.CFStringCreateWithBytes(NULL, (const uint8_t *)t->host, (long)strlen(t->host), 0x0600 /* ASCII */, 0);
  void *policy = host ? taut_sec.SecPolicyCreateSSL(1, host) : NULL;
  int ok = policy && !taut_sec.SecTrustSetPolicies(trust, policy) &&
    (!t->roots || !taut_sec.SecTrustSetAnchorCertificates(trust, t->roots)) && taut_sec.SecTrustEvaluateWithError(trust, NULL);
  if (policy) taut_cf.CFRelease(policy);
  if (host) taut_cf.CFRelease(host);
  taut_cf.CFRelease(trust);
  return ok;
}
static int taut_tls_handshake(taut_tls *t) {
  if (t->silent && taut_buffer_size(&t->in)) {
    /* The kind of record that a client begins with. For another one, Secure Transport can wait for more bytes that never come. */
    if (t->in.p[t->in.at] != 22) return taut_tls_fail(t, "failed");
    t->silent = 0;
  }
  for (;;) {
    int32_t s = taut_sec.SSLHandshake(t->context);
    if (s == SSL_WOULD_BLOCK) return TLS_MORE;
    if (s == SSL_SERVER_SEEN) {
      if (!taut_tls_trusted(t)) return taut_tls_fail(t, "untrusted");
      continue;
    }
    if (s) return taut_tls_fail(t, "failed");
    t->ready = 1;
    return TLS_DONE;
  }
}
static int taut_tls_open(taut_tls *t) {
  if (!t->ready) return taut_tls_handshake(t);
  size_t n = 0;
  int32_t s = taut_sec.SSLRead(t->context, taut_buffer_room(&t->plain, TLS_RECORD), TLS_RECORD, &n);
  t->plain.n += n;
  if (n) return TLS_DONE;
  if (s == SSL_WOULD_BLOCK) return TLS_MORE;
  if (s == SSL_CLOSED) return TLS_ENDED;
  return s ? taut_tls_fail(t, "failed") : TLS_DONE;
}
static int taut_tls_seal(taut_tls *t, const uint8_t *p, size_t n) {
  while (n) {
    size_t done = 0;
    if (taut_sec.SSLWrite(t->context, p, n, &done)) return taut_tls_fail(t, "failed");
    p += done;
    n -= done;
  }
  return TLS_DONE;
}
static void taut_tls_finish(taut_tls *t) { taut_sec.SSLClose(t->context); }
static void taut_tls_release(taut_tls *t) {
  if (t->context) taut_cf.CFRelease(t->context);
  if (t->roots) taut_cf.CFRelease(t->roots);
}

#else
#define SSL_FUNCTIONS(X) \
  X(int, OPENSSL_init_ssl, (uint64_t, const void *)) \
  X(const void *, TLS_client_method, (void)) \
  X(const void *, TLS_server_method, (void)) \
  X(int, SSL_CTX_use_certificate, (void *, void *)) \
  X(int, SSL_CTX_use_PrivateKey, (void *, void *)) \
  X(int, SSL_CTX_check_private_key, (const void *)) \
  X(void, SSL_set_accept_state, (void *)) \
  X(void *, PEM_read_bio_PrivateKey, (void *, void *, void *, void *)) \
  X(void, EVP_PKEY_free, (void *)) \
  X(void *, SSL_CTX_new, (const void *)) \
  X(void, SSL_CTX_free, (void *)) \
  X(long, SSL_CTX_ctrl, (void *, int, long, void *)) \
  X(int, SSL_CTX_set_default_verify_paths, (void *)) \
  X(void, SSL_CTX_set_verify, (void *, int, void *)) \
  X(void *, SSL_CTX_get_cert_store, (void *)) \
  X(void *, SSL_new, (void *)) \
  X(void, SSL_free, (void *)) \
  X(long, SSL_ctrl, (void *, int, long, void *)) \
  X(void *, SSL_get0_param, (void *)) \
  X(int, SSL_set1_host, (void *, const char *)) \
  X(void, SSL_set_bio, (void *, void *, void *)) \
  X(void, SSL_set_connect_state, (void *)) \
  X(int, SSL_do_handshake, (void *)) \
  X(long, SSL_get_verify_result, (void *)) \
  X(int, SSL_get_error, (void *, int)) \
  X(int, SSL_get_shutdown, (const void *)) \
  X(int, SSL_read, (void *, void *, int)) \
  X(int, SSL_write, (void *, const void *, int)) \
  X(int, SSL_shutdown, (void *)) \
  X(int, X509_VERIFY_PARAM_set1_ip_asc, (void *, const char *)) \
  X(int, X509_STORE_add_cert, (void *, void *)) \
  X(void, X509_free, (void *)) \
  X(void *, PEM_read_bio_X509, (void *, void *, void *, void *)) \
  X(const void *, BIO_s_mem, (void)) \
  X(void *, BIO_new, (const void *)) \
  X(int, BIO_read, (void *, void *, int)) \
  X(int, BIO_write, (void *, const void *, int)) \
  X(int, BIO_free, (void *)) \
  X(void, ERR_clear_error, (void))
#define MEMBER(result, name, arguments) result (*name) arguments;
#define NAME(result, name, arguments) #name,
static struct { SSL_FUNCTIONS(MEMBER) } taut_ssl;
static const char *const taut_ssl_names[] = { SSL_FUNCTIONS(NAME) };
/* With the roots of the system. Reading them takes a while, so all connections share it. */
static void *taut_ssl_system;
enum { SSL_WANT_READ = 2, SSL_SYSCALL = 5, SSL_ZERO_RETURN = 6, SSL_ENDED = 2 };

static void *taut_ssl_context(int server) {
  void *c = taut_ssl.SSL_CTX_new(server ? taut_ssl.TLS_server_method() : taut_ssl.TLS_client_method());
  if (!c) return NULL;
  taut_ssl.SSL_CTX_ctrl(c, 123 /* the oldest version */, 0x0303 /* TLS 1.2 */, NULL);
  taut_ssl.SSL_CTX_set_verify(c, server ? 0 : 1 /* the certificate has to be right */, NULL);
  return c;
}
static int taut_tls_load(void) {
  LOCK(&taut_tls_loading);
  if (!taut_tls_loaded) {
    void *library = dlopen("libssl.so.3", RTLD_NOW | RTLD_LOCAL);
    if (!library) library = dlopen("libssl.so.1.1", RTLD_NOW | RTLD_LOCAL);
    taut_tls_loaded = library && TLS_LOAD(library, taut_ssl) &&
      /* Without a cleanup at the end of the program, because other threads can still be connecting then. */
      taut_ssl.OPENSSL_init_ssl(0x80000, NULL) && (taut_ssl_system = taut_ssl_context(0)) ? 1 : -1;
    if (taut_tls_loaded > 0) taut_ssl.SSL_CTX_set_default_verify_paths(taut_ssl_system);
  }
  UNLOCK(&taut_tls_loading);
  return taut_tls_loaded > 0;
}
static int taut_ssl_open(taut_tls *t, void *context) {
  if (!(t->ssl = taut_ssl.SSL_new(context))) return 0;
  t->arrived = taut_ssl.BIO_new(taut_ssl.BIO_s_mem());
  t->leaving = taut_ssl.BIO_new(taut_ssl.BIO_s_mem());
  if (!t->arrived || !t->leaving) {
    taut_ssl.BIO_free(t->arrived);
    taut_ssl.BIO_free(t->leaving);
    return 0;
  }
  taut_ssl.SSL_set_bio(t->ssl, t->arrived, t->leaving);
  return 1;
}
/* A server with these certificates, its own first, and this key, or NULL. */
static void *taut_ssl_server(const char *certificates, size_t n, const char *key, size_t m) {
  void *context = taut_ssl_context(1), *text = taut_ssl.BIO_new(taut_ssl.BIO_s_mem()), *secret = taut_ssl.BIO_new(taut_ssl.BIO_s_mem()), *one;
  int ok = context && text && secret && n && m && n <= INT32_MAX && m <= INT32_MAX, count = 0;
  if (ok) {
    taut_ssl.BIO_write(text, certificates, (int)n);
    taut_ssl.BIO_write(secret, key, (int)m);
  }
  for (; ok && (one = taut_ssl.PEM_read_bio_X509(text, NULL, NULL, NULL)); count++) {
    ok = count ? taut_ssl.SSL_CTX_ctrl(context, 89 /* add to the chain */, 1 /* and keep a reference */, one) > 0
      : taut_ssl.SSL_CTX_use_certificate(context, one) > 0;
    taut_ssl.X509_free(one);
  }
  /* The empty password keeps OpenSSL from asking for one at the terminal. */
  void *private = ok && count ? taut_ssl.PEM_read_bio_PrivateKey(secret, NULL, NULL, "") : NULL;
  ok = private && taut_ssl.SSL_CTX_use_PrivateKey(context, private) > 0 && taut_ssl.SSL_CTX_check_private_key(context) > 0;
  if (private) taut_ssl.EVP_PKEY_free(private);
  taut_ssl.BIO_free(text);
  taut_ssl.BIO_free(secret);
  taut_ssl.ERR_clear_error();
  if (ok) return context;
  if (context) taut_ssl.SSL_CTX_free(context);
  return NULL;
}
static const char *taut_tls_server(const char *certificates, size_t n, const char *key, size_t m, void **out) {
  if (!taut_tls_load()) return "unavailable";
  *out = taut_ssl_server(certificates, n, key, m);
  return *out ? NULL : "invalid";
}
static void taut_tls_server_free(void *server) { taut_ssl.SSL_CTX_free(server); }
/* Prepares a connection of a server. Its handshake begins with the first bytes of the client. */
static int taut_tls_serve(taut_tls *t, void *server) {
  if (!taut_ssl_open(t, server)) return 0;
  taut_ssl.SSL_set_accept_state(t->ssl);
  return 1;
}
static const char *taut_tls_start(taut_tls *t, const char *roots, size_t size) {
  if (!taut_tls_load()) return "unavailable";
  void *context = taut_ssl_system;
  if (size) {
    context = t->context = taut_ssl_context(0);
    void *text = taut_ssl.BIO_new(taut_ssl.BIO_s_mem()), *certificate;
    if (!context || !text || size > INT32_MAX) return "failed";
    taut_ssl.BIO_write(text, roots, (int)size);
    int ok = 1, count = 0;
    for (; ok && (certificate = taut_ssl.PEM_read_bio_X509(text, NULL, NULL, NULL)); count++) {
      ok = taut_ssl.X509_STORE_add_cert(taut_ssl.SSL_CTX_get_cert_store(context), certificate);
      taut_ssl.X509_free(certificate);
    }
    taut_ssl.BIO_free(text);
    taut_ssl.ERR_clear_error();
    if (!ok || !count) return "invalid";
  }
  if (!taut_ssl_open(t, context)) return "failed";
  /* The host is an address or a name, and only a name is sent to the server. */
  if (!taut_ssl.X509_VERIFY_PARAM_set1_ip_asc(taut_ssl.SSL_get0_param(t->ssl), t->host) &&
      (!taut_ssl.SSL_set1_host(t->ssl, t->host) || !taut_ssl.SSL_ctrl(t->ssl, 55 /* SNI */, 0, t->host))) return "invalid";
  taut_ssl.SSL_set_connect_state(t->ssl);
  return NULL;
}
static int taut_tls_result(taut_tls *t, int result) {
  char room[4096];
  int error = result > 0 ? 0 : taut_ssl.SSL_get_error(t->ssl, result), n;
  while ((n = taut_ssl.BIO_read(t->leaving, room, sizeof room)) > 0) taut_buffer_add(&t->out, room, (size_t)n);
  taut_ssl.ERR_clear_error();
  if (!error) return TLS_DONE;
  if (error == SSL_WANT_READ) return TLS_MORE;
  if (error == SSL_ZERO_RETURN) return TLS_ENDED;
  /* OpenSSL 3.5 reports this if the server, such as one in Java, says "canceled" before it announces the end.
   * The flag is only set by the announcement. After a fatal message, the error is another one. */
  if (error == SSL_SYSCALL && taut_ssl.SSL_get_shutdown(t->ssl) & SSL_ENDED) return TLS_ENDED;
  return taut_tls_fail(t, taut_ssl.SSL_get_verify_result(t->ssl) ? "untrusted" : "failed");
}
static void taut_tls_feed(taut_tls *t) {
  size_t n = taut_buffer_size(&t->in);
  if (n) taut_ssl.BIO_write(t->arrived, t->in.p + t->in.at, (int)n);
  t->in.at = t->in.n;
  taut_ssl.ERR_clear_error();
}
static int taut_tls_handshake(taut_tls *t) {
  taut_tls_feed(t);
  int r = taut_tls_result(t, taut_ssl.SSL_do_handshake(t->ssl));
  t->ready = r == TLS_DONE;
  return r == TLS_ENDED ? taut_tls_fail(t, "closed") : r;
}
static int taut_tls_open(taut_tls *t) {
  if (!t->ready) {
    int r = taut_tls_handshake(t);
    if (r != TLS_DONE) return r;
  }
  taut_tls_feed(t);
  int n = taut_ssl.SSL_read(t->ssl, taut_buffer_room(&t->plain, TLS_RECORD), TLS_RECORD);
  if (n > 0) t->plain.n += (size_t)n;
  return taut_tls_result(t, n);
}
static int taut_tls_seal(taut_tls *t, const uint8_t *p, size_t n) {
  if (!n) return TLS_DONE;
  taut_ssl.ERR_clear_error();
  return taut_tls_result(t, taut_ssl.SSL_write(t->ssl, p, (int)n)) == TLS_DONE ? TLS_DONE : taut_tls_fail(t, "failed");
}
static void taut_tls_finish(taut_tls *t) { taut_tls_result(t, taut_ssl.SSL_shutdown(t->ssl) < 0 ? -1 : 1); }
static void taut_tls_release(taut_tls *t) {
  if (t->ssl) taut_ssl.SSL_free(t->ssl);
  if (t->context) taut_ssl.SSL_CTX_free(t->context);
}
#endif
#undef MEMBER
#undef NAME
#endif


static void taut_tls_free(taut_tls *t) {
  taut_tls_release(t);
  free(t->in.p);
  free(t->out.p);
  free(t->plain.p);
  free(t);
}
