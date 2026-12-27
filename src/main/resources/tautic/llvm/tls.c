/* TLS, by the library of the system: OpenSSL on Linux, Secure Transport on macOS and
 * Schannel on Windows. The functions here only turn plain bytes into encrypted ones and back. net.c moves
 * the encrypted bytes, so that waiting works as for a plain socket. The caller holds `lock`. */
#ifdef _WIN32
#define SECURITY_WIN32
#include <wincrypt.h>
#include <security.h>
#include <schannel.h>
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
#elif defined(__APPLE__)
  void *context, *roots;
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
/* The next certificate of a PEM text as DER in `der`, or 0. */
static int taut_pem_next(const char **at, const char *end, taut_buffer *der) {
  static const char begin[] = "-----BEGIN CERTIFICATE-----";
  size_t mark = sizeof begin - 1;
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
    for (; ok && taut_pem_next(&at, end, &der); count++)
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
static SECURITY_STATUS taut_tls_token(taut_tls *t, SecBufferDesc *in) {
  DWORD flags = ISC_REQ_SEQUENCE_DETECT | ISC_REQ_REPLAY_DETECT | ISC_REQ_CONFIDENTIALITY | ISC_REQ_EXTENDED_ERROR |
    ISC_REQ_ALLOCATE_MEMORY | ISC_REQ_STREAM | ISC_REQ_MANUAL_CRED_VALIDATION | ISC_REQ_USE_SUPPLIED_CREDS, got;
  SecBuffer out = { 0, SECBUFFER_TOKEN, NULL };
  SecBufferDesc outs = { SECBUFFER_VERSION, 1, &out };
  SECURITY_STATUS s = InitializeSecurityContextA(&t->credentials, t->has_context ? &t->context : NULL, t->host, flags, 0, 0, in, 0,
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
  if (!t->has_context && taut_tls_token(t, NULL) != SEC_I_CONTINUE_NEEDED) return taut_tls_fail(t, "failed");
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
      if (!taut_tls_trusted(t)) return taut_tls_fail(t, "untrusted");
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
  /* Schannel needs the answer to the server first. */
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
enum { SSL_WOULD_BLOCK = -9803, SSL_CLOSED = -9805, SSL_SERVER_SEEN = -9841 };

static int taut_tls_load(void) {
  LOCK(&taut_tls_loading);
  if (!taut_tls_loaded) {
    void *cf = dlopen("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation", RTLD_NOW | RTLD_LOCAL);
    void *sec = dlopen("/System/Library/Frameworks/Security.framework/Security", RTLD_NOW | RTLD_LOCAL);
    taut_tls_loaded = cf && sec && TLS_LOAD(cf, taut_cf) && TLS_LOAD(sec, taut_sec) &&
      (taut_cf_array = dlsym(cf, "kCFTypeArrayCallBacks")) ? 1 : -1;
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
static const char *taut_tls_start(taut_tls *t, const char *roots, size_t size) {
  if (!taut_tls_load()) return "unavailable";
  if (size) {
    const char *at = roots, *end = roots + size;
    taut_buffer der = { 0 };
    int ok = 1, count = 0;
    t->roots = taut_cf.CFArrayCreateMutable(NULL, 0, taut_cf_array);
    for (; ok && taut_pem_next(&at, end, &der); count++) {
      void *data = taut_cf.CFDataCreate(NULL, der.p, (long)der.n);
      void *certificate = taut_sec.SecCertificateCreateWithData(NULL, data);
      taut_cf.CFRelease(data);
      if ((ok = certificate != NULL)) {
        taut_cf.CFArrayAppendValue(t->roots, certificate);
        taut_cf.CFRelease(certificate);
      }
    }
    free(der.p);
    if (!ok || !count) return "invalid";
  }
  void *c = t->context = taut_sec.SSLCreateContext(NULL, 1 /* client */, 0 /* stream */);
  int ok = c && !taut_sec.SSLSetIOFuncs(c, taut_tls_pull, taut_tls_push) && !taut_sec.SSLSetConnection(c, t) &&
    !taut_sec.SSLSetProtocolVersionMin(c, 8 /* TLS 1.2 */) && !taut_sec.SSLSetPeerDomainName(c, t->host, strlen(t->host)) &&
    !taut_sec.SSLSetSessionOption(c, 0 /* stop to check the certificate */, 1);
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

#if defined(_WIN32) || defined(__APPLE__)
/* The systems want the key of a server in a store of their own. */
static const char *taut_tls_server(const char *certificates, size_t n, const char *key, size_t m, void **out) {
  (void)certificates; (void)n; (void)key; (void)m; (void)out;
  return "unavailable";
}
static void taut_tls_server_free(void *server) { (void)server; }
static int taut_tls_serve(taut_tls *t, void *server) { (void)t; (void)server; return 0; }
#endif

static void taut_tls_free(taut_tls *t) {
  taut_tls_release(t);
  free(t->in.p);
  free(t->out.p);
  free(t->plain.p);
  free(t);
}
