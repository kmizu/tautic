/* TCP sockets and random bytes. The results and the reasons for failures are those of HostOps.java. */
#ifdef _WIN32
#include <winsock2.h>
#include <ws2tcpip.h>
#undef TEXT
#define TEXT(v) PTR(taut_text, v)
typedef SOCKET taut_fd;
#define poll WSAPoll
#define close_fd closesocket
#define SHUT_RDWR SD_BOTH
#define NET_ERROR() WSAGetLastError()
#define NET(name) WSA##name
#define MSG_NOSIGNAL 0
/* From advapi32. The name is that of the DLL, and RtlGenRandom is a macro for it. */
BOOLEAN NTAPI SystemFunction036(PVOID, ULONG);
#else
#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
typedef int taut_fd;
#define INVALID_SOCKET (-1)
#define close_fd close
#define NET_ERROR() errno
#define NET(name) name
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif
#endif

static const char *taut_net_reason(int e) {
  switch (e) {
    case NET(ECONNREFUSED): return "refused";
    case NET(ETIMEDOUT): return "timeout";
    case NET(EADDRINUSE): return "in use";
    case NET(EACCES): return "denied";
    case NET(EHOSTUNREACH): case NET(ENETUNREACH): return "unreachable";
    case NET(ECONNRESET): case NET(ECONNABORTED): case NET(ENOTCONN): return "closed";
#ifndef _WIN32
    case EPERM: return "denied";
    case EPIPE: return "closed";
#endif
    default: return "failed";
  }
}
static int taut_net_later(int e) {
#ifdef _WIN32
  return e == WSAEWOULDBLOCK;
#else
  return e == EAGAIN || e == EWOULDBLOCK || e == EINPROGRESS || e == EINTR;
#endif
}

/* Sends encrypted bytes without waiting. Returns whether all have left. */
static int taut_tls_flush(taut_tls *t, taut_fd fd) {
  while (taut_buffer_size(&t->out)) {
    size_t left = taut_buffer_size(&t->out);
    int64_t n = send(fd, (const char *)t->out.p + t->out.at, left > 1 << 30 ? 1 << 30 : (int)left, MSG_NOSIGNAL);
    if (n < 0) {
      if (!taut_net_later(NET_ERROR())) taut_tls_fail(t, taut_net_reason(NET_ERROR()));
      return 0;
    }
    t->out.at += (size_t)n;
  }
  t->out.at = t->out.n = 0;
  return 1;
}
/* Receives encrypted bytes without waiting. Returns whether there were any. */
static int taut_tls_fill(taut_tls *t, taut_fd fd) {
  enum { ROOM = 32768 };
  int64_t n = recv(fd, (char *)taut_buffer_room(&t->in, ROOM), ROOM, 0);
  if (n > 0) { t->in.n += (size_t)n; return 1; }
  /* An end that TLS does not announce can be the work of a third party. */
  if (!n || !taut_net_later(NET_ERROR())) taut_tls_fail(t, n ? taut_net_reason(NET_ERROR()) : "closed");
  return 0;
}
/* Decrypts what has arrived. Returns whether the program has something to read: bytes, the end or a failure. */
static int taut_tls_arrived(taut_tls *t, taut_fd fd) {
  while (!taut_buffer_size(&t->plain) && !t->ended && !t->broken) {
    int r = taut_tls_open(t);
    if (r == TLS_ENDED) t->ended = 1;
    /* Answers to the server. If they do not leave now, they leave with the next bytes. */
    if (r != TLS_FAILED) taut_tls_flush(t, fd);
    if (r == TLS_MORE && !taut_tls_fill(t, fd)) break;
  }
  return taut_buffer_size(&t->plain) || t->ended || t->broken;
}
/* Encrypts and sends bytes without waiting. Returns how many the program must not send again.
 * If encrypted bytes have to stay behind, the last plain byte is not counted. The program then
 * sends it again, which sends the rest instead, so that "all sent" means the same as without TLS. */
static size_t taut_tls_send(taut_tls *t, taut_fd fd, const char *text, size_t n) {
  const uint8_t *p = (const uint8_t *)text;
  size_t done = 0;
  if (t->broken || !taut_tls_flush(t, fd) || !n) return 0;
  if (t->owed) {
    if (*p != t->last) { taut_tls_fail(t, "failed"); return 0; }
    t->owed = 0;
    done = 1;
  }
  while (done < n) {
    size_t part = n - done < TLS_RECORD ? n - done : TLS_RECORD;
    if (taut_tls_seal(t, p + done, part) != TLS_DONE) return 0;
    done += part;
    if (!taut_tls_flush(t, fd)) {
      t->owed = 1;
      t->last = p[--done];
      break;
    }
  }
  return done;
}
/* Tells the server that the connection ends. Bytes that nobody has read would make the system
 * reset the connection, and the server could lose the last ones that were sent. */
static void taut_tls_goodbye(taut_tls *t, taut_fd fd) {
  if (!t->broken && t->ready && !taut_buffer_size(&t->out)) {
    taut_tls_finish(t);
    taut_tls_flush(t, fd);
  }
  for (int i = 0; i < 16 && !t->broken; i++) {
    t->in.at = t->in.n = 0;
    if (!taut_tls_fill(t, fd)) break;
  }
}

/* A socket has the number `turn * SOCKETS + slot`, so that the number of a closed socket never
 * means a later one. A thread that uses a socket counts in `users`, and the last one closes it. */
enum { SOCKETS = 1 << 20 };
typedef struct { taut_fd fd; taut_tls *tls; int64_t turn; uint32_t users; uint8_t open, closing; } taut_socket;
static taut_lock taut_net = TAUT_LOCK_INIT;
static taut_socket *taut_sockets;
static uint32_t *taut_free_sockets;
static size_t taut_socket_count, taut_socket_cap, taut_free_count;

static int64_t taut_net_add(taut_fd fd) {
  size_t i = SOCKETS;
  int64_t id = -1;
  LOCK(&taut_net);
  if (taut_free_count) i = taut_free_sockets[--taut_free_count];
  else if (taut_socket_count < SOCKETS) {
    if (taut_socket_count == taut_socket_cap) {
      taut_socket_cap = taut_socket_cap ? 2 * taut_socket_cap : 16;
      taut_sockets = realloc(taut_sockets, taut_socket_cap * sizeof(*taut_sockets));
      taut_free_sockets = realloc(taut_free_sockets, taut_socket_cap * sizeof(*taut_free_sockets));
      if (!taut_sockets || !taut_free_sockets) abort();
    }
    i = taut_socket_count++;
    taut_sockets[i].turn = 0;
  }
  if (i < SOCKETS) {
    taut_socket *s = &taut_sockets[i];
    *s = (taut_socket){ .fd = fd, .turn = s->turn + 1, .open = 1 };
    id = s->turn * SOCKETS + (int64_t)i;
  }
  UNLOCK(&taut_net);
  if (id < 0) close_fd(fd);
  return id;
}
/* The caller holds the lock. */
static taut_socket *taut_net_find(V v) {
  int64_t id = IS_WORD(v) ? (int64_t)v >> 1 : -1;
  if (id < 0 || (size_t)(id % SOCKETS) >= taut_socket_count) return NULL;
  taut_socket *s = &taut_sockets[id % SOCKETS];
  return s->open && s->turn == id / SOCKETS ? s : NULL;
}
static void taut_net_free(taut_socket *s) {
  if (s->tls) {
    taut_tls_goodbye(s->tls, s->fd);
    taut_tls_free(s->tls);
  }
  close_fd(s->fd);
  s->closing = 0;
  taut_free_sockets[taut_free_count++] = (uint32_t)(s - taut_sockets);
}
static taut_fd taut_net_enter(V id, taut_tls **tls) {
  LOCK(&taut_net);
  taut_socket *s = taut_net_find(id);
  if (s) ++s->users;
  taut_fd fd = s ? s->fd : INVALID_SOCKET;
  *tls = s ? s->tls : NULL;
  UNLOCK(&taut_net);
  return fd;
}
static void taut_net_leave(V id) {
  LOCK(&taut_net);
  taut_socket *s = &taut_sockets[((int64_t)id >> 1) % SOCKETS];
  if (!--s->users && s->closing) taut_net_free(s);
  UNLOCK(&taut_net);
}
static int taut_net_is_open(V id) {
  LOCK(&taut_net);
  int open = taut_net_find(id) != NULL;
  UNLOCK(&taut_net);
  return open;
}
static int taut_net_close(V id) {
  LOCK(&taut_net);
  taut_socket *s = taut_net_find(id);
  if (s) {
    s->open = 0;
    s->closing = 1;
    /* Without other users this is an ordinary close, which still sends what is in the buffer. */
    if (s->users) shutdown(s->fd, SHUT_RDWR);
    else taut_net_free(s);
  }
  UNLOCK(&taut_net);
  return s != NULL;
}

static int64_t taut_ticks(void) {
#ifdef _WIN32
  return (int64_t)GetTickCount64();
#else
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
#endif
}
/* The time in milliseconds at which `wait` is over, or INT64_MAX without a limit. */
static int64_t taut_net_until(V wait) {
  int64_t w = IS_WORD(wait) ? (int64_t)wait >> 1 : 0;
  return w > 0 && w < (int64_t)1 << 50 ? taut_ticks() + w : INT64_MAX;
}
/* Waits until the socket is ready. Returns a reason, or NULL. `id` is the number of the socket
 * if another thread may close it. It wakes up now and then to see that or a cancellation.
 * Printed lines leave first, because a reader of the output may be what this waits for. */
static const char *taut_net_wait(taut_fd fd, int events, int64_t until, V id) {
  fflush(stdout);
  for (;;) {
    if (taut_cancelled() || (id != TAUT_NONE && !taut_net_is_open(id))) return "closed";
    int64_t left = until == INT64_MAX ? 100 : until - taut_ticks();
    if (left < 0) left = 0;
    struct pollfd p = { .fd = fd, .events = (short)events };
    int n = poll(&p, 1, (int)(left < 100 ? left : 100));
    if (n > 0) return NULL;
    if (n < 0 && !taut_net_later(NET_ERROR())) return taut_net_reason(NET_ERROR());
    if (until != INT64_MAX && taut_ticks() >= until) return "timeout";
  }
}

static void taut_net_start(void) {
#ifdef _WIN32
  static _Atomic int started;
  if (!started) {
    WSADATA data;
    WSAStartup(MAKEWORD(2, 2), &data);
    started = 1;
  }
#endif
}
static int taut_net_prepare(taut_fd fd) {
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, (const char *)&one, sizeof one);
#ifdef SO_NOSIGPIPE
  setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
#ifdef _WIN32
  u_long on = 1;
  return !ioctlsocket(fd, FIONBIO, &on);
#else
  fcntl(fd, F_SETFD, FD_CLOEXEC);
  return !fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
#endif
}
/* The addresses of a host, or NULL with a reason. */
static struct addrinfo *taut_net_addresses(V host, V port, const char **reason) {
  taut_str s = taut_str_of(host);
  char name[256], service[8];
  int64_t p = IS_WORD(port) ? (int64_t)port >> 1 : -1;
  taut_net_start();
  *reason = "invalid";
  if (p < 0 || p > 65535 || !s.n || memchr(s.p, 0, s.n)) return NULL;
  *reason = "unknown host";
  if (s.n >= sizeof name || !s.ascii) return NULL;
  memcpy(name, s.p, s.n);
  name[s.n] = 0;
  snprintf(service, sizeof service, "%d", (int)p);
  struct addrinfo hints = { .ai_family = AF_UNSPEC, .ai_socktype = SOCK_STREAM }, *found = NULL;
  return getaddrinfo(name, service, &hints, &found) ? NULL : found;
}
/* The address without the port, as Java writes it. */
static V taut_net_peer(taut_fd fd) {
  struct sockaddr_storage a;
  socklen_t n = sizeof a;
  char out[64] = "";
  if (!getpeername(fd, (struct sockaddr *)&a, &n)) {
    const unsigned char *b = NULL;
    if (a.ss_family == AF_INET) b = (const unsigned char *)&((struct sockaddr_in *)&a)->sin_addr;
    else if (a.ss_family == AF_INET6) {
      const unsigned char *x = (const unsigned char *)&((struct sockaddr_in6 *)&a)->sin6_addr;
      static const unsigned char mapped[12] = { [10] = 255, [11] = 255 };
      if (!memcmp(x, mapped, 12)) b = x + 12;
      else for (int i = 0, at = 0; i < 16; i += 2)
        at += snprintf(out + at, sizeof out - (size_t)at, i ? ":%x" : "%x", x[i] << 8 | x[i + 1]);
    }
    if (b) snprintf(out, sizeof out, "%d.%d.%d.%d", b[0], b[1], b[2], b[3]);
  }
  return taut_text_copy(out, strlen(out), 1);
}

/* The operations return NULL and set `out`, or return the reason for the failure. */
static const char *taut_net_opened(taut_fd fd, V second, V *out) {
  int64_t id = taut_net_add(fd);
  if (id < 0) { taut_drop(second); return "failed"; }
  *out = taut_cons(taut_str_from_z(WORD(id)), taut_cons(second, WORD(taut_tag_nil)));
  return NULL;
}
static const char *taut_net_connect(V host, V port, V wait, V *out) {
  const char *reason;
  int64_t until = taut_net_until(wait);
  if (port == WORD(0)) return "invalid";
  struct addrinfo *all = taut_net_addresses(host, port, &reason);
  if (!all) return reason;
  taut_fd fd = INVALID_SOCKET;
  for (struct addrinfo *a = all; a; a = a->ai_next) {
    fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
    if (fd == INVALID_SOCKET) { reason = taut_net_reason(NET_ERROR()); continue; }
    reason = "failed";
    if (taut_net_prepare(fd)) {
      reason = NULL;
      if (connect(fd, a->ai_addr, (socklen_t)a->ai_addrlen)) {
        int e = NET_ERROR();
        if (!taut_net_later(e)) reason = taut_net_reason(e);
        else if (!(reason = taut_net_wait(fd, POLLOUT, until, TAUT_NONE))) {
          socklen_t n = sizeof e;
          e = 0;
          if (getsockopt(fd, SOL_SOCKET, SO_ERROR, (char *)&e, &n)) e = NET_ERROR();
          if (e) reason = taut_net_reason(e);
        }
      }
    }
    if (!reason) break;
    close_fd(fd);
  }
  freeaddrinfo(all);
  return reason ? reason : taut_net_opened(fd, taut_net_peer(fd), out);
}
static const char *taut_net_listen(V host, V port, V *out) {
  const char *reason;
  struct addrinfo *all = taut_net_addresses(host, port, &reason), *a = all;
  if (!all) return reason;
  /* A name such as localhost can have addresses of both kinds. */
  while (a && a->ai_family != AF_INET) a = a->ai_next;
  if (!a) a = all;
  taut_fd fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
  struct sockaddr_storage bound;
  socklen_t n = sizeof bound;
  int one = 1, zero = 0;
  reason = NULL;
  if (fd != INVALID_SOCKET) {
#ifdef _WIN32
    setsockopt(fd, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&one, sizeof one);
#else
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
#endif
    if (a->ai_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, (const char *)&zero, sizeof zero);
  }
  if (fd == INVALID_SOCKET || !taut_net_prepare(fd) || bind(fd, a->ai_addr, (socklen_t)a->ai_addrlen) ||
      listen(fd, SOMAXCONN) || getsockname(fd, (struct sockaddr *)&bound, &n)) reason = taut_net_reason(NET_ERROR());
  freeaddrinfo(all);
  if (reason) {
    if (fd != INVALID_SOCKET) close_fd(fd);
    return reason;
  }
  unsigned p = ntohs(bound.ss_family == AF_INET6 ? ((struct sockaddr_in6 *)&bound)->sin6_port : ((struct sockaddr_in *)&bound)->sin_port);
  return taut_net_opened(fd, taut_str_from_z(WORD(p)), out);
}
static const char *taut_net_accept(V id, V wait, V *out) {
  int64_t until = taut_net_until(wait);
  taut_tls *tls;
  taut_fd fd = taut_net_enter(id, &tls), got = INVALID_SOCKET;
  if (fd == INVALID_SOCKET) return "closed";
  const char *reason = NULL;
  while (!reason && got == INVALID_SOCKET) {
    if ((reason = taut_net_wait(fd, POLLIN, until, id))) break;
    got = accept(fd, NULL, NULL);
    if (got != INVALID_SOCKET) break;
    int e = NET_ERROR();
    /* Another thread can be faster, and a client can give up before it is accepted. */
    if (!taut_net_later(e) && e != NET(ECONNABORTED)) reason = taut_net_is_open(id) ? taut_net_reason(e) : "closed";
  }
  taut_net_leave(id);
  if (reason) return reason;
  if (!taut_net_prepare(got)) { close_fd(got); return "failed"; }
  return taut_net_opened(got, taut_net_peer(got), out);
}
static const char *taut_net_receive(V id, V limit, V wait, V *out) {
  enum { ROOM = 65536 };
  char room[ROOM];
  int64_t until = taut_net_until(wait), n = -1;
  if (IS_WORD(limit) ? (int64_t)limit >> 1 < 1 : PTR(taut_head, limit)->tag) return "invalid";
  size_t most = IS_WORD(limit) && limit >> 1 < ROOM ? (size_t)(limit >> 1) : ROOM;
  taut_tls *tls;
  taut_fd fd = taut_net_enter(id, &tls);
  if (fd == INVALID_SOCKET) return "closed";
  const char *reason = NULL;
  while (tls && !reason && n < 0) {
    LOCK(&tls->lock);
    int arrived = taut_tls_arrived(tls, fd);
    size_t have = taut_buffer_size(&tls->plain);
    if (arrived && !have) reason = tls->ended ? NULL : tls->broken;
    if (arrived && !reason) {
      n = (int64_t)(have < most ? have : most);
      if (n) memcpy(room, tls->plain.p + tls->plain.at, (size_t)n);
      tls->plain.at += (size_t)n;
    }
    UNLOCK(&tls->lock);
    if (!arrived) reason = taut_net_wait(fd, POLLIN, until, id);
  }
  /* The bytes are often here already, so it only waits if they are not. */
  while (!tls && !reason && (n = recv(fd, room, (int)most, 0)) < 0) {
    int e = NET_ERROR();
    reason = taut_net_later(e) ? taut_net_wait(fd, POLLIN, until, id) : taut_net_reason(e);
  }
  if (!reason && !taut_net_is_open(id)) reason = "closed";
  taut_net_leave(id);
  if (!reason) *out = taut_text_of(room, (size_t)n);
  return reason;
}
static const char *taut_net_send(V id, V bytes, V wait) {
  int64_t until = taut_net_until(wait);
  taut_str s = taut_str_of(bytes);
  taut_tls *tls;
  taut_fd fd = taut_net_enter(id, &tls);
  if (fd == INVALID_SOCKET) return "closed";
  const char *reason = NULL;
  while (tls && !reason && s.n) {
    LOCK(&tls->lock);
    size_t n = taut_tls_send(tls, fd, s.p, s.n);
    reason = tls->broken;
    UNLOCK(&tls->lock);
    s.p += n;
    s.n -= n;
    if (!reason && s.n) reason = taut_net_wait(fd, POLLOUT, until, id);
  }
  while (!reason && s.n) {
    int64_t n = send(fd, s.p, s.n > 1 << 30 ? 1 << 30 : (int)s.n, MSG_NOSIGNAL);
    if (n >= 0) { s.p += n; s.n -= (size_t)n; continue; }
    int e = NET_ERROR();
    reason = taut_net_later(e) ? taut_net_wait(fd, POLLOUT, until, id) : taut_net_reason(e);
  }
  taut_net_leave(id);
  return reason;
}

static const char *taut_net_send_some(V id, V bytes, V *out) {
  taut_str s = taut_str_of(bytes);
  taut_tls *tls;
  taut_fd fd = taut_net_enter(id, &tls);
  if (fd == INVALID_SOCKET) return "closed";
  const char *reason = NULL;
  int64_t n = 0;
  if (tls) {
    LOCK(&tls->lock);
    n = (int64_t)taut_tls_send(tls, fd, s.p, s.n);
    reason = tls->broken;
    UNLOCK(&tls->lock);
  } else if (s.n) n = send(fd, s.p, s.n > 1 << 30 ? 1 << 30 : (int)s.n, MSG_NOSIGNAL);
  int e = n < 0 ? NET_ERROR() : 0;
  taut_net_leave(id);
  if (reason) return reason;
  if (n < 0 && !taut_net_later(e)) return taut_net_reason(e);
  *out = taut_cons(taut_str_from_z(WORD(n < 0 ? 0 : n)), WORD(taut_tag_nil));
  return NULL;
}
/* Makes a connection private. `host` is the name in the certificate. `roots` are the certificates to trust
 * as a PEM text, or empty for those of the system. */
static const char *taut_net_start_tls(V id, V host, V roots, V wait) {
  int64_t until = taut_net_until(wait);
  taut_str h = taut_str_of(host), r = taut_str_of(roots);
  if (!h.n || h.n >= sizeof((taut_tls *)NULL)->host || !h.ascii || memchr(h.p, 0, h.n)) return "invalid";
  taut_tls *before;
  taut_fd fd = taut_net_enter(id, &before);
  if (fd == INVALID_SOCKET) return "closed";
  taut_tls *t = calloc(1, sizeof *t);
  if (!t) abort();
  t->lock = (taut_lock)TAUT_LOCK_INIT;
  memcpy(t->host, h.p, h.n);
  const char *reason = before ? "invalid" : taut_tls_start(t, (const char *)r.p, r.n);
  while (!reason) {
    int step = t->ready ? TLS_DONE : taut_tls_handshake(t);
    /* After a failure, these bytes tell the server about it. */
    int sent = taut_tls_flush(t, fd);
    if ((reason = t->broken) || (sent && step == TLS_DONE)) break;
    if (!sent) reason = taut_net_wait(fd, POLLOUT, until, id);
    else if (!taut_tls_fill(t, fd) && !(reason = t->broken)) reason = taut_net_wait(fd, POLLIN, until, id);
  }
  if (!reason) {
    LOCK(&taut_net);
    taut_socket *s = taut_net_find(id);
    if (!s) reason = "closed";
    else if (s->tls) reason = "invalid";
    else s->tls = t;
    UNLOCK(&taut_net);
  }
  if (reason) taut_tls_free(t);
  taut_net_leave(id);
  return reason;
}
static size_t taut_net_gather(V list, int events, struct pollfd *to, taut_tls **tls, V *ids, size_t n) {
  for (V p = list; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1], n++) {
    ids[n] = PTR(taut_ctor, p)->fields[0];
    to[n] = (struct pollfd){ .fd = taut_net_enter(ids[n], &tls[n]), .events = (short)events };
    if (events != POLLIN) tls[n] = NULL;
  }
  return n;
}
static int taut_net_arrived(taut_tls *t, taut_fd fd) {
  if (!t) return 0;
  LOCK(&t->lock);
  int arrived = taut_tls_arrived(t, fd);
  UNLOCK(&t->lock);
  return arrived;
}
static void taut_net_ready(V reading, V writing, V timeout, V *out) {
  fflush(stdout);
  int64_t until = taut_net_until(timeout);
  size_t cap = 1, n, ready = 0;
  for (V p = reading; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++cap;
  for (V p = writing; !IS_WORD(p); p = PTR(taut_ctor, p)->fields[1]) ++cap;
  struct pollfd *all = taut_system(cap * sizeof(*all));
  V *ids = taut_system(cap * sizeof(*ids));
  /* The TLS of a connection to read, or NULL. */
  taut_tls **tls = taut_system(cap * sizeof(*tls));
  uint8_t *arrived = taut_system(cap);
  n = taut_net_gather(writing, POLLOUT, all, tls, ids, taut_net_gather(reading, POLLIN, all, tls, ids, 0));
  int now = 0;
  for (size_t i = 0; i < n; i++) {
    arrived[i] = (uint8_t)taut_net_arrived(tls[i], all[i].fd);
    now |= arrived[i] || all[i].fd == INVALID_SOCKET;
  }
  while (!ready && !taut_cancelled()) {
    int64_t left = now ? 0 : until == INT64_MAX ? 100 : until - taut_ticks();
    left = left < 0 ? 0 : left < 100 ? left : 100;
    int count = 0;
#ifdef _WIN32
    /* WSAPoll does not take an empty set. */
    if (!n) Sleep((DWORD)left);
    else
#endif
    if ((count = poll(all, (unsigned)n, (int)left)) < 0) for (size_t i = 0; i < n; i++) all[i].revents = 0;
    for (size_t i = 0; i < n; i++) {
      /* Another thread can close a socket during the wait. */
      if (!count && all[i].fd != INVALID_SOCKET && !taut_net_is_open(ids[i])) all[i].revents = POLLHUP;
      /* The bytes can be a part of a record, which is of no use to the program yet. */
      else if (tls[i] && (arrived[i] || all[i].revents)) all[i].revents = taut_net_arrived(tls[i], all[i].fd) ? POLLIN : 0;
      ready += all[i].revents || all[i].fd == INVALID_SOCKET;
    }
    if (until != INT64_MAX && taut_ticks() >= until) break;
  }
  for (size_t i = n; i-- > 0;) {
    if (ready && (all[i].revents || all[i].fd == INVALID_SOCKET)) *out = taut_cons(taut_str_from_z(ids[i]), *out);
    if (all[i].fd != INVALID_SOCKET) taut_net_leave(ids[i]);
  }
  free(all);
  free(ids);
  free(tls);
  free(arrived);
}

static const char *taut_random_bytes(V count, V *out) {
  if (!IS_WORD(count) || (int64_t)count < 0 || count >> 1 > 65536) return "invalid";
  size_t n = count >> 1;
  taut_text *t = taut_text_new(n, 0);
#ifdef _WIN32
  int ok = SystemFunction036(t->bytes, (ULONG)n);
#else
  int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC), ok = fd >= 0;
  for (size_t at = 0; ok && at < n;) {
    long got = (long)read(fd, t->bytes + at, n - at);
    if (got > 0) at += (size_t)got;
    else ok = got < 0 && errno == EINTR;
  }
  if (fd >= 0) close(fd);
#endif
  if (!ok) { taut_release(t); return "failed"; }
  t->head.tag |= (uint16_t)taut_ascii(t->bytes, n);
  *out = VAL(t);
  return NULL;
}
