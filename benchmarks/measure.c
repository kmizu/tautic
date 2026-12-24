/* Runs a program with its output sent to a file and prints the wall time in nanoseconds, the
 * processor time in microseconds and the peak memory in bytes. A small launcher is needed
 * because the peak of a child process starts at the size of the process that created it. */
#include <fcntl.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long micros(struct timeval t) { return t.tv_sec * 1000000LL + t.tv_usec; }

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  struct timespec from, to;
  clock_gettime(CLOCK_MONOTONIC, &from);
  pid_t child = fork();
  if (child < 0) return 2;
  if (!child) {
    int out = open(argv[1], O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (out < 0 || dup2(out, 1) < 0) _exit(127);
    execv(argv[2], argv + 2);
    _exit(127);
  }
  int status;
  struct rusage use;
  if (wait4(child, &status, 0, &use) != child) return 2;
  clock_gettime(CLOCK_MONOTONIC, &to);
  if (!WIFEXITED(status) || WEXITSTATUS(status)) return 1;
#ifdef __APPLE__
  long long peak = use.ru_maxrss;
#else
  long long peak = use.ru_maxrss * 1024LL;
#endif
  printf("%lld %lld %lld\n", (to.tv_sec - from.tv_sec) * 1000000000LL + to.tv_nsec - from.tv_nsec,
         micros(use.ru_utime) + micros(use.ru_stime), peak);
  return 0;
}
