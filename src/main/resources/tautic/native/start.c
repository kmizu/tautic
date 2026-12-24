/* Recursion depth follows the size of the data, so run the program on a large
 * reserved stack. exit() in that thread also runs atexit with its own heap. */
typedef struct { int argc; char **argv; } taut_launch;
#ifdef _WIN32
#include <process.h>
#include <windows.h>
static unsigned __stdcall taut_start(void *p) {
  taut_launch *a=p;
  exit(taut_main(a->argc,a->argv));
}
static void taut_enter(taut_launch *a, size_t size) {
  uintptr_t h=_beginthreadex(NULL,(unsigned)size,taut_start,a,STACK_SIZE_PARAM_IS_A_RESERVATION,NULL);
  if (h) WaitForSingleObject((HANDLE)h,INFINITE);
}
#else
#include <pthread.h>
static void *taut_start(void *p) {
  taut_launch *a=p;
  exit(taut_main(a->argc,a->argv));
}
static void taut_enter(taut_launch *a, size_t size) {
  pthread_attr_t attr;
  pthread_t thread;
  if (pthread_attr_init(&attr)) return;
  if (!pthread_attr_setstacksize(&attr,size) && !pthread_create(&thread,&attr,taut_start,a))
    pthread_join(thread,NULL);
  pthread_attr_destroy(&attr);
}
#endif
int main(int argc, char** argv) {
  taut_launch a={argc,argv};
  size_t size=(size_t)(sizeof(void*)>=8 ? 1024 : 128)<<20;
  /* taut_enter returns only if the system refused this stack size. */
  for (; size>=((size_t)16<<20); size/=4) taut_enter(&a,size);
  return taut_main(argc,argv);
}
