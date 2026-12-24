#include <stdio.h>
#include <dlfcn.h>

int main()
{
  void *handle;
  void (*foo)(void);

  handle = dlopen("./libfoo.so", RTLD_NOW | RTLD_LOCAL);

  if(handle == NULL){
    fprintf(stderr, "dlopen failed: %s\n", dlerror());
    return 1;
  }

  dlerror();
  foo = (void (*)(void)) dlsym(handle, "foo");
  const char *error = dlerror();
  if(error != NULL){
    fprintf(stderr, "dlsym failed: %s\n", error);
    dlclose(handle);
    return 1;
  }

  foo();

  if(dlclose(handle) != 0){
    fprintf(stderr, "dlclose failed: %s\n", dlerror());
    return 1;
  }
  return 0;
}


