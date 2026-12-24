#include <stdint.h>
#include <stdio.h>
#include <assert.h>

extern int64_t test_imul_32bits(int32_t, int32_t, int reg);

static const char* regs[16] = {
#if defined(__aarch64__)
    "w0",  "w1",  "w2",  "w3",  "w4",  "w5",  "w6",  "w7",
    "w8",  "w9",  "w10", "w11", "w12", "w13", "w14", "w15"
#else
    "eax",   "ebx",   "ecx",   "edx",   "edi",  "esi",    "ebp",   "esp",
    "r8d",  "r9d",  "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"
#endif
};

 
int main()
{

  int i;
  long x, y;

  for(i = 0; i < 16; ++i) {
#if defined(__aarch64__)
    printf("checking signed 32-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'imul %s'\n", regs[i]);
#endif
    for(x = -2147483648L; x < 2147483648L; x +=2000003) {    // partial test
      for(y = -2147483648L; y < 2147483648L; y +=2000003) {  // partial test

        // x and y are long which are signed 64 bits integer (on this 
        // platform). However, x and y range from -2^31 to 2^31 - 1 so can
        // fit in 32 bits as signed integers. Hence we can cast x and y
        // to int32_t without loss. However, casting x and y to int32_t
        // means the compiler will use 32 bits multiplication when 
        // computing x * y which will overflow. Hence we are casting
        // x and y to 64 bits (signed) integers to force the compiler
        // to carry out 64 bits multiplication, which will not overflow
        // since x and y are 32 bits (signed) integers.
        int64_t x32 = x;
        int64_t y32 = y;

        int64_t z64 = test_imul_32bits(x32,y32,i);
        int64_t t64 = (i == 0) ? y32*y32 : x32*y32;

        assert(z64 == t64);
      }
    }
  }

  const int32_t edges[] = {INT32_MIN, INT32_MIN + 1, -65536, -1, 0, 1, 65536, INT32_MAX};
  for(i = 0; i < 16; ++i) {
    for(x = 0; x < (int)(sizeof(edges)/sizeof(edges[0])); ++x) {
      for(y = 0; y < (int)(sizeof(edges)/sizeof(edges[0])); ++y) {
        int64_t expected = (i == 0) ? (int64_t)edges[y]*edges[y]
                                  : (int64_t)edges[x]*edges[y];
        assert(test_imul_32bits(edges[x],edges[y],i) == expected);
      }
    }
  }
  for(i = 16; i < 65536; ++i) {
    assert(test_imul_32bits(-3,INT32_MIN,i) == 0);
  }
  assert(test_imul_32bits(-3,INT32_MIN,65536) == (int64_t)INT32_MIN*INT32_MIN);
  assert(test_imul_32bits(-3,INT32_MIN,65537) == (int64_t)-3*INT32_MIN);
  assert(test_imul_32bits(-3,INT32_MIN,-65536) == (int64_t)INT32_MIN*INT32_MIN);
  assert(test_imul_32bits(-3,INT32_MIN,-1) == 0);

  return 0;
}
