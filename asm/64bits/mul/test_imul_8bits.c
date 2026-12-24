#include <stdint.h>
#include <stdio.h>
#include <assert.h>


extern int16_t test_imul_8bits(int8_t, int8_t, int reg);

static const char* regs[16] = {
#if defined(__aarch64__)
    "w0",  "w1",  "w2",  "w3",  "w4",  "w5",  "w6",  "w7",
    "w8",  "w9",  "w10", "w11", "w12", "w13", "w14", "w15"
#else
    "al",   "bl",   "cl",   "dl",   "dil",  "sil",  "bpl",  "spl",
    "r8b",  "r9b",  "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"
#endif
};

int main()
{

  int i, x, y;

  for(i = 0; i < 16; ++i) {
#if defined(__aarch64__)
    printf("checking signed 8-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'imul %s'\n", regs[i]);
#endif
    for(x = -128; x < 128; ++x) {
      for(y = -128; y < 128; ++y) {

        int8_t x8 = x;
        int8_t y8 = y;
        
        int16_t z16 = test_imul_8bits(x8,y8,i);
        int16_t t16 = (i == 0) ? y8*y8 : x8*y8;  /* 32 bits mul, no overflow */

        assert(z16 == t16);
      }
    }
  }

  const int8_t edges[] = {INT8_MIN, INT8_MIN + 1, -2, -1, 0, 1, INT8_MAX - 1, INT8_MAX};
  for(i = 0; i < 16; ++i) {
    for(x = 0; x < (int)(sizeof(edges)/sizeof(edges[0])); ++x) {
      for(y = 0; y < (int)(sizeof(edges)/sizeof(edges[0])); ++y) {
        int16_t expected = (i == 0) ? (int16_t)edges[y]*edges[y]
                                  : (int16_t)edges[x]*edges[y];
        assert(test_imul_8bits(edges[x],edges[y],i) == expected);
      }
    }
  }
  for(i = 16; i < 256; ++i) {
    assert(test_imul_8bits(-3,INT8_MIN,i) == 0);
  }
  assert(test_imul_8bits(-3,INT8_MIN,256) == (int16_t)INT8_MIN*INT8_MIN);
  assert(test_imul_8bits(-3,INT8_MIN,257) == (int16_t)-3*INT8_MIN);
  assert(test_imul_8bits(-3,INT8_MIN,-256) == (int16_t)INT8_MIN*INT8_MIN);
  assert(test_imul_8bits(-3,INT8_MIN,-1) == 0);

  return 0;
}
