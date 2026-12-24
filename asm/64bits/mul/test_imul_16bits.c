#include <stdint.h>
#include <stdio.h>
#include <assert.h>

extern int32_t test_imul_16bits(int16_t, int16_t, int reg);

static const char* regs[16] = {
#if defined(__aarch64__)
    "w0",  "w1",  "w2",  "w3",  "w4",  "w5",  "w6",  "w7",
    "w8",  "w9",  "w10", "w11", "w12", "w13", "w14", "w15"
#else
    "ax",   "bx",   "cx",   "dx",   "di",  "si",    "bp",   "sp",
    "r8w",  "r9w",  "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"
#endif
};


int main()
{

  int i, x, y;

  for(i = 0; i < 16; ++i) {
#if defined(__aarch64__)
    printf("checking signed 16-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'imul %s'\n", regs[i]);
#endif
    for(x = -32768; x < 32768 ; x +=53) {  // can't test everything
      for(y = -32768; y < 32768; y +=53) { // can't test everything

        int16_t x16 = x;
        int16_t y16 = y;

        int32_t z32 = test_imul_16bits(x16,y16,i);
        int32_t t32 = (i == 0) ? y16*y16 : x16*y16; /* 32 bits mul, no overflow */
        if(z32 != t32){
          printf("i = %d\n", i);
          printf("x = %d\n", x);
          printf("y = %d\n", y);
          printf("x16 = %d\n", x16);
          printf("y16 = %d\n", y16);
          printf("z32 (asm call) = %d\n", z32);
          printf("t32 (c call)   = %d\n", t32);
        }
        assert(z32 == t32);
      }
    }
  }

  const int16_t edges[] = {INT16_MIN, INT16_MIN + 1, -256, -1, 0, 1, 256, INT16_MAX};
  for(i = 0; i < 16; ++i) {
    for(x = 0; x < (int)(sizeof(edges)/sizeof(edges[0])); ++x) {
      for(y = 0; y < (int)(sizeof(edges)/sizeof(edges[0])); ++y) {
        int32_t expected = (i == 0) ? (int32_t)edges[y]*edges[y]
                                  : (int32_t)edges[x]*edges[y];
        assert(test_imul_16bits(edges[x],edges[y],i) == expected);
      }
    }
  }
  for(i = 16; i < 65536; ++i) {
    assert(test_imul_16bits(-3,INT16_MIN,i) == 0);
  }
  assert(test_imul_16bits(-3,INT16_MIN,65536) == (int32_t)INT16_MIN*INT16_MIN);
  assert(test_imul_16bits(-3,INT16_MIN,65537) == (int32_t)-3*INT16_MIN);
  assert(test_imul_16bits(-3,INT16_MIN,-65536) == (int32_t)INT16_MIN*INT16_MIN);
  assert(test_imul_16bits(-3,INT16_MIN,-1) == 0);

  return 0;
}
