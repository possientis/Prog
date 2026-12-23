#include <stdint.h>
#include <stdio.h>
#include <assert.h>


extern uint16_t test_mul_8bits(uint8_t, uint8_t, int reg);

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
    printf("checking unsigned 8-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'mul %s'\n", regs[i]);
#endif
    for(x = 0; x < 256; ++x) {
      for(y = 0; y < 256; ++y) {

        uint8_t x8 = x;
        uint8_t y8 = y;
        
        uint16_t z16 = test_mul_8bits(x8,y8,i);
        uint16_t t16 = (i == 0) ? y8*y8 : x8*y8;  /* 32 bits mul, no overflow */

        assert(z16 == t16);
      }
    }
  }

  /* The assembly interface dispatches on the low byte of reg. */
  for(i = 16; i < 256; ++i) {
    assert(test_mul_8bits(3,255,i) == 0);
  }
  assert(test_mul_8bits(3,255,256) == 255u*255u);
  assert(test_mul_8bits(3,255,257) == 3u*255u);
  assert(test_mul_8bits(3,255,-256) == 255u*255u);
  assert(test_mul_8bits(3,255,-1) == 0);

  return 0;
}
