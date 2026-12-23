#include <stdint.h>
#include <stdio.h>
#include <assert.h>

extern uint32_t test_mul_16bits(uint16_t, uint16_t, int reg);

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
    printf("checking unsigned 16-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'mul %s'\n", regs[i]);
#endif
    for(x = 0; x < 65536 ; x +=53) {  // can't test everything
      for(y = 0; y < 65536; y +=53) { // can't test everything

        uint16_t x16 = x;
        uint16_t y16 = y;

        uint32_t z32 = test_mul_16bits(x16,y16,i);
        /* Widen before multiplying: uint16_t operands otherwise promote to int. */
        uint32_t t32 = (i == 0) ? (uint32_t)y16*y16 : (uint32_t)x16*y16;

        assert(z32 == t32);
      }
    }
  }

  /* Explicit boundaries complement the sampled grid above. */
  const uint16_t edges[] = {0, 1, 255, 256, 32767, 32768, 65534, 65535};
  for(i = 0; i < 16; ++i) {
    for(x = 0; x < (int)(sizeof(edges)/sizeof(edges[0])); ++x) {
      for(y = 0; y < (int)(sizeof(edges)/sizeof(edges[0])); ++y) {
        uint32_t expected = (i == 0) ? (uint32_t)edges[y]*edges[y]
                                   : (uint32_t)edges[x]*edges[y];
        assert(test_mul_16bits(edges[x],edges[y],i) == expected);
      }
    }
  }

  /* The assembly interface dispatches on the low 16 bits of reg. */
  for(i = 16; i < 65536; ++i) {
    assert(test_mul_16bits(3,65535,i) == 0);
  }
  assert(test_mul_16bits(3,65535,65536) == 65535u*65535u);
  assert(test_mul_16bits(3,65535,65537) == 3u*65535u);
  assert(test_mul_16bits(3,65535,-65536) == 65535u*65535u);
  assert(test_mul_16bits(3,65535,-1) == 0);

  return 0;
}
