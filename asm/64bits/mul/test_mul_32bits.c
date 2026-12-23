#include <stdint.h>
#include <stdio.h>
#include <assert.h>

extern uint64_t test_mul_32bits(uint32_t, uint32_t, int reg);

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
  uint64_t x, y;

  for(i = 0; i < 16; ++i) {
#if defined(__aarch64__)
    printf("checking unsigned 32-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'mul %s'\n", regs[i]);
#endif
    for(x = 0; x < 4294967296UL ; x +=2000003) {  // can't test everything
      for(y = 0; y < 4294967296UL; y +=2000003) { // can't test everything

        // Counters cover 32-bit values, but use uint64_t so that the
        // reference multiplication keeps the full 64-bit product.
        uint64_t x32 = x;
        uint64_t y32 = y;

        uint64_t z64 = test_mul_32bits(x32,y32,i);
        uint64_t t64 = (i == 0) ? y32*y32 : x32*y32;

        assert(z64 == t64);
      }
    }
  }

  /* Explicit boundaries complement the sampled grid above. */
  const uint32_t edges[] = {
    0, 1, 65535, 65536, 0x7fffffffU, 0x80000000U, 0xfffffffeU, UINT32_MAX
  };
  for(i = 0; i < 16; ++i) {
    for(x = 0; x < sizeof(edges)/sizeof(edges[0]); ++x) {
      for(y = 0; y < sizeof(edges)/sizeof(edges[0]); ++y) {
        uint64_t expected = (i == 0) ? (uint64_t)edges[y]*edges[y]
                                   : (uint64_t)edges[x]*edges[y];
        assert(test_mul_32bits(edges[x],edges[y],i) == expected);
      }
    }
  }

  /* The x86 implementation dispatches on the low 16 bits, not all 32. */
  for(i = 16; i < 65536; ++i) {
    assert(test_mul_32bits(3,UINT32_MAX,i) == 0);
  }
  assert(test_mul_32bits(3,UINT32_MAX,65536) == (uint64_t)UINT32_MAX*UINT32_MAX);
  assert(test_mul_32bits(3,UINT32_MAX,65537) == (uint64_t)3*UINT32_MAX);
  assert(test_mul_32bits(3,UINT32_MAX,-65536) == (uint64_t)UINT32_MAX*UINT32_MAX);
  assert(test_mul_32bits(3,UINT32_MAX,-1) == 0);

  return 0;
}
