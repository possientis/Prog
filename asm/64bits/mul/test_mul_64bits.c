#include <stdint.h>
#include <stdio.h>
#include <assert.h>

typedef struct { uint64_t low, high; } uint128_t;

extern uint128_t *test_mul_64bits(uint64_t, uint64_t, int reg);

static uint128_t check_product(uint64_t x, uint64_t y, int reg)
{
  static uint128_t *output;
  uint128_t *result = test_mul_64bits(x,y,reg);
  assert(result != NULL);
  if(output == NULL) output = result;
  assert(result == output); /* The assembly interface returns a static buffer. */

  __uint128_t expected = ((uint16_t)reg == 0) ? (__uint128_t)y*y
                                           : (__uint128_t)x*y;
  assert(result->low == (uint64_t)expected);
  assert(result->high == (uint64_t)(expected >> 64));
  return *result;
}

int main()
{

  const char* regs[16] = {
#if defined(__aarch64__)
    "x0",  "x1",  "x2",  "x3",  "x4",  "x5",  "x6",  "x7",
    "x8",  "x9",  "x10", "x11", "x12", "x13", "x14", "x15"
#else
    "rax",  "rbx",  "rcx",  "rdx",  "rdi",  "rsi",  "rbp",  "rsp",
    "r8",   "r9",   "r10",  "r11",  "r12",  "r13",  "r14",  "r15"
#endif
  };

  // GCC on both supported targets provides __uint128_t. check_product
  // compares the complete product exactly; the original modular check
  // below is retained as an additional check of the sampled operands.
  
  // While we shall be handling many 32 bits quantities, their types are
  // declared as 'uint64_t' rather than 'uint32_t' so the compiler 
  // correclty performs 64 bits multiplication thereby avoiding overflow. 
  
  uint64_t p32 = 4000000063UL;     // prime which fits in 32 bits

  // all quantities 'modulo p32' fit in 32 bits and multiplication 
  // can therefore safely occur without overflow.

  // computing 2^64 mod p32. Note that we cannot use '(1UL << 64)'.
  uint64_t _2_64_mod_p32 = ((1UL << 32) % p32)     // 32 bits
                          * ((1UL << 32) % p32)     // no overflow
                          % p32;                    // 32 bits

  unsigned long count = 0;
  uint64_t x1, x0, y1, y0;
  int i;

  // looping through 64 bits unsigned values with 64 bits unsigned count
  // variable will lead to an infinite loop. Hence we are using two 64 ]
  // bits counters to generate a single 64 bits unsigned value.

  for(i = 0; i < 16; ++i) {
#if defined(__aarch64__)
    printf("checking unsigned 64-bit multiplication using %s\n", regs[i]);
#else
    printf("checking assembly instruction 'mul %s'\n", regs[i]);
#endif
    for(x1 = 0; x1 < 4294967296UL; x1 += 200000033) {
      for(x0 = 0; x0 < 4294967296UL; x0 += 200000033) {
        for(y1 = 0; y1 < 4294967296UL; y1 += 200000033) {
          for(y0 = 0; y0 < 4294967296UL; y0 += 200000033) {

            uint64_t x64 = x1*4294967296UL + x0;// 64 bits 'rax' operand 
            uint64_t y64 = y1*4294967296UL + y0;// 64 bits 'reg' operand 
         

            // x86 register mapping; ARM cases use x0-x15 respectively.
            // obtaining result from assembly instruction 'mul <reg>'
            // i = 0  -> <reg> = rax (in which case x64 is ignored)
            // i = 1  -> <reg> = rbx
            // i = 2  -> <reg> = rcx
            // i = 3  -> <reg> = rdx
            // i = 4  -> <reg> = rdi
            // i = 5  -> <reg> = rsi
            // i = 6  -> <reg> = rbp
            // i = 7  -> <reg> = rsp
            // i = 8  -> <reg> = r8
            // i = 9  -> <reg> = r9
            // i = 10 -> <reg> = r10
            // i = 11 -> <reg> = r11
            // i = 12 -> <reg> = r12
            // i = 13 -> <reg> = r13
            // i = 14 -> <reg> = r14
            // i = 15 -> <reg> = r15

            uint128_t x128 = check_product(x64, y64, i);
         

            uint64_t x32  = x64 % p32;        // 32 bits 'projection'
            uint64_t y32  = y64 % p32;        // 32 bits 'projection'

            uint64_t h32  = x128.high % p32;  // proj of high order quad
            uint64_t l32  = x128.low  % p32;  // proj of low order quad

            // Denoting h64 = x128.high and l64 = x128.low, h64 and l64 
            // are respectively the high and low order quad words of the 
            // 128 bits quantity returned by the assembly function which 
            // is meant to compute the product of x64 and y64. Hence the 
            // equality:
            //
            //   (*) x64 * y64 = h64 * 2^64 + l64
            //
            // check_product directly validates this equality using GCC's
            // unsigned 128-bit type. If this equality is true, the equality
            // obtained by taking both sides modulo p32 should also be 
            // true. Hence we expect:
            //
            //  (**) x32 * y32 [p32] = h32 * _2_64_mod_p32 + l32 [p32]
            //
            //  (Note that if i = 0, then the assembly function carries 
            //  out a 'mul rax' instruction and returns the y64 * y64).
            //
            //  This motivates the computation of the following quanti-
            //  ties, each corresponding to one side of equality (**)

            uint64_t prod1 = (((h32 * _2_64_mod_p32)%p32) + l32)%p32;

            uint64_t prod2 = (i == 0) ? (y32*y32)%p32 : (x32*y32)%p32;

            // This modular assertion alone would not establish (*).
            // check_product also checks both halves exactly, but the
            // sampled operand space is still not exhaustive.

            assert(prod1 == prod2);
            count++;

          } // y0
        } // y1
      } // x0
    } // x1
  } // i


  const uint64_t edges[] = {
    0, 1, UINT32_MAX, UINT64_C(1) << 32,
    (UINT64_C(1) << 63) - 1, UINT64_C(1) << 63, UINT64_MAX - 1, UINT64_MAX
  };
  for(i = 0; i < 16; ++i) {
    for(x0 = 0; x0 < sizeof(edges)/sizeof(edges[0]); ++x0) {
      for(y0 = 0; y0 < sizeof(edges)/sizeof(edges[0]); ++y0) {
        check_product(edges[x0],edges[y0],i);
      }
    }
  }

  uint128_t *output = test_mul_64bits(3,UINT64_MAX,1);
  assert(output != NULL);
  uint128_t saved = *output;
  for(i = 16; i < 65536; ++i) {
    assert(test_mul_64bits(3,UINT64_MAX,i) == NULL);
  }
  assert(test_mul_64bits(3,UINT64_MAX,-1) == NULL);
  assert(output->low == saved.low);
  assert(output->high == saved.high);
  check_product(3,UINT64_MAX,65536);
  check_product(3,UINT64_MAX,65537);
  check_product(3,UINT64_MAX,-65536);

  printf("\nA total number of %lu sampled operand cases were checked\n"
         "  plus boundary and selector cases\n", count);

  return 0;
}
