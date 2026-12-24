#include <limits.h>
#include <stdint.h>
#include <stdio.h>

/* The assembly probe makes the raw register call, not a mismatched C call. */
typedef void (*Target)(void);
extern unsigned check_preserved_gprs(Target, uint64_t, uint64_t, int);
extern void abi_fixture_preserves(void);
extern void abi_fixture_clobbers(void);
extern uint16_t test_mul_8bits(uint8_t, uint8_t, int);
extern uint32_t test_mul_16bits(uint16_t, uint16_t, int);
extern uint64_t test_mul_32bits(uint32_t, uint32_t, int);
typedef struct { uint64_t low, high; } uint128_t;
extern uint128_t *test_mul_64bits(uint64_t, uint64_t, int);
extern int16_t test_imul_8bits(int8_t, int8_t, int);
extern int32_t test_imul_16bits(int16_t, int16_t, int);
extern int64_t test_imul_32bits(int32_t, int32_t, int);
extern int add_carry_8bits(uint8_t, uint8_t);
extern int sub_carry_8bits(uint8_t, uint8_t);

static const struct {
  const char *name;
  Target function;
  int selector_bits;
} targets[] = {
  {"test_mul_8bits", (Target)test_mul_8bits, 8},
  {"test_mul_16bits", (Target)test_mul_16bits, 16},
  {"test_mul_32bits", (Target)test_mul_32bits, 16},
  {"test_mul_64bits", (Target)test_mul_64bits, 16},
  {"test_imul_8bits", (Target)test_imul_8bits, 8},
  {"test_imul_16bits", (Target)test_imul_16bits, 16},
  {"test_imul_32bits", (Target)test_imul_32bits, 16},
  {"add_carry_8bits", (Target)add_carry_8bits, 0},
  {"sub_carry_8bits", (Target)sub_carry_8bits, 0}
};

#if defined(__aarch64__)
static const char *preserved[] = {
  "x19", "x20", "x21", "x22", "x23", "x24",
  "x25", "x26", "x27", "x28", "x29", "sp"
};
#else
static const char *preserved[] = {
  "rbx", "rbp", "r12", "r13", "r14", "r15", "rsp", "DF"
};
#endif

int main(void)
{
  static const uint64_t operands[][2] = {
    {3, 5}, {0, UINT64_MAX}, {UINT64_MAX, 0},
    {UINT64_C(0x8000000000000000), UINT64_MAX}
  };
  static const int extra8[] = {16, 255, 256, 257, -1, -256, INT_MIN};
  static const int extra16[] = {16, 65535, 65536, 65537, -1, -65536, INT_MIN};
  unsigned checks = 0, failures = 0;

#if defined(__aarch64__)
  const unsigned expected_clobbers = (1U << 11) - 1;
#else
  const unsigned expected_clobbers = ((1U << 6) - 1) | (1U << 7);
#endif
  if(check_preserved_gprs(abi_fixture_preserves, 0, 0, 0) != 0 ||
     check_preserved_gprs(abi_fixture_clobbers, 0, 0, 0) != expected_clobbers) {
    printf("ABI probe self-checks: FAIL\n");
    return 1;
  }
  printf("ABI probe self-checks: PASS\n");
  _Static_assert(sizeof(extra8) == sizeof(extra16), "selector counts must match");

  for(unsigned i = 0; i < sizeof(targets)/sizeof(targets[0]); ++i) {
    unsigned previous = failures;
    unsigned selectors = targets[i].selector_bits ?
        16 + sizeof(extra8)/sizeof(extra8[0]) : 1;
    for(unsigned j = 0; j < selectors; ++j) {
      int selector = (int)j;
      if(j >= 16) {
        selector = targets[i].selector_bits == 8 ? extra8[j-16] : extra16[j-16];
      }
      for(unsigned k = 0; k < sizeof(operands)/sizeof(operands[0]); ++k) {
        unsigned changed = check_preserved_gprs(targets[i].function,
            operands[k][0], operands[k][1], selector);
        ++checks;
        if(changed) {
          ++failures;
          printf("ABI failure: %s, selector %d, operand case %u\n",
              targets[i].name, selector, k);
          printf("  Changed:");
          for(unsigned bit = 0; bit < sizeof(preserved)/sizeof(preserved[0]); ++bit) {
            if(changed & (1U << bit)) printf(" %s", preserved[bit]);
          }
          printf("\n");
        }
      }
    }
    if(failures == previous) printf("ABI preservation %s: PASS\n", targets[i].name);
  }
  printf("ABI calls checked: %u; failures: %u\n", checks, failures);
  return failures ? 1 : 0;
}
