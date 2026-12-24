// Behavioural counterpart of 64bits/carry/add_carry_8bits.asm.
// int add_carry_8bits(uint8_t x, uint8_t y): return byte-add carry, 0 or 1.

        .section .text
        .p2align 2
        .global add_carry_8bits
        .type add_carry_8bits, %function

add_carry_8bits:
        uxtb w0, w0              // ignore unspecified upper argument bits
        uxtb w1, w1
        lsl w0, w0, #24          // align byte overflow with native bit 32
        lsl w1, w1, #24
        adds w0, w0, w1          // ARM C now equals the byte-add carry
        cset w0, cs              // return exactly 1 when carry is set
        ret
        .size add_carry_8bits, . - add_carry_8bits

        .section .note.GNU-stack,"",@progbits
