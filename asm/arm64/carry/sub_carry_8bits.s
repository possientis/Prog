// Behavioural counterpart of 64bits/carry/sub_carry_8bits.asm.
// int sub_carry_8bits(uint8_t x, uint8_t y): return byte-sub borrow, 0 or 1.

        .section .text
        .p2align 2
        .global sub_carry_8bits
        .type sub_carry_8bits, %function

sub_carry_8bits:
        uxtb w0, w0              // ignore unspecified upper argument bits
        uxtb w1, w1
        lsl w0, w0, #24          // align byte arithmetic with native flag width
        lsl w1, w1, #24
        subs w0, w0, w1          // ARM C=1 means NO borrow, opposite to x86 CF
        cset w0, cc              // return exactly 1 when borrow occurs (C=0)
        ret
        .size sub_carry_8bits, . - sub_carry_8bits

        .section .note.GNU-stack,"",@progbits
