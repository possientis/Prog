// Behavioural counterpart of 64bits/mul/test_mul_16bits.asm.
// uint32_t test_mul_16bits(uint16_t x, uint16_t y, int selector)
// The low selector halfword chooses w0-w15, not x86 16-bit registers.
// Case 0 squares y; cases 1-15 multiply x by y; other halfword cases return 0.

        .section .text
        .p2align 2
        .global test_mul_16bits
        .type test_mul_16bits, %function

test_mul_16bits:
        uxth w0, w0              // zero-extend each 16-bit operand
        uxth w1, w1
        uxth w2, w2              // match the x86 low-halfword selector

        cmp w2, #0
        b.eq .Lw0
        cmp w2, #1
        b.eq .Lw1
        cmp w2, #2
        b.eq .Lw2
        cmp w2, #3
        b.eq .Lw3
        cmp w2, #4
        b.eq .Lw4
        cmp w2, #5
        b.eq .Lw5
        cmp w2, #6
        b.eq .Lw6
        cmp w2, #7
        b.eq .Lw7
        cmp w2, #8
        b.eq .Lw8
        cmp w2, #9
        b.eq .Lw9
        cmp w2, #10
        b.eq .Lw10
        cmp w2, #11
        b.eq .Lw11
        cmp w2, #12
        b.eq .Lw12
        cmp w2, #13
        b.eq .Lw13
        cmp w2, #14
        b.eq .Lw14
        cmp w2, #15
        b.eq .Lw15

        mov w0, #0               // unsupported selector halfword
        ret

.Lw0:
        mov w0, w1               // implicit-accumulator case: y squared
        mul w0, w0, w0
        ret

.Lw1:
        mul w0, w0, w1
        ret

.Lw2:
        mov w2, w1
        mul w0, w0, w2
        ret

.Lw3:
        mov w3, w1
        mul w0, w0, w3
        ret

.Lw4:
        mov w4, w1
        mul w0, w0, w4
        ret

.Lw5:
        mov w5, w1
        mul w0, w0, w5
        ret

.Lw6:
        mov w6, w1
        mul w0, w0, w6
        ret

.Lw7:
        mov w7, w1
        mul w0, w0, w7
        ret

.Lw8:
        mov w8, w1
        mul w0, w0, w8
        ret

.Lw9:
        mov w9, w1
        mul w0, w0, w9
        ret

.Lw10:
        mov w10, w1
        mul w0, w0, w10
        ret

.Lw11:
        mov w11, w1
        mul w0, w0, w11
        ret

.Lw12:
        mov w12, w1
        mul w0, w0, w12
        ret

.Lw13:
        mov w13, w1
        mul w0, w0, w13
        ret

.Lw14:
        mov w14, w1
        mul w0, w0, w14
        ret

.Lw15:
        mov w15, w1
        mul w0, w0, w15
        ret
        .size test_mul_16bits, . - test_mul_16bits

        .section .note.GNU-stack,"",@progbits
