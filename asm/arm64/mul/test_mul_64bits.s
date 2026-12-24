// Behavioural counterpart of 64bits/mul/test_mul_64bits.asm.
// Returns a pointer to a static { uint64_t low, high; } product.
// The low selector halfword chooses x0-x15; case 0 squares y.
// Unsupported selector halfwords return NULL without changing output.

        .section .bss
        .balign 16
        .type .Loutput, %object
.Loutput:
        .zero 16
        .size .Loutput, . - .Loutput

        .section .text
        .p2align 2
        .global test_mul_64bits
        .type test_mul_64bits, %function

test_mul_64bits:
        uxth w2, w2              // match the x86 low-halfword selector

        cmp w2, #0
        b.eq .Lx0
        cmp w2, #1
        b.eq .Lx1
        cmp w2, #2
        b.eq .Lx2
        cmp w2, #3
        b.eq .Lx3
        cmp w2, #4
        b.eq .Lx4
        cmp w2, #5
        b.eq .Lx5
        cmp w2, #6
        b.eq .Lx6
        cmp w2, #7
        b.eq .Lx7
        cmp w2, #8
        b.eq .Lx8
        cmp w2, #9
        b.eq .Lx9
        cmp w2, #10
        b.eq .Lx10
        cmp w2, #11
        b.eq .Lx11
        cmp w2, #12
        b.eq .Lx12
        cmp w2, #13
        b.eq .Lx13
        cmp w2, #14
        b.eq .Lx14
        cmp w2, #15
        b.eq .Lx15

        mov x0, #0               // NULL; leave the static buffer alone
        ret

.Lx0:
        mov x0, x1               // implicit-accumulator case: y squared
        umulh x16, x0, x0 // high half, before changing either input
        mul x17, x0, x0   // low half
        b .Lstore

.Lx1:
        umulh x16, x0, x1 // high half, before changing either input
        mul x17, x0, x1   // low half
        b .Lstore

.Lx2:
        mov x2, x1
        umulh x16, x0, x2 // high half, before changing either input
        mul x17, x0, x2   // low half
        b .Lstore

.Lx3:
        mov x3, x1
        umulh x16, x0, x3 // high half, before changing either input
        mul x17, x0, x3   // low half
        b .Lstore

.Lx4:
        mov x4, x1
        umulh x16, x0, x4 // high half, before changing either input
        mul x17, x0, x4   // low half
        b .Lstore

.Lx5:
        mov x5, x1
        umulh x16, x0, x5 // high half, before changing either input
        mul x17, x0, x5   // low half
        b .Lstore

.Lx6:
        mov x6, x1
        umulh x16, x0, x6 // high half, before changing either input
        mul x17, x0, x6   // low half
        b .Lstore

.Lx7:
        mov x7, x1
        umulh x16, x0, x7 // high half, before changing either input
        mul x17, x0, x7   // low half
        b .Lstore

.Lx8:
        mov x8, x1
        umulh x16, x0, x8 // high half, before changing either input
        mul x17, x0, x8   // low half
        b .Lstore

.Lx9:
        mov x9, x1
        umulh x16, x0, x9 // high half, before changing either input
        mul x17, x0, x9   // low half
        b .Lstore

.Lx10:
        mov x10, x1
        umulh x16, x0, x10 // high half, before changing either input
        mul x17, x0, x10   // low half
        b .Lstore

.Lx11:
        mov x11, x1
        umulh x16, x0, x11 // high half, before changing either input
        mul x17, x0, x11   // low half
        b .Lstore

.Lx12:
        mov x12, x1
        umulh x16, x0, x12 // high half, before changing either input
        mul x17, x0, x12   // low half
        b .Lstore

.Lx13:
        mov x13, x1
        umulh x16, x0, x13 // high half, before changing either input
        mul x17, x0, x13   // low half
        b .Lstore

.Lx14:
        mov x14, x1
        umulh x16, x0, x14 // high half, before changing either input
        mul x17, x0, x14   // low half
        b .Lstore

.Lx15:
        mov x15, x1
        umulh x16, x0, x15 // high half, before changing either input
        mul x17, x0, x15   // low half
        b .Lstore

.Lstore:
        adrp x0, .Loutput
        add x0, x0, :lo12:.Loutput
        stp x17, x16, [x0]       // low word first, high word second
        ret
        .size test_mul_64bits, . - test_mul_64bits

        .section .note.GNU-stack,"",@progbits
