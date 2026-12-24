// Analogue of both 64bits/register.s and 64bits/register.asm.
// AArch64 has one GNU assembly source here, not two x86 syntax variants.
// Check the register values before allowing the success message.

        .section .rodata
        .balign 16
f_128:  .double -1.234, 2.789
a_64:   .quad 0x1234567890123456
b_32:   .word 0x12345678
c_16:   .hword 0x9012
d_8:    .byte 0x34
e_8:    .byte 0x56
.Ltext: .ascii "register.s is running ...\n"
.Ltext_end:

        .section .text
        .macro address reg, label
        adrp \reg, \label
        add \reg, \reg, :lo12:\label
        .endm

        // Compare full x-registers, including the upper bits after W writes.
        .macro check_gprs
        .irp reg, x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15
        cmp \reg, x17
        b.ne .Lfail
        .endr
        .endm

        .global _start
        .type _start, %function
_start:
        // 128-bit SIMD: the same two doubles as the x86 XMM examples.
        // No fixed 256-bit YMM analogue is assumed on the Raspberry Pi 4.
        address x16, f_128
        ldr q0, [x16]
        ldr q1, [x16]
        ldr q2, [x16]
        ldr q3, [x16]
        ldr q4, [x16]
        ldr q5, [x16]
        ldr q6, [x16]
        ldr q7, [x16]
        ldr q8, [x16]
        ldr q9, [x16]
        ldr q10, [x16]
        ldr q11, [x16]
        ldr q12, [x16]
        ldr q13, [x16]
        ldr q14, [x16]
        ldr q15, [x16]

        // Verify both raw 64-bit lanes in every loaded vector.
        ldp x17, x19, [x16]
        umov x20, v0.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v0.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v1.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v1.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v2.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v2.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v3.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v3.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v4.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v4.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v5.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v5.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v6.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v6.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v7.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v7.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v8.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v8.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v9.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v9.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v10.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v10.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v11.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v11.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v12.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v12.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v13.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v13.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v14.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v14.d[1]
        cmp x20, x19
        b.ne .Lfail
        umov x20, v15.d[0]
        cmp x20, x17
        b.ne .Lfail
        umov x20, v15.d[1]
        cmp x20, x19
        b.ne .Lfail

        // 64-bit general-purpose registers. SP is deliberately untouched.
        address x16, a_64
        ldr x0, [x16]
        ldr x1, [x16]
        ldr x2, [x16]
        ldr x3, [x16]
        ldr x4, [x16]
        ldr x5, [x16]
        ldr x6, [x16]
        ldr x7, [x16]
        ldr x8, [x16]
        ldr x9, [x16]
        ldr x10, [x16]
        ldr x11, [x16]
        ldr x12, [x16]
        ldr x13, [x16]
        ldr x14, [x16]
        ldr x15, [x16]
        movz x17, #0x3456
        movk x17, #0x9012, lsl #16
        movk x17, #0x5678, lsl #32
        movk x17, #0x1234, lsl #48
        check_gprs

        // W0 reads the low 32 bits of X0; copying into W19 clears X19 high bits.
        mov w19, w0
        movz w17, #0x3456
        movk w17, #0x9012, lsl #16
        cmp x19, x17
        b.ne .Lfail

        // Writing a W register clears the upper 32 bits of its X register.
        address x16, b_32
        ldr w0, [x16]
        ldr w1, [x16]
        ldr w2, [x16]
        ldr w3, [x16]
        ldr w4, [x16]
        ldr w5, [x16]
        ldr w6, [x16]
        ldr w7, [x16]
        ldr w8, [x16]
        ldr w9, [x16]
        ldr w10, [x16]
        ldr w11, [x16]
        ldr w12, [x16]
        ldr w13, [x16]
        ldr w14, [x16]
        ldr w15, [x16]
        movz w17, #0x5678
        movk w17, #0x1234, lsl #16
        check_gprs

        // No 16-bit GPR alias: LDRH zero-extends a halfword into W, hence X.
        address x16, c_16
        ldrh w0, [x16]
        ldrh w1, [x16]
        ldrh w2, [x16]
        ldrh w3, [x16]
        ldrh w4, [x16]
        ldrh w5, [x16]
        ldrh w6, [x16]
        ldrh w7, [x16]
        ldrh w8, [x16]
        ldrh w9, [x16]
        ldrh w10, [x16]
        ldrh w11, [x16]
        ldrh w12, [x16]
        ldrh w13, [x16]
        ldrh w14, [x16]
        ldrh w15, [x16]
        mov w17, #0x9012
        check_gprs

        // No 8-bit GPR alias: LDRB zero-extends a byte into W, hence X.
        address x16, d_8
        ldrb w0, [x16]
        ldrb w1, [x16]
        ldrb w2, [x16]
        ldrb w3, [x16]
        ldrb w4, [x16]
        ldrb w5, [x16]
        ldrb w6, [x16]
        ldrb w7, [x16]
        ldrb w8, [x16]
        ldrb w9, [x16]
        ldrb w10, [x16]
        ldrb w11, [x16]
        ldrb w12, [x16]
        ldrb w13, [x16]
        ldrb w14, [x16]
        ldrb w15, [x16]
        mov w17, #0x34
        check_gprs

        // BFI can explicitly emulate partial writes without clearing other bits.
        address x16, a_64
        ldr x0, [x16]
        address x16, c_16
        ldrh w1, [x16]
        bfi x0, x1, #0, #16
        movz x17, #0x9012
        movk x17, #0x9012, lsl #16
        movk x17, #0x5678, lsl #32
        movk x17, #0x1234, lsl #48
        cmp x0, x17
        b.ne .Lfail
        address x16, d_8
        ldrb w1, [x16]
        bfi x0, x1, #0, #8
        movk x17, #0x9034
        cmp x0, x17
        b.ne .Lfail
        address x16, e_8
        ldrb w1, [x16]
        bfi x0, x1, #8, #8       // analogous to AH, not a native high-byte GPR
        movk x17, #0x5634
        cmp x0, x17
        b.ne .Lfail

        // Linux write(1, text, length), only after all register checks pass.
        mov x0, #1
        address x1, .Ltext
        mov x2, #(.Ltext_end - .Ltext)
        mov x8, #64
        svc #0
        cmp x0, #(.Ltext_end - .Ltext)
        b.ne .Lfail
        mov x0, #0
        b .Lexit

.Lfail:
        mov x0, #1
.Lexit:
        mov x8, #93              // Linux exit(status)
        svc #0
        .size _start, . - _start

        .section .note.GNU-stack,"",@progbits
