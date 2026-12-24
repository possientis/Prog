// AAPCS64 probe: x19-x29 and SP, not SIMD state.
// unsigned check_preserved_gprs(function, x, y, selector)
        .text
        .p2align 2
        .global check_preserved_gprs
        .type check_preserved_gprs, %function
check_preserved_gprs:
        sub sp, sp, #128
        stp x19, x20, [sp, #0]
        stp x21, x22, [sp, #16]
        stp x23, x24, [sp, #32]
        stp x25, x26, [sp, #48]
        stp x27, x28, [sp, #64]
        stp x29, x30, [sp, #80]
        add x29, sp, #80
        mov x9, sp
        str x9, [sp, #96]
        mov x16, x0
        mov x0, x1
        mov x1, x2
        mov w2, w3
        movz x19, #0x1100
        movk x19, #0x5a00, lsl #16
        movk x19, #0xa500, lsl #32
        movk x19, #0x1234, lsl #48
        movz x20, #0x1101
        movk x20, #0x5a01, lsl #16
        movk x20, #0xa501, lsl #32
        movk x20, #0x1235, lsl #48
        movz x21, #0x1102
        movk x21, #0x5a02, lsl #16
        movk x21, #0xa502, lsl #32
        movk x21, #0x1236, lsl #48
        movz x22, #0x1103
        movk x22, #0x5a03, lsl #16
        movk x22, #0xa503, lsl #32
        movk x22, #0x1237, lsl #48
        movz x23, #0x1104
        movk x23, #0x5a04, lsl #16
        movk x23, #0xa504, lsl #32
        movk x23, #0x1238, lsl #48
        movz x24, #0x1105
        movk x24, #0x5a05, lsl #16
        movk x24, #0xa505, lsl #32
        movk x24, #0x1239, lsl #48
        movz x25, #0x1106
        movk x25, #0x5a06, lsl #16
        movk x25, #0xa506, lsl #32
        movk x25, #0x123a, lsl #48
        movz x26, #0x1107
        movk x26, #0x5a07, lsl #16
        movk x26, #0xa507, lsl #32
        movk x26, #0x123b, lsl #48
        movz x27, #0x1108
        movk x27, #0x5a08, lsl #16
        movk x27, #0xa508, lsl #32
        movk x27, #0x123c, lsl #48
        movz x28, #0x1109
        movk x28, #0x5a09, lsl #16
        movk x28, #0xa509, lsl #32
        movk x28, #0x123d, lsl #48
        blr x16
        mov w0, #0
        movz x9, #0x1100
        movk x9, #0x5a00, lsl #16
        movk x9, #0xa500, lsl #32
        movk x9, #0x1234, lsl #48
        cmp x19, x9
        b.eq .Lsaved0
        orr w0, w0, #1
.Lsaved0:
        movz x9, #0x1101
        movk x9, #0x5a01, lsl #16
        movk x9, #0xa501, lsl #32
        movk x9, #0x1235, lsl #48
        cmp x20, x9
        b.eq .Lsaved1
        orr w0, w0, #2
.Lsaved1:
        movz x9, #0x1102
        movk x9, #0x5a02, lsl #16
        movk x9, #0xa502, lsl #32
        movk x9, #0x1236, lsl #48
        cmp x21, x9
        b.eq .Lsaved2
        orr w0, w0, #4
.Lsaved2:
        movz x9, #0x1103
        movk x9, #0x5a03, lsl #16
        movk x9, #0xa503, lsl #32
        movk x9, #0x1237, lsl #48
        cmp x22, x9
        b.eq .Lsaved3
        orr w0, w0, #8
.Lsaved3:
        movz x9, #0x1104
        movk x9, #0x5a04, lsl #16
        movk x9, #0xa504, lsl #32
        movk x9, #0x1238, lsl #48
        cmp x23, x9
        b.eq .Lsaved4
        orr w0, w0, #16
.Lsaved4:
        movz x9, #0x1105
        movk x9, #0x5a05, lsl #16
        movk x9, #0xa505, lsl #32
        movk x9, #0x1239, lsl #48
        cmp x24, x9
        b.eq .Lsaved5
        orr w0, w0, #32
.Lsaved5:
        movz x9, #0x1106
        movk x9, #0x5a06, lsl #16
        movk x9, #0xa506, lsl #32
        movk x9, #0x123a, lsl #48
        cmp x25, x9
        b.eq .Lsaved6
        orr w0, w0, #64
.Lsaved6:
        movz x9, #0x1107
        movk x9, #0x5a07, lsl #16
        movk x9, #0xa507, lsl #32
        movk x9, #0x123b, lsl #48
        cmp x26, x9
        b.eq .Lsaved7
        orr w0, w0, #128
.Lsaved7:
        movz x9, #0x1108
        movk x9, #0x5a08, lsl #16
        movk x9, #0xa508, lsl #32
        movk x9, #0x123c, lsl #48
        cmp x27, x9
        b.eq .Lsaved8
        orr w0, w0, #256
.Lsaved8:
        movz x9, #0x1109
        movk x9, #0x5a09, lsl #16
        movk x9, #0xa509, lsl #32
        movk x9, #0x123d, lsl #48
        cmp x28, x9
        b.eq .Lsaved9
        orr w0, w0, #512
.Lsaved9:
        add x9, sp, #80
        cmp x29, x9
        b.eq .Lframe_saved
        orr w0, w0, #1024
.Lframe_saved:
        mov x9, sp
        ldr x10, [sp, #96]
        cmp x9, x10
        b.eq .Lstack_saved
        orr w0, w0, #2048
.Lstack_saved:
        ldp x19, x20, [sp, #0]
        ldp x21, x22, [sp, #16]
        ldp x23, x24, [sp, #32]
        ldp x25, x26, [sp, #48]
        ldp x27, x28, [sp, #64]
        ldp x29, x30, [sp, #80]
        add sp, sp, #128
        ret
        .size check_preserved_gprs, . - check_preserved_gprs
        // Fixtures are called only through the restoring probe above.
        .global abi_fixture_preserves
        .type abi_fixture_preserves, %function
abi_fixture_preserves:
        ret
        .size abi_fixture_preserves, . - abi_fixture_preserves
        .global abi_fixture_clobbers
        .type abi_fixture_clobbers, %function
abi_fixture_clobbers:
        mov x19, #0
        mov x20, #0
        mov x21, #0
        mov x22, #0
        mov x23, #0
        mov x24, #0
        mov x25, #0
        mov x26, #0
        mov x27, #0
        mov x28, #0
        mov x29, #0
        ret
        .size abi_fixture_clobbers, . - abi_fixture_clobbers
        .section .note.GNU-stack,"",@progbits
