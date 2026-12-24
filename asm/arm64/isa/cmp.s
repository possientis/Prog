// Analogue of 64bits/isa/cmp.asm: flags/conditions, without a result write.
// Narrow fields use explicit preparation, not byte/halfword GPR aliases.
        .equ LEFT, 0xa5a53c965aa50002
        .equ RIGHT, 0x5aa5963ca55a963c
        .equ imm8, 0x11
        .equ imm16, 0x1122
        .equ imm32, 0x11223344
        .equ imm64, 0x1122334455667788

        .section .rodata
        .balign 8
        .include "compare_expected.inc"
        .section .data
        .balign 8
slot:   .quad 0
        .section .text
        .macro address reg, label
        adrp \reg, \label
        add \reg, \reg, :lo12:\label
        .endm
        .macro constant reg, value
        movz \reg, #((\value)&0xffff)
        movk \reg, #(((\value)>>16)&0xffff), lsl #16
        movk \reg, #(((\value)>>32)&0xffff), lsl #32
        movk \reg, #(((\value)>>48)&0xffff), lsl #48
        .endm

        // Capture NZCV and ten conditions without intervening flag updates.
        // Packed bits: NZCV[3:0], EQ NE LO HS HI LS LT GE GT LE[13:4].
        .macro capture
        mrs x21, nzcv
        lsr x21, x21, #28
        cset w22, eq
        orr x21, x21, x22, lsl #4
        cset w22, ne
        orr x21, x21, x22, lsl #5
        cset w22, lo
        orr x21, x21, x22, lsl #6
        cset w22, hs
        orr x21, x21, x22, lsl #7
        cset w22, hi
        orr x21, x21, x22, lsl #8
        cset w22, ls
        orr x21, x21, x22, lsl #9
        cset w22, lt
        orr x21, x21, x22, lsl #10
        cset w22, ge
        orr x21, x21, x22, lsl #11
        cset w22, gt
        orr x21, x21, x22, lsl #12
        cset w22, le
        orr x21, x21, x22, lsl #13
        .endm
        .macro expect label, index=0
        address x17, \label
        ldr x17, [x17, #(8*\index)]
        cmp x21, x17
        b.ne .Lfail
        .endm
        .macro compare left, right, view
        mov x23, x\left
        mov x24, x\right
        cmp \view\left, \view\right
        capture
        .endm
        .macro preserved left, right
        cmp x\left, x23
        b.ne .Lfail
        cmp x\right, x24
        b.ne .Lfail
        .endm
        .macro memory_unchanged reg
        cmp x\reg, x25             // original register before scratch preparation
        b.ne .Lfail
        ldr x27, [x16]
        cmp x27, x26               // complete slot, including mixed guard bytes
        b.ne .Lfail
        .endm
        .macro align_fields bits
        .if \bits == 8
        uxtb w19, w19
        uxtb w20, w20
        lsl w19, w19, #24
        lsl w20, w20, #24
        .elseif \bits == 16
        uxth w19, w19
        uxth w20, w20
        lsl w19, w19, #16
        lsl w20, w20, #16
        .elseif \bits == 32
        mov w19, w19
        mov w20, w20
        .endif
        .endm

        .macro register_pair dst, src
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        compare \dst, \src, w
        expect rr32, (16*\dst+\src)
        preserved \dst, \src
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        compare \dst, \src, x
        expect rr64, (16*\dst+\src)
        preserved \dst, \src
        .endm
        .macro memory_case reg, bits, view, load, store
        address x16, slot
        constant x26, 0x6969696969696969
        str x26, [x16]
        constant x19, (RIGHT+\reg)
        \store \view\()19, [x16]
        ldr x26, [x16]
        constant x\reg, (LEFT+\reg)
        mov x25, x\reg

        // Register versus memory: A compared with B.
        mov x20, x\reg
        \load \view\()19, [x16]
        align_fields \bits
        compare 20, 19, \view
        expect rm\bits, \reg
        preserved 20, 19
        memory_unchanged \reg

        // Memory versus register reverses the ordered comparison: B versus A.
        mov x20, x\reg
        \load \view\()19, [x16]
        align_fields \bits
        compare 19, 20, \view
        expect mr\bits, \reg
        preserved 19, 20
        memory_unchanged \reg

        // Arbitrary constants are materialised before register CMP.
        mov x20, x\reg
        constant x19, imm\bits
        align_fields \bits
        compare 20, 19, \view
        expect ri\bits, \reg
        preserved 20, 19
        memory_unchanged \reg

        \load \view\()20, [x16]
        constant x19, imm\bits
        align_fields \bits
        compare 20, 19, \view
        expect mi\bits, \reg
        preserved 20, 19
        memory_unchanged \reg
        .endm
        .macro native_immediates reg
        // Below/equal/above each immediate; W cases retain nonzero X high bits.
        constant x\reg, (0xa5a5000000000120+\reg)
        mov x23, x\reg
        cmp w\reg, #0x123
        capture
        expect native32, \reg
        cmp x\reg, x23
        b.ne .Lfail
        constant x\reg, (0x120+\reg)
        mov x23, x\reg
        cmp x\reg, #0x123
        capture
        expect native64, \reg
        cmp x\reg, x23
        b.ne .Lfail
        constant x\reg, (0xa5a5000000122ffd+\reg)
        mov x23, x\reg
        cmp w\reg, #0x123, lsl #12
        capture
        expect shifted32, \reg
        cmp x\reg, x23
        b.ne .Lfail
        constant x\reg, (0x122ffd+\reg)
        mov x23, x\reg
        cmp x\reg, #0x123, lsl #12
        capture
        expect shifted64, \reg
        cmp x\reg, x23
        b.ne .Lfail
        .endm
        .macro boundary bits, a, b, expected
        constant x0, \a
        constant x1, \b
        .if \bits < 32
        lsl w0, w0, #(32-\bits)
        lsl w1, w1, #(32-\bits)
        .endif
        .if \bits == 64
        compare 0, 1, x
        .else
        compare 0, 1, w
        .endif
        constant x17, \expected
        cmp x21, x17
        b.ne .Lfail
        preserved 0, 1
        .endm

        .global _start
        .type _start, %function
_start:
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        register_pair \dst, \src
        .endr
        .endr
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        memory_case \reg, 8,  w, ldrb, strb
        memory_case \reg, 16, w, ldrh, strh
        memory_case \reg, 32, w, ldr,  str
        memory_case \reg, 64, x, ldr,  str
        native_immediates \reg
        .endr
        .include "compare_boundaries.inc"
        mov x0, #0
        b .Lexit
.Lfail:
        mov x0, #1
.Lexit:
        mov x8, #93
        svc #0
        .size _start, . - _start
        .section .note.GNU-stack,"",@progbits
