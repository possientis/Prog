// Shared checks for adc.s and sbb.s: both input states, field values,
// boundary NZCV, and native two-word carry/borrow propagation.
        .if oracle == 0
        .equ LEFT, 0xa5a53c965aa5fff0
        .else
        .equ LEFT, 0xa5a53c965aa50002
        .endif
        .equ RIGHT, 0x5aa5963ca55a963c
        .equ mask8, 0xff
        .equ mask16, 0xffff
        .equ mask32, 0xffffffff
        .equ mask64, 0xffffffffffffffff
        .equ imm8, 0x11
        .equ imm16, 0x1122
        .equ imm32, 0x11223344
        .equ imm64, 0x1122334455667788
        .macro emit a, b, bits, input, guard=0
        .if oracle == 0
        .quad (((\a)+(\b)+(\input)) & mask\bits) | (\guard)
        .else
        .quad (((\a)-(\b)-(\input)) & mask\bits) | (\guard)
        .endif
        .endm

        .section .rodata
        .balign 8
        .irp input,0,1
        .irp bits,32,64
rr\input\bits:
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .if \dst == \src
        emit ((RIGHT+\src)&mask\bits), ((RIGHT+\src)&mask\bits), \bits, \input
        .else
        emit ((LEFT+\dst)&mask\bits), ((RIGHT+\src)&mask\bits), \bits, \input
        .endif
        .endr
        .endr
edge\input\bits:
        .irp a,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        .irp b,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        emit (\a&mask\bits), (\b&mask\bits), \bits, \input
        .endr
        .endr
        .endr
        .irp bits,8,16,32,64
rm\input\bits:
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        emit (LEFT&mask\bits), ((RIGHT+\reg)&mask\bits), \bits, \input
        .endr
stored\input\bits:
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        emit (LEFT&mask\bits), ((RIGHT+\reg)&mask\bits), \bits, \input, (0x6969696969696969 & (mask64^mask\bits))
        .endr
constant\input\bits:
        emit (LEFT&mask\bits), imm\bits, \bits, \input
constant_stored\input\bits:
        emit (LEFT&mask\bits), imm\bits, \bits, \input, (0x6969696969696969 & (mask64^mask\bits))
        .endr
        .endr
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
        .macro expect reg, label, index=0
        address x17, \label
        ldr x17, [x17, #(8*\index)]
        cmp \reg, x17
        b.ne .Lfail
        .endm
        .macro narrow reg, bits
        .if \bits == 8
        uxtb w\reg, w\reg
        .elseif \bits == 16
        uxth w\reg, w\reg
        .elseif \bits == 32
        mov w\reg, w\reg
        .endif
        .endm

        .macro register_pair dst, src, input
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        seed \input
        apply w\dst, w\dst, w\src
        expect x\dst, rr\input\()32, (16*\dst+\src)
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        seed \input
        apply x\dst, x\dst, x\src
        expect x\dst, rr\input\()64, (16*\dst+\src)
        .endm

        // Explicit load/operate/store analogues, not ARM memory-operand opcodes.
        .macro memory_case reg, bits, view, load, store, input
        address x16, slot
        // Mixed guards expose both zero-filled and sign-filled over-wide stores.
        constant x20, 0x6969696969696969
        str x20, [x16]
        constant x19, (RIGHT+\reg)
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, LEFT
        narrow \reg, \bits
        seed \input
        apply \view\reg, \view\reg, \view\()19
        narrow \reg, \bits
        expect x\reg, rm\input\bits, \reg

        constant x20, 0x6969696969696969
        str x20, [x16]
        constant x19, LEFT
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, (RIGHT+\reg)
        narrow \reg, \bits
        seed \input
        apply \view\()19, \view\()19, \view\reg
        \store \view\()19, [x16]
        ldr x20, [x16]
        expect x20, stored\input\bits, \reg

        // Arbitrary constants are materialised before the register operation.
        constant x\reg, LEFT
        narrow \reg, \bits
        constant x19, imm\bits
        seed \input
        apply \view\reg, \view\reg, \view\()19
        narrow \reg, \bits
        expect x\reg, constant\input\bits

        constant x20, 0x6969696969696969
        str x20, [x16]
        constant x19, LEFT
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, imm\bits
        seed \input
        apply \view\()19, \view\()19, \view\reg
        \store \view\()19, [x16]
        ldr x20, [x16]
        expect x20, constant_stored\input\bits
        .endm

        .macro edges a, b, index, input
        constant x0, \a
        constant x1, \b
        seed \input
        apply w0, w0, w1
        expect x0, edge\input\()32, \index
        constant x0, \a
        constant x1, \b
        seed \input
        apply x0, x0, x1
        expect x0, edge\input\()64, \index
        .endm

        .macro flag_case bits, a, b, input, result, flags
        constant x0, \a
        constant x1, \b
        .if \bits < 32
        lsl w0, w0, #(32-\bits)
        lsl w1, w1, #(32-\bits)
        .if oracle == 0
        // Padding turns carry-in at bit 0 into carry at the field boundary.
        orr w1, w1, #((1 << (32-\bits))-1)
        .endif
        seed \input
        apply_flags w0, w0, w1
        mrs x19, nzcv
        lsr w0, w0, #(32-\bits)
        // Padding/low-bit borrow changes native Z: derive field Z explicitly.
        bic x19, x19, #0x40000000
        cmp w0, #0
        cset w20, eq
        orr x19, x19, x20, lsl #30
        .elseif \bits == 32
        seed \input
        apply_flags w0, w0, w1
        mrs x19, nzcv
        .else
        seed \input
        apply_flags x0, x0, x1
        mrs x19, nzcv
        .endif
        constant x17, \result
        cmp x0, x17
        b.ne .Lfail
        lsr x19, x19, #28
        cmp x19, #\flags
        b.ne .Lfail
        .endm

        // Only the first limb is seeded. The second consumes the first C output.
        .macro chain_case bits, al, ah, bl, bh, input, rl, rh, flags
        constant x0, \al
        constant x1, \ah
        constant x2, \bl
        constant x3, \bh
        seed \input
        .if \bits == 32
        apply_flags w0, w0, w2
        apply_flags w1, w1, w3
        .else
        apply_flags x0, x0, x2
        apply_flags x1, x1, x3
        .endif
        mrs x19, nzcv
        constant x17, \rl
        cmp x0, x17
        b.ne .Lfail
        constant x17, \rh
        cmp x1, x17
        b.ne .Lfail
        lsr x19, x19, #28
        cmp x19, #\flags
        b.ne .Lfail
        .endm

        .global _start
        .type _start, %function
_start:
        .irp input,0,1
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        register_pair \dst, \src, \input
        .endr
        .endr
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        memory_case \reg, 8,  w, ldrb, strb, \input
        memory_case \reg, 16, w, ldrh, strh, \input
        memory_case \reg, 32, w, ldr,  str, \input
        memory_case \reg, 64, x, ldr,  str, \input
        .endr
        .set edge_index, 0
        .irp a,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        .irp b,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        edges \a, \b, edge_index, \input
        .set edge_index, edge_index+1
        .endr
        .endr
        .endr
        .include "carry_flags.inc"
        .include "carry_chains.inc"
        mov x0, #0
        b .Lexit
.Lfail:
        mov x0, #1
.Lexit:
        mov x8, #93
        svc #0
        .size _start, . - _start
        .section .note.GNU-stack,"",@progbits
