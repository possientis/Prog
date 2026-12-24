// Shared operand/result checks for and.s, or.s, and xor.s.
// The wrapper supplies apply/apply_immediate and a separate oracle selector.
// These check values, not x86 logical-instruction flag semantics.

        .equ LEFT,  0xa5a53c965aa53c96
        .equ RIGHT, 0x5aa5963ca55a963c
        .equ mask8,  0xff
        .equ mask16, 0xffff
        .equ mask32, 0xffffffff
        .equ mask64, 0xffffffffffffffff
        .equ imm8,  0x11
        .equ imm16, 0x1122
        .equ imm32, 0x11223344
        .equ imm64, 0x1122334455667788

        // Assemble expected data using expressions, not the tested instructions.
        .macro emit a, b, guard=0
        .if oracle == 0
        .quad ((\a) & (\b)) | (\guard)
        .elseif oracle == 1
        .quad ((\a) | (\b)) | (\guard)
        .else
        .quad ((\a) ^ (\b)) | (\guard)
        .endif
        .endm

        .section .rodata
        .balign 8
rr32:
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .if \dst == \src
        emit ((RIGHT+\src)&mask32), ((RIGHT+\src)&mask32)
        .else
        emit ((LEFT+\dst)&mask32), ((RIGHT+\src)&mask32)
        .endif
        .endr
        .endr
rr64:
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .if \dst == \src
        emit (RIGHT+\src), (RIGHT+\src)
        .else
        emit (LEFT+\dst), (RIGHT+\src)
        .endif
        .endr
        .endr

        .irp bits,8,16,32,64
rm\bits:
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        emit (LEFT&mask\bits), ((RIGHT+\reg)&mask\bits)
        .endr
stored\bits:
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        emit (LEFT&mask\bits), ((RIGHT+\reg)&mask\bits), (mask64^mask\bits)
        .endr
constant\bits:
        emit (LEFT&mask\bits), imm\bits
constant_stored\bits:
        emit (LEFT&mask\bits), imm\bits, (mask64^mask\bits)
        .endr
native32:
        emit (LEFT&mask32), 0xff
native64:
        emit LEFT, 0xff
edge32:
        .irp a,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        .irp b,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        emit (\a&mask32), (\b&mask32)
        .endr
        .endr
edge64:
        .irp a,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        .irp b,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        emit \a, \b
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

        .macro register_pair dst, src
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        apply w\dst, w\dst, w\src
        expect x\dst, rr32, (16*\dst+\src)
        constant x\dst, (LEFT+\dst)
        constant x\src, (RIGHT+\src)
        apply x\dst, x\dst, x\src
        expect x\dst, rr64, (16*\dst+\src)
        .endm

        // Explicit load/operate/store analogues, not ARM memory-operand opcodes.
        .macro memory_case reg, bits, view, load, store
        address x16, slot
        mov x20, #-1
        str x20, [x16]
        constant x19, (RIGHT+\reg)
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, LEFT
        narrow \reg, \bits
        apply \view\reg, \view\reg, \view\()19
        expect x\reg, rm\bits, \reg

        mov x20, #-1
        str x20, [x16]
        constant x19, LEFT
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, (RIGHT+\reg)
        narrow \reg, \bits
        apply \view\()19, \view\()19, \view\reg
        \store \view\()19, [x16]
        ldr x20, [x16]
        expect x20, stored\bits, \reg

        // Arbitrary constants are materialised before the register operation.
        constant x\reg, LEFT
        narrow \reg, \bits
        constant x19, imm\bits
        apply \view\reg, \view\reg, \view\()19
        expect x\reg, constant\bits

        mov x20, #-1
        str x20, [x16]
        constant x19, LEFT
        \store \view\()19, [x16]
        \load \view\()19, [x16]
        constant x\reg, imm\bits
        apply \view\()19, \view\()19, \view\reg
        \store \view\()19, [x16]
        ldr x20, [x16]
        expect x20, constant_stored\bits
        .endm

        .macro native_immediates reg
        constant x\reg, LEFT
        apply_immediate w\reg, w\reg
        expect x\reg, native32
        constant x\reg, LEFT
        apply_immediate x\reg, x\reg
        expect x\reg, native64
        .endm
        .macro edges a, b, index
        constant x0, \a
        constant x1, \b
        apply w0, w0, w1
        expect x0, edge32, \index
        constant x0, \a
        constant x1, \b
        apply x0, x0, x1
        expect x0, edge64, \index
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
        .set edge_index, 0
        .irp a,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        .irp b,0,0xffffffffffffffff,0xaaaaaaaaaaaaaaaa,0x5555555555555555
        edges \a, \b, edge_index
        .set edge_index, edge_index+1
        .endr
        .endr
        mov x0, #0
        b .Lexit
.Lfail:
        mov x0, #1
.Lexit:
        mov x8, #93
        svc #0
        .size _start, . - _start
        .section .note.GNU-stack,"",@progbits
