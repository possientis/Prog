// Analogue of 64bits/isa/mov.asm (generated there by source.sh mov).
// Exercise native ARM register copies, explicit loads/stores, and constants.
// There are no byte/halfword GPR aliases or immediate-to-memory MOV forms.

        .section .rodata
        .balign 8
values8:  .quad 0x11
values16: .quad 0x1122
values32: .quad 0x11223344
values64: .quad 0x1122334455667788

        // Expected complete memory slots after stores into an all-ones guard.
stored8:  .quad 0xffffffffffffff11
stored16: .quad 0xffffffffffff1122
stored32: .quad 0xffffffff11223344
stored64: .quad 0x1122334455667788

        // Distinct source values make selecting the wrong register observable.
rr32:
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .quad 0x1100 + \src
        .endr
rr64:
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .quad 0xa5a5000000001100 + \src
        .endr

        .section .data
        .balign 8
mem8:   .quad 0
mem16:  .quad 0
mem32:  .quad 0
mem64:  .quad 0

        .section .text
        .macro address reg, label
        adrp \reg, \label
        add \reg, \reg, :lo12:\label
        .endm

        // Oracle values come from data, separately from MOV instruction encoding.
        .macro expect reg, label
        address x17, \label
        ldr x17, [x17]
        cmp \reg, x17
        b.ne .Lfail
        .endm

        .macro register_pair dst, src
        // Seed a nonzero upper half even for the W-copy exercise.
        mov x\dst, #-1
        movz x\src, #(0x1100 + \src)
        movk x\src, #0xa5a5, lsl #48
        mov w\dst, w\src
        address x17, rr32
        ldr x17, [x17, #(8 * \src)]
        cmp x\dst, x17            // verifies W-write zero extension as well
        b.ne .Lfail

        mov x\dst, #-1
        movz x\src, #(0x1100 + \src)
        movk x\src, #0xa5a5, lsl #48
        mov x\dst, x\src
        address x17, rr64
        ldr x17, [x17, #(8 * \src)]
        cmp x\dst, x17
        b.ne .Lfail
        .endm

        .macro memory_case reg, bits, view, store, load
        address x16, mem\bits
        mov x20, #-1
        str x20, [x16]             // guard bytes must survive a narrow store
        address x17, values\bits
        ldr x\reg, [x17]
        .if \bits < 64
        movk x\reg, #0xa5a5, lsl #48
        .endif
        \store \view\reg, [x16]
        ldr x19, [x16]
        expect x19, stored\bits   // checks both stored value and adjacent bytes

        mov x\reg, #-1
        \load \view\reg, [x16]
        expect x\reg, values\bits // checks zero extension for narrow loads
        .endm

        // Unlike x86 immediate-to-memory MOV, materialise then store explicitly.
        .macro immediate_case reg, bits, view, store
        mov x\reg, #-1
        .if \bits == 8
        mov w\reg, #0x11
        .elseif \bits == 16
        mov w\reg, #0x1122
        .elseif \bits == 32
        movz w\reg, #0x3344
        movk w\reg, #0x1122, lsl #16
        .else
        movz x\reg, #0x7788
        movk x\reg, #0x5566, lsl #16
        movk x\reg, #0x3344, lsl #32
        movk x\reg, #0x1122, lsl #48
        .endif
        expect x\reg, values\bits

        address x16, mem\bits
        mov x20, #-1
        str x20, [x16]
        \store \view\reg, [x16]
        ldr x19, [x16]
        expect x19, stored\bits
        .endm

        .global _start
        .type _start, %function
_start:
        // Native register-to-register MOV exists in W and X widths only.
        .irp dst,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp src,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        register_pair \dst, \src
        .endr
        .endr

        // Exercise each register with every original memory/constant width.
        .irp reg,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        memory_case \reg, 8,  w, strb, ldrb
        memory_case \reg, 16, w, strh, ldrh
        memory_case \reg, 32, w, str,  ldr
        memory_case \reg, 64, x, str,  ldr
        immediate_case \reg, 8,  w, strb
        immediate_case \reg, 16, w, strh
        immediate_case \reg, 32, w, str
        immediate_case \reg, 64, x, str
        .endr

        mov x0, #0
        b .Lexit
.Lfail:
        mov x0, #1
.Lexit:
        mov x8, #93               // Linux exit(status), with no stdout
        svc #0
        .size _start, . - _start

        .section .note.GNU-stack,"",@progbits
