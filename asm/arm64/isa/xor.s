// Analogue of 64bits/isa/xor.asm; value semantics, not x86 flag emulation.
// Separate opcode and assembler-expression oracle make wrong-opcode faults visible.
        .equ oracle, 2
        .macro apply dst, left, right
        eor \dst, \left, \right
        .endm
        .macro apply_immediate dst, left
        eor \dst, \left, #0xff
        .endm
        .include "bitwise.inc"
