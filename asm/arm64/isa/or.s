// Analogue of 64bits/isa/or.asm; value semantics, not x86 flag emulation.
// Separate opcode and assembler-expression oracle make wrong-opcode faults visible.
        .equ oracle, 1
        .macro apply dst, left, right
        orr \dst, \left, \right
        .endm
        .macro apply_immediate dst, left
        orr \dst, \left, #0xff
        .endm
        .include "bitwise.inc"
