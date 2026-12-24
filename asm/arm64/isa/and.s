// Analogue of 64bits/isa/and.asm; value semantics, not x86 flag emulation.
// Separate opcode and assembler-expression oracle make wrong-opcode faults visible.
        .equ oracle, 0
        .macro apply dst, left, right
        and \dst, \left, \right
        .endm
        .macro apply_immediate dst, left
        and \dst, \left, #0xff
        .endm
        .include "bitwise.inc"
