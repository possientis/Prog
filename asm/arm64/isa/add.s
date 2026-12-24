// Analogue of 64bits/isa/add.asm, with result and NZCV checks.
        .equ oracle, 0
        .macro apply dst, left, right
        add \dst, \left, \right
        .endm
        .macro apply_flags dst, left, right
        adds \dst, \left, \right
        .endm
        .macro apply_immediate dst, left
        add \dst, \left, #0x123
        .endm
        .macro apply_shifted dst, left
        add \dst, \left, #0x123, lsl #12
        .endm
        .include "arithmetic.inc"
