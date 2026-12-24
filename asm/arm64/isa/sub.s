// Analogue of 64bits/isa/sub.asm, with result and NZCV checks.
        .equ oracle, 1
        .macro apply dst, left, right
        sub \dst, \left, \right
        .endm
        .macro apply_flags dst, left, right
        subs \dst, \left, \right
        .endm
        .macro apply_immediate dst, left
        sub \dst, \left, #0x123
        .endm
        .macro apply_shifted dst, left
        sub \dst, \left, #0x123, lsl #12
        .endm
        .include "arithmetic.inc"
