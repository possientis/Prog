// Analogue of 64bits/isa/sbb.asm; incoming bit is carry/borrow, 0 or 1.
// SBC consumes ARM C=1-borrow; ADC consumes ARM C=carry.
        .equ oracle, 1
        .macro seed input
        .if \input == 0
        subs wzr, wzr, wzr
        .else
        adds wzr, wzr, wzr
        .endif
        .endm
        .macro apply dst, left, right
        sbc \dst, \left, \right
        .endm
        .macro apply_flags dst, left, right
        sbcs \dst, \left, \right
        .endm
        .include "carry.inc"
