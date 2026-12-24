// Analogue of 64bits/isa/adc.asm; incoming bit is carry/borrow, 0 or 1.
// SBC consumes ARM C=1-borrow; ADC consumes ARM C=carry.
        .equ oracle, 0
        .macro seed input
        .if \input == 0
        adds wzr, wzr, wzr
        .else
        subs wzr, wzr, wzr
        .endif
        .endm
        .macro apply dst, left, right
        adc \dst, \left, \right
        .endm
        .macro apply_flags dst, left, right
        adcs \dst, \left, \right
        .endm
        .include "carry.inc"
