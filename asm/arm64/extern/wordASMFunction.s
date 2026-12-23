// Behavioural counterpart of 64bits/extern/wordASMFunction.asm:
// forward (index, x1, ..., x8) to the shared C/C++ wordFunction.
// The index is in w0; the first seven values occupy the low 16 bits of
// x1-x7. The value named x8 is on the stack, not in register x8.

        .section .text
        .p2align 2
        .global wordASMFunction
        .type wordASMFunction, %function
        .extern wordFunction

wordASMFunction:
        // Keep an outgoing 8-byte argument slot separate from saved registers.
        sub sp, sp, #32
        stp x29, x30, [sp, #16]
        add x29, sp, #16

        // Copy only the defined bytes of the incoming unsigned short value.
        // The rest of its stack slot is unspecified padding.
        ldrh w9, [sp, #32]
        strh w9, [sp]
        bl wordFunction          // result in the low 16 bits of x0

        ldp x29, x30, [sp, #16]
        add sp, sp, #32
        ret
        .size wordASMFunction, . - wordASMFunction

        .section .note.GNU-stack,"",@progbits
