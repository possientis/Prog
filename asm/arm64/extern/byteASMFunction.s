// Behavioural counterpart of 64bits/extern/byteASMFunction.asm:
// forward (index, x1, ..., x8) to the shared C/C++ byteFunction.
// The index is in w0; the first seven values occupy the low 8 bits of
// x1-x7. The value named x8 is on the stack, not in register x8.

        .section .text
        .p2align 2
        .global byteASMFunction
        .type byteASMFunction, %function
        .extern byteFunction

byteASMFunction:
        // Keep an outgoing 8-byte argument slot separate from saved registers.
        sub sp, sp, #32
        stp x29, x30, [sp, #16]
        add x29, sp, #16

        // Copy only the defined bytes of the incoming unsigned char value.
        // The rest of its stack slot is unspecified padding.
        ldrb w9, [sp, #32]
        strb w9, [sp]
        bl byteFunction          // result in the low 8 bits of x0

        ldp x29, x30, [sp, #16]
        add sp, sp, #32
        ret
        .size byteASMFunction, . - byteASMFunction

        .section .note.GNU-stack,"",@progbits
