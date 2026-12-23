// Behavioural counterpart of 64bits/extern/quadASMFunction.asm:
// forward (index, x1, ..., x8) to the shared C/C++ quadFunction.
// index arrives in w0, x1-x7 in registers x1-x7, and x8 at [sp].

        .section .text
        .p2align 2
        .global quadASMFunction
        .type quadASMFunction, %function
        .extern quadFunction

quadASMFunction:
        // Reserve an outgoing stack-argument slot plus a frame record.
        sub sp, sp, #32
        stp x29, x30, [sp, #16]
        add x29, sp, #16

        // The incoming ninth argument remains at the caller's original sp.
        // Copy it to our outgoing stack slot; register arguments stay put.
        ldr x9, [sp, #32]
        str x9, [sp]
        bl quadFunction          // unsigned long result returned in x0

        ldp x29, x30, [sp, #16]
        add sp, sp, #32
        ret
        .size quadASMFunction, . - quadASMFunction

        .section .note.GNU-stack,"",@progbits
