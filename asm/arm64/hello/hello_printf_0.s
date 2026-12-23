// Behavioural counterpart of 64bits/hello/hello_printf_0.s:
// printf with 1 argument(s), including the format in x0.
// All pointer arguments fit in x0-x7; no stack arguments are needed.

        .section .rodata
text: .asciz "Hello World!\n"

        .section .text
        .p2align 2
        .global main
        .type main, %function
        .extern printf

main:
        stp x29, x30, [sp, #-16]! // preserve frame/link registers
        mov x29, sp

        adrp x0, text
        add x0, x0, :lo12:text // argument 1
        bl printf

        mov w0, #0               // return success to libc
        ldp x29, x30, [sp], #16
        ret
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
