// Behavioural counterpart of 64bits/hello/hello_printf_2.s:
// printf with 3 argument(s), including the format in x0.
// All pointer arguments fit in x0-x7; no stack arguments are needed.

        .section .rodata
format: .asciz "%s %s\n"
text1: .asciz "Hello"
text2: .asciz "World!"

        .section .text
        .p2align 2
        .global main
        .type main, %function
        .extern printf

main:
        stp x29, x30, [sp, #-16]! // preserve frame/link registers
        mov x29, sp

        adrp x0, format
        add x0, x0, :lo12:format // argument 1
        adrp x1, text1
        add x1, x1, :lo12:text1 // argument 2
        adrp x2, text2
        add x2, x2, :lo12:text2 // argument 3
        bl printf

        mov w0, #0               // return success to libc
        ldp x29, x30, [sp], #16
        ret
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
