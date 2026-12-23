// Behavioural counterpart of 64bits/hello/hello_macro.s:
// expand a printf macro inside an assembly main.
        .include "print_string.s"

        .section .rodata
text:   .asciz "Hello World!"

        .section .text
        .p2align 2
        .global main
        .type main, %function

main:
        stp x29, x30, [sp, #-16]! // macro calls printf, so preserve main's return
        mov x29, sp

        print_string text

        mov w0, #0
        ldp x29, x30, [sp], #16
        ret
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
