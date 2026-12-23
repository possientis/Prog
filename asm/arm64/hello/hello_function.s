// Behavioural counterpart of 64bits/hello/hello_function.s:
// an assembly main calls print_string_func, then returns success to libc.

        .section .rodata
text:   .asciz "Hello World!"

        .section .text
        .p2align 2
        .global main
        .type main, %function
        .extern print_string_func

main:
        stp x29, x30, [sp, #-16]! // preserve frame/link registers across the call
        mov x29, sp

        adrp x0, text
        add x0, x0, :lo12:text    // string argument in x0
        bl print_string_func

        mov w0, #0               // int return value: success
        ldp x29, x30, [sp], #16
        ret
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
