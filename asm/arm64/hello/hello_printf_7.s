// Behavioural counterpart of 64bits/hello/hello_printf_7.s:
// printf with 8 argument(s), including the format in x0.
// All pointer arguments fit in x0-x7; no stack arguments are needed.

        .section .rodata
format: .asciz "%s%s%s %s%s%s%s\n"
text1: .asciz "He"
text2: .asciz "l"
text3: .asciz "lo"
text4: .asciz "Wor"
text5: .asciz "l"
text6: .asciz "d"
text7: .asciz "!"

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
        adrp x3, text3
        add x3, x3, :lo12:text3 // argument 4
        adrp x4, text4
        add x4, x4, :lo12:text4 // argument 5
        adrp x5, text5
        add x5, x5, :lo12:text5 // argument 6
        adrp x6, text6
        add x6, x6, :lo12:text6 // argument 7
        adrp x7, text7
        add x7, x7, :lo12:text7 // argument 8
        bl printf

        mov w0, #0               // return success to libc
        ldp x29, x30, [sp], #16
        ret
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
