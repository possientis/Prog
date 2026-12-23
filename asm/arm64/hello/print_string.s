// Behavioural counterpart of 64bits/hello/print_string.s:
// void print_string_func(const char *s) prints s followed by a newline.

// Expand a printf call for a string label. Clobbers caller-saved registers;
// the caller must preserve its return address and keep sp 16-byte aligned.
        .macro print_string text
        .pushsection .rodata
.Lformat\@:
        .asciz "%s\n"
        .popsection

        adrp x0, .Lformat\@
        add x0, x0, :lo12:.Lformat\@
        adrp x1, \text
        add x1, x1, :lo12:\text
        bl printf
        .endm

        .section .rodata
.format:
        .asciz "%s\n"

        .section .text
        .p2align 2
        .global print_string_func
        .type print_string_func, %function
        .extern printf

print_string_func:
        stp x29, x30, [sp, #-16]! // save frame/link registers; keep 16-byte alignment
        mov x29, sp              // establish this function's frame pointer

        mov x1, x0               // incoming string becomes printf's second argument
        adrp x0, .format
        add x0, x0, :lo12:.format // printf's first argument: format string
        bl printf

        ldp x29, x30, [sp], #16
        ret
        .size print_string_func, . - print_string_func

        .section .note.GNU-stack,"",@progbits
