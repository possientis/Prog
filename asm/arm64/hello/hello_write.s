// Behavioural counterpart of 64bits/hello/hello_write.s:
// call libc write with a byte buffer, then libc exit with status zero.

        .section .rodata
text:   .ascii "Hello World!\n" // not null terminated
        .equ text_length, . - text

        .section .text
        .p2align 2
        .global main
        .type main, %function
        .extern write, exit

main:
        mov x0, #1               // argument 1: stdout
        adrp x1, text
        add x1, x1, :lo12:text    // argument 2: byte buffer
        mov x2, #text_length      // argument 3: byte count
        bl write

        // sp stays aligned; no saved return address is needed since exit
        // does not return and this main never executes ret.
        mov w0, #0               // exit status: success
        bl exit
        .size main, . - main

        .section .note.GNU-stack,"",@progbits
