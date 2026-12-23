// Behavioural counterpart of 64bits/hello/hello_syscall.s:
// write "Hello World!\n" to stdout, then exit with status zero.

        .section .rodata
text:   .ascii "Hello World!\n"
        .equ text_length, . - text

        .section .text
        .global _start

_start:
        mov x8, #64            // Linux AArch64 write system call
        mov x0, #1             // stdout
        adr x1, text           // buffer
        mov x2, #text_length   // byte count
        svc #0

        mov x8, #93            // Linux AArch64 exit system call
        mov x0, #0             // success
        svc #0

        .section .note.GNU-stack,"",@progbits
