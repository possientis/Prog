// System V x86-64 probe: preserved GPRs, stack balance, and clear DF.
// unsigned check_preserved_gprs(function, x, y, selector)
        .text
        .global check_preserved_gprs
        .type check_preserved_gprs, @function
check_preserved_gprs:
        push %rbx
        push %rbp
        push %r12
        push %r13
        push %r14
        push %r15
        sub $24, %rsp
        mov %rsp, 8(%rsp)
        mov %rdi, %r11
        mov %rsi, %rdi
        mov %rdx, %rsi
        mov %ecx, %edx
        movabs $0x1122334455667788, %rbx
        movabs $0x2233445566778899, %rbp
        movabs $0x33445566778899aa, %r12
        movabs $0x445566778899aabb, %r13
        movabs $0x5566778899aabbcc, %r14
        movabs $0x66778899aabbccdd, %r15
        cld
        call *%r11
        xor %eax, %eax
        movabs $0x1122334455667788, %r10
        cmp %r10, %rbx
        je .Lsaved0
        or $1, %eax
.Lsaved0:
        movabs $0x2233445566778899, %r10
        cmp %r10, %rbp
        je .Lsaved1
        or $2, %eax
.Lsaved1:
        movabs $0x33445566778899aa, %r10
        cmp %r10, %r12
        je .Lsaved2
        or $4, %eax
.Lsaved2:
        movabs $0x445566778899aabb, %r10
        cmp %r10, %r13
        je .Lsaved3
        or $8, %eax
.Lsaved3:
        movabs $0x5566778899aabbcc, %r10
        cmp %r10, %r14
        je .Lsaved4
        or $16, %eax
.Lsaved4:
        movabs $0x66778899aabbccdd, %r10
        cmp %r10, %r15
        je .Lsaved5
        or $32, %eax
.Lsaved5:
        cmp %rsp, 8(%rsp)
        je .Lstack_saved
        or $64, %eax
.Lstack_saved:
        pushfq
        pop %r10
        test $0x400, %r10
        jz .Ldirection_clear
        or $128, %eax
.Ldirection_clear:
        cld
        add $24, %rsp
        pop %r15
        pop %r14
        pop %r13
        pop %r12
        pop %rbp
        pop %rbx
        ret
        .size check_preserved_gprs, . - check_preserved_gprs
        // Fixtures are called only through the restoring probe above.
        .global abi_fixture_preserves
        .type abi_fixture_preserves, @function
abi_fixture_preserves:
        ret
        .size abi_fixture_preserves, . - abi_fixture_preserves
        .global abi_fixture_clobbers
        .type abi_fixture_clobbers, @function
abi_fixture_clobbers:
        xor %ebx, %ebx
        xor %ebp, %ebp
        xor %r12d, %r12d
        xor %r13d, %r13d
        xor %r14d, %r14d
        xor %r15d, %r15d
        std
        ret
        .size abi_fixture_clobbers, . - abi_fixture_clobbers
        .section .note.GNU-stack,"",@progbits
