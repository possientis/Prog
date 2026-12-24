section .text
global sub_carry_8bits


sub_carry_8bits:

  mov al, dil
  mov cl, sil
  sub al, cl
  jc carry
  xor rax, rax  ; no borrow from subtraction
  ret
carry:
  mov rax, 1
  ret
