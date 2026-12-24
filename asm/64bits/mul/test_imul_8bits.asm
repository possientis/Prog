section .text
global test_imul_8bits

; testing assembly multiplication instruction 'imul r'
; the semantics of which is al*r -> ax (signed multiplication)
; 
; input:
; rdi : contains desired value of al
; rsi : contains desired value of r
; rdx : specifies desired 8 bit register:
;
;     : rdx = 0 -> r = al (in which case rdi is ignored)
;     : rdx = 1 -> r = bl
;     : rdx = 2 -> r = cl
;     : rdx = 3 -> r = dl
;     : rdx = 4 -> r = dil
;     : rdx = 5 -> r = sil
;     : rdx = 6 -> r = bpl
;     : rdx = 7 -> r = spl
;     : rdx = 8 -> r = r8b
;     : rdx = 9 -> r = r9b
;     : rdx = 10 -> r = r10b
;     : rdx = 11 -> r = r11b
;     : rdx = 12 -> r = r12b
;     : rdx = 13 -> r = r13b
;     : rdx = 14 -> r = r14b
;     : rdx = 15 -> r = r15b
;
; output: returns value of register ax


test_imul_8bits:
; setting up al 
  mov al,dil      ; rdi -> al

; if dl == 0, r = al
_al:
  cmp dl,0
  jnz _bl
  mov al, sil     ; rsi -> al (overwrites previous al value) 
  imul al         ; al*al -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 1, r = bl
_bl:
  dec dl
  jnz _cl
  push rbx
  mov bl, sil     ; rsi -> bl
  imul bl         ; al*bl -> ax
  pop rbx
  and rax, 0xffff ; keeping ax
  ret

; if dl == 2, r = cl
_cl:
  dec dl
  jnz _dl
  mov cl, sil     ; rsi -> cl
  imul cl         ; al*cl -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 3, r = dl
_dl:
  dec dl
  jnz _dil
  mov dl, sil     ; rsi -> dl
  imul dl         ; al*dl -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 4, r = dil
_dil:
  dec dl
  jnz _sil
  mov dil, sil    ; rsi -> dil
  imul dil        ; al*dil -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 5, r = sil
_sil:
  dec dl
  jnz _bpl
  mov sil, sil    ; rsi -> sil
  imul sil        ; al*sil -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 6, r = bpl
; need to save base pointer and restore it
_bpl:
  dec dl
  jnz _spl
  mov r8, rbp     ; saving base pointer 
  mov bpl, sil    ; rsi -> bpl
  imul bpl        ; al*bpl -> ax
  mov rbp, r8     ; restoring base pointer
  and rax, 0xffff ; keeping ax
  ret

; if dl == 7, r = spl
; need to save stack pointer and restore it
_spl:
  dec dl
  jnz _r8b
  mov r8, rsp     ; saving stack pointer
  mov spl, sil    ; rsi -> spl
  imul spl        ; al*spl -> ax
  mov rsp,r8      ; restoring stack pointer
  and rax, 0xffff ; keeping ax
  ret

; if dl == 8, r = r8b
_r8b:
  dec dl
  jnz _r9b
  mov r8b, sil    ; rsi -> r8b
  imul r8b        ; al*r8b -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 9, r = r9b
_r9b:
  dec dl
  jnz _r10b
  mov r9b, sil    ; rsi -> r9b
  imul r9b        ; al*r9b -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 10, r = r10b
_r10b:
  dec dl
  jnz _r11b
  mov r10b, sil    ; rsi -> r10b
  imul r10b        ; al*r10b -> ax
  and rax, 0xffff ; keeping ax
  ret

; if dl == 11, r = r11b
_r11b:
  dec dl
  jnz _r12b
  mov r11b, sil    ; rsi -> r11b
  imul r11b        ; al*r11b -> ax
  and rax, 0xffff ; keeping ax
  ret
 
; if dl == 12, r = r12b
_r12b:
  dec dl
  jnz _r13b
  push r12
  mov r12b, sil    ; rsi -> r12b
  imul r12b        ; al*r12b -> ax
  pop r12
  and rax, 0xffff ; keeping ax
  ret
 
; if dl == 13, r = r13b
_r13b:
  dec dl
  jnz _r14b
  push r13
  mov r13b, sil    ; rsi -> r13b
  imul r13b        ; al*r13b -> ax
  pop r13
  and rax, 0xffff ; keeping ax
  ret

; if dl == 14, r = r14b
_r14b:
  dec dl
  jnz _r15b
  push r14
  mov r14b, sil    ; rsi -> r14b
  imul r14b        ; al*r14b -> ax
  pop r14
  and rax, 0xffff ; keeping ax
  ret

; if dl == 15, r = r15b
_r15b:
  dec dl
  jnz error
  push r15
  mov r15b, sil    ; rsi -> r15b
  imul r15b        ; al*r15b -> ax
  pop r15
  and rax, 0xffff ; keeping ax
  ret
 
error:
  xor rax, rax
  ret

