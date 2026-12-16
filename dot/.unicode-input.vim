" Unicode input shortcuts shared by Lean and Rocq buffers.
" In Insert mode: \< inserts ⟨, \> inserts ⟩, and \= inserts ≠.
" Also: \N inserts ℕ, \all inserts ∀, and \ex inserts ∃.
" Greek letters: \ga α, \gb β, \gg γ, \gd δ, \ge ε, \gl λ.
" Also: \gm μ, \gn ν, \gt τ, \gh η, \gq θ, \gw ω.
" Uppercase Greek: \gG Γ, \gD Δ, \gL Λ, \gQ Θ, \gW Ω.
" Keep symbol input separate from syntax highlighting.
scriptencoding utf-8

function! s:UnicodeInput() abort
  inoremap <buffer> <Bslash><lt> ⟨
  inoremap <buffer> <Bslash>> ⟩
  inoremap <buffer> <Bslash>= ≠
  inoremap <buffer> <Bslash>N ℕ
  inoremap <buffer> <Bslash>all ∀
  inoremap <buffer> <Bslash>ex ∃
  inoremap <buffer> <Bslash>ga α
  inoremap <buffer> <Bslash>gb β
  inoremap <buffer> <Bslash>gg γ
  inoremap <buffer> <Bslash>gd δ
  inoremap <buffer> <Bslash>ge ε
  inoremap <buffer> <Bslash>gl λ
  inoremap <buffer> <Bslash>gm μ
  inoremap <buffer> <Bslash>gn ν
  inoremap <buffer> <Bslash>gt τ
  inoremap <buffer> <Bslash>gh η
  inoremap <buffer> <Bslash>gq θ
  inoremap <buffer> <Bslash>gw ω
  inoremap <buffer> <Bslash>gG Γ
  inoremap <buffer> <Bslash>gD Δ
  inoremap <buffer> <Bslash>gL Λ
  inoremap <buffer> <Bslash>gQ Θ
  inoremap <buffer> <Bslash>gW Ω
endfunction

augroup unicode_input
  autocmd!
  autocmd FileType lean,rocq call <SID>UnicodeInput()
augroup END

" Also support sourcing this file in an existing Lean or Rocq buffer.
if index(['lean', 'rocq'], &l:filetype) >= 0
  call s:UnicodeInput()
endif
