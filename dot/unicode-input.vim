" Unicode input shortcuts shared by Lean and Rocq buffers.
" In Insert mode: \< inserts ⟨, \> inserts ⟩, and \= inserts ≠.
" Keep symbol input separate from syntax highlighting.
scriptencoding utf-8

function! s:UnicodeInput() abort
  inoremap <buffer> <Bslash><lt> ⟨
  inoremap <buffer> <Bslash>> ⟩
  inoremap <buffer> <Bslash>= ≠
endfunction

augroup unicode_input
  autocmd!
  autocmd FileType lean,rocq call <SID>UnicodeInput()
augroup END

" Also support sourcing this file in an existing Lean or Rocq buffer.
if index(['lean', 'rocq'], &l:filetype) >= 0
  call s:UnicodeInput()
endif
