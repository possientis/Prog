" Vim syntax file
" Language: Lean 4
" Filenames: *.lean
" Author: Hermes + gpt 6.1 sol
" Palette: the same standard highlight groups as Noel's rocq.vim.
"
" This is lexical highlighting, not an elaborator: user-defined notation
" and tactics cannot in general be classified without Lean itself.
" No editor options, indentation rules, mappings or plugins are installed.

if exists('b:current_syntax')
  finish
endif

syn case match
" Include Lean's identifier suffixes, but not operators such as - or #.
" Syntax-local iskeyword does not change the buffer's editing options.
syn iskeyword @,48-57,_,192-255,',!,?,₀-₉,⁰-⁹,ᵢ,ⱼ,ₐ-ₜ

" Ordinary references are deliberately uncoloured, just as in rocq.vim.
" Match qualified names as a unit: e.g. And.intro is not the tactic intro.
syn match leanName "\<\k\+\%(\.\k\+\)*" contains=NONE
syn region leanEscapedName start="«" end="»" oneline contains=NONE

" Commands and declaration names.
syn keyword leanCommand module prelude import public meta
syn keyword leanCommand namespace section end open export scoped
syn keyword leanCommand universe universes variable variables parameter parameters
syn keyword leanCommand include omit attribute set_option initialize builtin_initialize
syn keyword leanCommand local private protected noncomputable unsafe partial nonrec
syn keyword leanCommand mutual deriving extends where termination_by decreasing_by
syn keyword leanCommand syntax macro macro_rules elab elab_rules declare_syntax_cat
syn keyword leanCommand infix infixl infixr prefix postfix notation
syn keyword leanCommand register_option register_builtin_option run_cmd run_elab
syn keyword leanDeclaration axiom constant opaque def abbrev theorem lemma inductive structure class
      \ nextgroup=leanIdent skipwhite skipnl
syn keyword leanCommand example instance
syn match leanCommand "#\%(check\|check_failure\|eval\|eval!\|reduce\|print\|synth\|guard\|guard_msgs\|help\|exit\)\>"
syn match leanIdent contained "\k\+\%(\.\k\+\)*"
syn region leanIdent contained start="«" end="»" oneline
syn keyword leanScopeCommand namespace section end open export
      \ nextgroup=leanIdent skipwhite

" Term syntax. No special colour for library types (Nat, List, ...):
" the Rocq file likewise leaves references in types and terms uncoloured.
syn keyword leanTerm Prop Type Sort
syn keyword leanTerm fun forall exists let in if then else match
syn match leanTerm "\<with\>"
syn keyword leanTerm do return for while repeat until unless try catch finally
syn keyword leanTerm from calc show nomatch
syn match leanTerm "[∀∃λΠΣ→←↔¬∧∨≠≤≥∈∉⊆⊂∪∩×⊕▸]"
syn match leanTerm "[-+*/=<>~^&|%]"
syn match leanTerm "->\|<-\|<->\|=>\|==\|!=\|<=\|>=\|&&\|||\||>\|<|"
syn match leanTermPunctuation "[(){}\[\],:;.@⟨⟩⦃⦄]"
syn match leanTermPunctuation ":="
syn match leanTermPunctuation "\<_\>\|?\k*"

" Proof introducer, analogous to Rocq's Proof. There is no Qed in Lean 4.
syn keyword leanProofDelim by

" Tactics, including common library tactics. A keyword list rather than
" a pretend indentation parser keeps nested term proofs from leaking colour
" into the next declaration. Ambiguous term/tactic words are approximate.
syn keyword leanTactic intro intros rintro apply eapply exact exacts assumption
syn keyword leanTactic refine refine' constructor left right cases cases' rcases
syn keyword leanTactic induction induction' obtain have suffices specialize
syn keyword leanTactic revert generalize clear rename rename_i subst
syn keyword leanTactic rw rwa rewrite simp simp_all simpa dsimp simp_rw
syn keyword leanTactic unfold change conv congr congrm congr_arg
syn keyword leanTactic rfl refl symm trans calc
syn keyword leanTactic trivial contradiction exfalso false_or_by_contra by_contra by_cases
syn keyword leanTactic decide native_decide classical infer_instance infer_instance_as
syn keyword leanTactic exists use choose apply_rules solve_by_elim aesop tauto
syn keyword leanTactic funext ext ext1 ac_rfl cc injection injections
syn keyword leanTactic omega grind lia linarith nlinarith ring ring_nf norm_num norm_cast
syn keyword leanTactic push_cast exact_mod_cast positivity field_simp fin_cases interval_cases
syn keyword leanTactic split split_ifs subst_vars delta reduce whnf
syn keyword leanTactic first next case case' all_goals any_goals focus
syn keyword leanTactic fail fail_if_success done skip stop try repeat repeat'
syn keyword leanTactic trace_state trace trace_target trace_message guard_target guard_hyp
syn keyword leanTactic show_term show_goals set_option
syn keyword leanTacticKeyword at using only
" Same-line tactic headers; do not recolour a nested match ... with.
syn match leanTacticKeyword "\%(\%(\k\|\.\)\@<!\%(rcases\|cases\|cases'\|induction\|induction'\)\>\%(\%(\<\%(match\|with\)\>\|;\|=>\)\@!.\)*\)\@<=\<with\>"
syn match leanTactic "<;>"
syn match leanTactic "[·∙]"

" Restore command priority for words also used inside tactic blocks.
syn keyword leanCommand set_option

" Attributes are command metadata, not tactic calls (e.g. @[simp]).
syn region leanAttribute start="@\[" end="\]" contains=leanAttribute,leanComment,leanLineComment,leanString

" Literals. Keep numerals unobtrusive, as in the Rocq file.
syn match leanNumber "\<\d\+\%(\.\d\+\)\?\%([eE][+-]\?\d\+\)\?\>"
syn match leanNumber "\<0[xX][0-9a-fA-F]\+\>\|\<0[bB][01]\+\>\|\<0[oO][0-7]\+\>"
syn match leanEscape contained +\\\%(x[0-9a-fA-F]\{2}\|u[0-9a-fA-F]\{4}\|.\)+
syn region leanString start=+"+ skip=+\\.+ end=+"+ contains=leanEscape
" Raw strings have matching runs of hashes; backslashes do not escape.
syn region leanRawString start=+\<r\z(#*\)"+ end=+"\z1+ contains=NONE
" Apostrophes in x', f'' and universes are not character delimiters.
syn match leanCharacter +\%([[:alnum:]_'!?]\)\@<!'\%([^'\\\n]\|\\.\|\\x[0-9a-fA-F]\{2}\|\\u[0-9a-fA-F]\{4}\)'+

" All three block-comment forms (/- /-- /-!) nest in the same way.
" Do not use keepend: an inner -/ must not close the outer comment.
syn keyword leanTodo contained TODO FIXME XXX NOTE BUG
syn region leanComment start="/-" end="-/" contains=leanComment,leanTodo
syn match leanLineComment "--.*$" contains=leanTodo

" Start at the beginning so long nested comments remain correct on redraw.
syn sync fromstart

" Exactly the palette links used by the corresponding Rocq categories.
hi def link leanCommand          PreProc
hi def link leanDeclaration      PreProc
hi def link leanScopeCommand     PreProc
hi def link leanAttribute        PreProc
hi def link leanIdent            Identifier
hi def link leanTerm             Type
hi def link leanTermPunctuation  Type
hi def link leanProofDelim       Underlined
hi def link leanTactic           Keyword
hi def link leanTacticKeyword    Keyword
hi def link leanComment          Comment
hi def link leanLineComment      Comment
hi def link leanTodo             Todo
hi def link leanString           String
hi def link leanRawString        String
hi def link leanCharacter        String
hi def link leanEscape           SpecialChar

let b:current_syntax = 'lean'
