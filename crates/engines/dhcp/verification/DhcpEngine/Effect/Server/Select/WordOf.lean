import DhcpEngine.Lemmas.Server.Lib

/-! # `select::word_of`, the one place proofs read it

`word_of value`: the big-endian word (`values::be32`) of four octets, none
for any other length.

Form: branching (two outcomes). `WordRun` has one constructor per outcome
and `word_of_effect` is the iff; `word_of_four` and `word_of_other` build a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- A run of `word_of`, one constructor per outcome. -/
inductive WordRun (s : Slice U8) : Option U32 → Prop
  /-- Four octets: their word. -/
  | four {w : U32} (len : s.val.length = 4) (word : values.be32 s 0#usize = ok w) :
      WordRun s (some w)
  /-- Any other length: none. -/
  | other (len : s.val.length ≠ 4) : WordRun s none

private theorem len_four (s : Slice U8) : Slice.len s = 4#usize ↔ s.val.length = 4 := by
  constructor
  · intro he
    have := congrArg UScalar.val he
    simpa using this
  · intro h4
    exact UScalar.eq_of_val_eq (by simpa using h4)

/-- The effect lemma of `select::word_of`. -/
theorem word_of_effect (s : Slice U8) (r : Option U32) :
    server.select.word_of s = ok r ↔ WordRun s r := by
  unfold server.select.word_of
  constructor
  · intro h
    by_cases h4 : s.val.length = 4
    · simp only [(len_four s).2 h4, ↓reduceIte] at h
      obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .four h4 hw
    · have hl : ¬ (Slice.len s = 4#usize) := fun he => h4 ((len_four s).1 he)
      simp only [hl, ↓reduceIte] at h
      cases ok_inj h; exact .other h4
  · intro hr
    cases hr with
    | four h4 hw => simp only [(len_four s).2 h4, ↓reduceIte, hw, bind_ok]
    | other h4 =>
      have hl : ¬ (Slice.len s = 4#usize) := fun he => h4 ((len_four s).1 he)
      simp only [hl, ↓reduceIte]

/-- `word_of` of four octets: their word. -/
theorem word_of_four (s : Slice U8) (w : U32) (h4 : s.val.length = 4)
    (hw : values.be32 s 0#usize = ok w) :
    server.select.word_of s = ok (some w) :=
  (word_of_effect s _).mpr (.four h4 hw)

/-- `word_of` of any other length: none. -/
theorem word_of_other (s : Slice U8) (h4 : s.val.length ≠ 4) :
    server.select.word_of s = ok none :=
  (word_of_effect s _).mpr (.other h4)

end DhcpServerSelect
