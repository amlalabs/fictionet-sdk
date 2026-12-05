import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::question`, the one place proofs read it

`question` is the question the query of the lookup in slot `slot` asks: its
request's question with the row's current name. A slot past the table asks
the root name with type and class 0. `question_effect` states a run as
`QuestionRun`; it is the only proof that unfolds `Dns.question`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What `question` answered for slot `slot`: past the table, the root name
with type and class 0; otherwise the row's request's question with the
row's current name. -/
inductive QuestionRun (s : Dns L S A C Q P X) (slot : U16) : Question → Prop
  | root {q : Question} (out : L.val ≤ slot.val) (rootName : q.name = names.Name.ROOT)
      (rootType : q.qtype = 0#u16) (rootClass : q.qclass = 0#u16) :
      QuestionRun s slot q
  | row {row : Pending S A}
      (read : Array.index_usize s.lookups.rows (UScalar.cast .Usize slot) = ok row) :
      QuestionRun s slot { row.request.question with «name» := row.current }

private theorem question_cast_val (slot : U16) : (UScalar.cast .Usize slot).val = slot.val := by
  scalar_tac

private theorem question_read_lt {s : Dns L S A C Q P X} {i : Usize} {row : Pending S A}
    (read : Array.index_usize s.lookups.rows i = ok row) : i.val < L.val := by
  have hget : s.lookups.rows.val[i.val]? = some row := by
    simp only [Array.index_usize] at read
    split at read <;> simp_all
  have hl := s.lookups.rows.property
  rcases Nat.lt_or_ge i.val s.lookups.rows.val.length with h' | h'
  · omega
  · rw [List.getElem?_eq_none h'] at hget; cases hget

private theorem question_of_run {s : Dns L S A C Q P X} {slot : U16} {q : Question}
    (run : QuestionRun s slot q) : Dns.question s slot = ok q := by
  unfold Dns.question lift
  simp only [bind_ok, bind_tc_ok]
  cases run with
  | root out rootName rootType rootClass =>
    have hge : UScalar.cast .Usize slot ≥ L := by
      have := question_cast_val slot; scalar_tac
    simp only [hge, ↓reduceIte]
    obtain ⟨n, t, c⟩ := q
    simp only at rootName rootType rootClass
    subst rootName rootType rootClass
    rfl
  | row read =>
    have hlt : ¬ UScalar.cast .Usize slot ≥ L := by
      have := question_read_lt read; scalar_tac
    simp only [hlt, ↓reduceIte, read, bind_ok, bind_tc_ok]

private theorem run_of_question {s : Dns L S A C Q P X} {slot : U16} {q : Question}
    (h : Dns.question s slot = ok q) : QuestionRun s slot q := by
  unfold Dns.question lift at h
  simp only [bind_ok, bind_tc_ok] at h
  by_cases hge : UScalar.cast .Usize slot ≥ L
  · simp only [hge, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .root (by have := question_cast_val slot; scalar_tac) rfl rfl rfl
  · simp only [hge, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .row read

/-- The effect lemma of `Dns::question`. -/
theorem question_effect (s : Dns L S A C Q P X) (slot : U16) (q : Question) :
    Dns.question s slot = ok q ↔ QuestionRun s slot q :=
  ⟨run_of_question, question_of_run⟩

/-- `question` always answers. -/
@[step] theorem question_spec (s : Dns L S A C Q P X) (slot : U16) :
    Dns.question s slot ⦃ q => QuestionRun s slot q ⦄ := by
  by_cases hge : UScalar.cast .Usize slot ≥ L
  · unfold Dns.question lift
    simp only [bind_ok, bind_tc_ok, hge, ↓reduceIte, WP.spec_ok]
    exact .root (by have := question_cast_val slot; scalar_tac) rfl rfl rfl
  · have hl := s.lookups.rows.property
    obtain ⟨row, read, -⟩ := ok_of_spec
      (Array.index_usize_spec s.lookups.rows (UScalar.cast .Usize slot) (by scalar_tac))
    rw [question_of_run (.row read), WP.spec_ok]
    exact .row read

end DnsEffect.Lib
