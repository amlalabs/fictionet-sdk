import FictionetEngineDns
import DnsEngine.Effect.Responder.Read.Be16

/-! # `responder::read::start`, the one place proofs read it

`start` reads the query's ID, flag word and QDCOUNT with `be16` and starts
the `Query` the reader fills: nothing taken yet. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Read

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

/-- The `Query` `start` makes from the ID, flag word and QDCOUNT it read. -/
structure Started (i f c : Std.U16) (Q : responder.read.Query) : Prop where
  whole : Q.whole = false
  id : Q.id = i
  flags : Q.flags = f
  qdcount : Q.qdcount = c
  questions : Q.questions = 0#usize
  first : Q.first = none
  opts : Q.opts = 0#usize
  opt : Q.opt = none
  opt_present : Q.opt_present = false

/-- A run of `start`: `be16` at 0, 2 and 4, and the started query. -/
inductive Start (q : Slice Std.U8) (Q : responder.read.Query) : Prop
  | read {i f c : Std.U16} (id : responder.read.be16 q 0#usize = ok i)
      (flags : responder.read.be16 q 2#usize = ok f)
      (qdcount : responder.read.be16 q 4#usize = ok c) (started : Started i f c Q)

/-- The effect lemma of `read::start`. -/
theorem start_effect (q : Slice Std.U8) (Q : responder.read.Query) :
    responder.read.start q = ok Q ↔ Start q Q := by
  constructor
  · intro e
    unfold responder.read.start at e
    obtain ⟨i, hi, e⟩ := bind_eq_ok.mp e
    obtain ⟨f, hf, e⟩ := bind_eq_ok.mp e
    obtain ⟨c, hc, e⟩ := bind_eq_ok.mp e
    rw [ok.injEq] at e
    subst e
    exact .read hi hf hc
      { whole := rfl, id := rfl, flags := rfl, qdcount := rfl, questions := rfl, first := rfl,
        opts := rfl, opt := rfl, opt_present := rfl }
  · intro w
    cases w with
    | read id flags qdcount started =>
    unfold responder.read.start
    rw [id, bind_ok, flags, bind_ok, qdcount, bind_ok, ok.injEq]
    cases Q
    cases started
    simp_all

end DnsEffect.Responder.Read

namespace DnsEffect.Responder.Read

/-- `start` answers once the three header words are read. -/
theorem start_answers (q : Slice Std.U8) {i f c : Std.U16}
    (id : responder.read.be16 q 0#usize = ok i) (flags : responder.read.be16 q 2#usize = ok f)
    (qdcount : responder.read.be16 q 4#usize = ok c) :
    ∃ Q, responder.read.start q = ok Q := by
  unfold responder.read.start
  rw [id, bind_ok, flags, bind_ok, qdcount, bind_ok]
  exact ⟨_, rfl⟩

end DnsEffect.Responder.Read
