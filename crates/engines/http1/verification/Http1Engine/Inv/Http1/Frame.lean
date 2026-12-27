module
public import Http1Engine.Record.Http1
public import Http1Engine.Lemmas.LengthBody.Reading
@[expose] public section

/-! # Frame lemmas for `Good`, `Reads`, and `Keeps`

Preserves `Good` and `Reads` across any `Http1SameExcept` update that leaves
the reading fields (`carry`, `segment`, `decoder`, `reading`, `read`,
`connection`) unchanged, and across `Calm` transitions. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Engine.Record

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- A step that queues nothing and leaves the reading state alone. -/
def Keeps (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Good s' ∧ Pushed s.user s'.user [] ∧ ∀ m n e, Reads m n e s → Reads m n e s'

/-- `Good` is preserved when `carry`, `segment`, and `read` are unchanged. -/
theorem Good.frame {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (g : Good s)
    (hca : s'.carry = s.carry) (hse : s'.segment = s.segment) (hrd : s'.read = s.read) :
    Good s' where
  carry_held h := by rw [hse]; exact g.carry_held (by rwa [← hca])
  carry_body h := by rw [hca]; exact g.carry_body (by rwa [← hrd])

/-- `Reads` is preserved when the reading fields and liveness are unchanged. -/
theorem Reads.frame {m : U64} {n e : Nat} {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hr' : Reads m n e s)
    (hca : s'.carry = s.carry) (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder)
    (hr : s'.reading = s.reading) (hrd : s'.read = s.read)
    (hl : s'.connection.live = true → s.connection.live = true) :
    Reads m n e s' where
  body := by
    obtain ⟨rd, hrb⟩ := hr'.body
    exact ⟨rd, {
      read := hrd.trans hrb.read, number := hrb.number
      to_close := hrb.to_close, discard := hrb.discard
    }⟩
  started := by rw [hr]; exact hr'.started
  acct hlv := by
    obtain ⟨left, hstate, hsum, hin⟩ := hr'.acct (hl hlv)
    refine ⟨left, by rw [hd]; exact hstate, by unfold carryLen at *; rw [hca]; exact hsum, ?_⟩
    intro sp hsp
    rw [hca] at hsp
    obtain ⟨held, hh, h1, h2⟩ := hin sp hsp
    exact ⟨held, by rw [hse]; exact hh, h1, h2⟩

/-- `Good` and `Reads` are preserved across `Http1SameExcept` when none of the
reading fields are in `changed`. -/
theorem Keeps.of_sameExcept {changed : List Http1Part}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (g : Good s)
    (h : Http1SameExcept changed s s')
    (hca : .carry ∉ changed) (hse : .segment ∉ changed) (hd : .decoder ∉ changed)
    (hr : .reading ∉ changed) (hrd : .read ∉ changed)
    (hc : .connection ∉ changed) (hu : .user ∉ changed) : Keeps s s' :=
  ⟨g.frame (h .carry hca) (h .segment hse) (h .read hrd),
    (h .user hu) ▸ Pushed.refl _,
    fun _ _ _ hr' => hr'.frame (h .carry hca) (h .segment hse) (h .decoder hd)
      (h .reading hr) (h .read hrd) (fun hlv => (h .connection hc) ▸ hlv)⟩

/-- A step that changed none of the fields the reading looks at keeps it. -/
theorem Keeps.of_same {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (g : Good s)
    (hca : s'.carry = s.carry) (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder)
    (hr : s'.reading = s.reading) (hrd : s'.read = s.read)
    (hl : s'.connection.live = s.connection.live) (hu : s'.user = s.user) : Keeps s s' :=
  ⟨g.frame hca hse hrd, hu ▸ Pushed.refl _,
    fun _ _ _ hr' => hr'.frame hca hse hd hr hrd (fun hlv => hl ▸ hlv)⟩

theorem good_of_calm {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (g : Good s) (c : Calm s s' es) : Good s' where
  carry_held hc := by rw [c.segment]; exact g.carry_held (by rwa [← c.carry])
  carry_body hr := by
    rw [c.carry]
    cases c.read with
    | same h1 => exact g.carry_body (by rwa [← h1])
    | discard h1 | ended h1 => rcases hr with h | h <;> rw [h1] at h <;> cases h
    | resume h1 _ => exact g.carry_body (Or.inr h1)

theorem other_of_benign {e : Event B} (h : Benign e) (m : U64) : Other m e := by
  refine ⟨fun h' => ?_, fun ⟨o, ho⟩ => ?_, fun ⟨t, ht⟩ => ?_, fun hi => ?_⟩
  · cases e <;> simp_all [Benign, HeadOf]
  · subst ho; simp [Benign] at h
  · subst ht; simp [Benign] at h
  · rw [IncompleteOf] at hi; subst hi; simp [Benign] at h

/-- A quiet step: what the reading sees of it. -/
theorem quiet_out {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (g : Good s) (c : Calm s s' es) (hb : ∀ e ∈ es, Benign e) {flip tmo : Prop}
    (nf : ¬ flip) (nt : ¬ tmo) :
    Good s' ∧ (∀ ev ∈ es, ∀ m, ¬ HeadOf m ev) ∧
      ∀ m n e, Reads m n e s → ReadStepOut m n e flip tmo s' es := by
  have hother : ∀ m, ∀ e ∈ es, Other m e := fun m e he => other_of_benign (hb e he) m
  refine ⟨good_of_calm g c, fun ev hev m => (hother m ev hev).1, fun m n e hr => ?_⟩
  by_cases hsame : s'.read = s.read
  · refine Or.inl ⟨?_, fun ev hev => ?_, nf, nt⟩
    · have hcl : contentLen m es = 0 := by
        unfold contentLen
        rw [List.sum_eq_zero]
        intro x hx
        obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hx
        cases ev with
        | Content k o =>
          by_cases hk : k = m
          · subst hk; exact absurd ⟨o, rfl⟩ (hother k _ hev).2.1
          · simp [hk]
        | _ => rfl
      rw [hcl, Nat.add_zero]
      exact hr.frame c.carry c.segment c.decoder c.reading hsame c.live
    · obtain ⟨h1, -, h3, h4⟩ := hother m ev hev
      exact ⟨h1, h3, h4⟩
  · refine Or.inr ⟨?_, .other nf nt (hother m)⟩
    rintro ⟨rd', hrd', -⟩
    obtain ⟨rd0, hrb⟩ := hr.body
    cases c.read with
    | same h1 => exact hsame h1
    | discard h1 | ended h1 => rw [h1] at hrd'; cases hrd'
    | resume h1 _ => rw [hrb.read] at h1; cases h1

theorem with_below_self (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    { s with below := s.below } = s := rfl

/-- The events a step queued are determined by the two queues. -/
theorem Pushed.unique {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {es1 es2 : List T} (h1 : Pushed q q' es1) (h2 : Pushed q q' es2) : es1 = es2 := by
  have hl : es1.length = es2.length := by have := h1.len; have := h2.len; omega
  apply List.ext_getElem hl
  intro j hj1 hj2
  have a1 := h1.slots j hj1
  have a2 := h2.slots j hj2
  rw [a1] at a2
  simpa using a2

theorem not_body_of {r : Read} (h : r = Read.Discard ∨ r = Read.Ended) : ∀ rd, r ≠ Read.Body rd := by
  intro rd e; rcases h with h | h <;> rw [h] at e <;> cases e

end Http1EngineLengthBody
