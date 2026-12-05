import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Tick.Finish

/-! # `Dns::expire`, the one place proofs read it

`expire` finishes the lookup at list position `at` when its deadline has
passed (`Timeout`), or when its work is used up and its current wait has
elapsed (`Exhausted`), and says whether it left the list. A position past
the table, or a lookup with neither, changes nothing. `expire_effect` states
a run as `ExpireRun`; it is the only proof that unfolds `tick.Dns.expire`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `expire` at position `at` did, and whether the lookup left
the list. -/
inductive ExpireRun (s : Dns L S A C Q P X) (at_ : Usize) : Bool → Dns L S A C Q P X → Prop
  | outside {slot : Usize}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (out : slot ≥ L) :
      ExpireRun s at_ false s
  | timeout {slot : Usize} {row : Pending S A} {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (late : row.request.deadline ≤ s.now)
      (finish : tick.Dns.finish s at_ Failure.Timeout = ok s') :
      ExpireRun s at_ true s'
  | exhausted {slot : Usize} {row : Pending S A} {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (early : ¬ row.request.deadline ≤ s.now)
      (spent : row.remaining = 0#u32)
      (due : row.next ≤ s.now)
      (finish : tick.Dns.finish s at_ Failure.Exhausted = ok s') :
      ExpireRun s at_ true s'
  | kept {slot : Usize} {row : Pending S A}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (early : ¬ row.request.deadline ≤ s.now)
      (busy : ¬ (row.remaining = 0#u32 ∧ row.next ≤ s.now)) :
      ExpireRun s at_ false s

private theorem expire_of_run {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (run : ExpireRun s at_ b s') : tick.Dns.expire s at_ = ok (b, s') := by
  unfold tick.Dns.expire
  cases run with
  | outside find out => simp only [find, bind_ok, bind_tc_ok, out, ↓reduceIte]
  | timeout find inside read late finish =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, late, finish]
  | exhausted find inside read early spent due finish =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, early, spent, due, decide_true,
      Bool.and_self, finish]
  | @kept slot row find inside read early busy =>
    have hc : ((decide (row.remaining = 0#u32)) && (decide (row.next ≤ s.now))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h : row.remaining = 0#u32
      · exact .inr (fun h' => busy ⟨h, h'⟩)
      · exact .inl h
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, early, hc, Bool.false_eq_true]

private theorem run_of_expire {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (h : tick.Dns.expire s at_ = ok (b, s')) : ExpireRun s at_ b s' := by
  unfold tick.Dns.expire at h
  obtain ⟨slot, find, h⟩ := bind_ok_inv h
  by_cases out : slot ≥ L
  · simp only [out, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .outside find out
  · simp only [out, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    by_cases late : row.request.deadline ≤ s.now
    · simp only [late, ↓reduceIte] at h
      obtain ⟨s1, finish, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .timeout find out read late finish
    · simp only [late, ↓reduceIte] at h
      by_cases used : row.remaining = 0#u32 ∧ row.next ≤ s.now
      · obtain ⟨spent, due⟩ := used
        simp only [spent, due, decide_true, Bool.and_self, ↓reduceIte] at h
        obtain ⟨s1, finish, h⟩ := bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .exhausted find out read late spent due finish
      · have hc : ((decide (row.remaining = 0#u32)) && (decide (row.next ≤ s.now))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h' : row.remaining = 0#u32
          · exact .inr (fun h'' => used ⟨h', h''⟩)
          · exact .inl h'
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .kept find out read late used

/-- The effect lemma of `Dns::expire`. -/
theorem expire_effect (s s' : Dns L S A C Q P X) (at_ : Usize) (b : Bool) :
    tick.Dns.expire s at_ = ok (b, s') ↔ ExpireRun s at_ b s' :=
  ⟨run_of_expire, expire_of_run⟩

/-- `expire` changes the lookups, the client credits and the output queue
only (those `finish` changes). -/
theorem ExpireRun.same {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (run : ExpireRun s at_ b s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits, DnsPart.output] → p.Same s s' := by
  cases run with
  | outside => intro p _; exact DnsPart.Same.refl p s
  | kept => intro p _; exact DnsPart.Same.refl p s
  | timeout _ _ _ _ finish => exact ((finish_effect _ _ _ _).mp finish).same
  | exhausted _ _ _ _ _ _ finish => exact ((finish_effect _ _ _ _).mp finish).same

end DnsEffect.Tick
