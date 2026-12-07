import FictionetEngineDns.Groups.responder_rate_same_prefix_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `RateLimit::row_for`, the one place proofs read it

`row_for` scans the accounts slice for an existing used slot matching
`(wide, prefix)`. While scanning, it remembers the first unused slot (`free`)
and the oldest used slot (`oldest`, `oldest_second`). On a match it returns
that slot unchanged; otherwise it selects `free` if one was seen or `oldest`
otherwise, initializes that slot with `used := true`, `balance := signed rate`,
`second := now_s`, `slipped := 0`, and writes the table back. `row_for_effect`
states every outcome via `RowForSteps`; this file is the only one that unfolds
`responder.rate.RateLimit.row_for` or names
`responder.rate.RateLimit.row_for_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- Fresh account written into a newly claimed or evicted slot. -/
def freshAccount (prefix_ : Array Std.U8 16#usize) (wide : Bool) (balance : Std.I64)
    (now_s : Std.U64) : responder.rate.Account :=
  { used := true, «prefix» := prefix_, wide := wide, balance := balance,
    second := now_s, slipped := 0#u32 }

/-- The walk of `row_for_loop` from index `at_` across `rows`, carrying the
best `free` and `oldest` (`oldest_second`) indices seen so far. -/
inductive RowForSteps {T : Type} (as_mut_back : Slice responder.rate.Account → T)
    (prefix_ : Array Std.U8 16#usize) (wide : Bool) (now_s : Std.U64) (rate : Std.U32)
    (rows : Slice responder.rate.Account) :
    Std.Usize → Std.Usize → Std.U64 → Std.Usize → Std.Usize → T → Prop
  /-- Matching used slot found at `at_`: return `at_` without modifying `rows`. -/
  | hit {free oldest at_ : Std.Usize} {oldest_second : Std.U64} {row : responder.rate.Account}
      (below : at_ < Slice.len rows)
      (read : Slice.index_usize rows at_ = ok row)
      (used : row.used = true)
      (same_wide : row.wide = wide)
      (same_pref : responder.rate.same_prefix row.prefix prefix_ = ok true) :
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_
        at_ (as_mut_back rows)
  /-- Used non-matching slot: update `(oldest, oldest_second)` if none yet or older. -/
  | usedOther {free oldest oldest1 at_ at1 out_idx : Std.Usize}
      {oldest_second oldest_second1 : Std.U64} {out_t : T} {row : responder.rate.Account}
      {same_p : Bool}
      (below : at_ < Slice.len rows)
      (read : Slice.index_usize rows at_ = ok row)
      (used : row.used = true)
      (same_pref : responder.rate.same_prefix row.prefix prefix_ = ok same_p)
      (mismatch : ¬ (row.wide = wide ∧ same_p = true))
      (pick_oldest : (oldest1, oldest_second1) =
        if oldest = Slice.len rows ∨ row.second < oldest_second then (at_, row.second)
        else (oldest, oldest_second))
      (inc : at_ + 1#usize = ok at1)
      (rest : RowForSteps as_mut_back prefix_ wide now_s rate rows
        free oldest1 oldest_second1 at1 out_idx out_t) :
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_
        out_idx out_t
  /-- Unused slot: remember as `free` if none recorded yet. -/
  | unused {free free1 oldest at_ at1 out_idx : Std.Usize}
      {oldest_second : Std.U64} {out_t : T} {row : responder.rate.Account}
      (below : at_ < Slice.len rows)
      (read : Slice.index_usize rows at_ = ok row)
      (unused_row : row.used = false)
      (pick_free : free1 = if free = Slice.len rows then at_ else free)
      (inc : at_ + 1#usize = ok at1)
      (rest : RowForSteps as_mut_back prefix_ wide now_s rate rows
        free1 oldest oldest_second at1 out_idx out_t) :
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_
        out_idx out_t
  /-- End of table with a chosen slot in bounds: overwrite with a fresh account. -/
  | claim {free oldest at_ chosen : Std.Usize} {oldest_second : Std.U64}
      {bal : Std.I64} {rows' : Slice responder.rate.Account}
      (past : ¬ at_ < Slice.len rows)
      (pick : chosen = if free < Slice.len rows then free else oldest)
      (in_bounds : chosen < Slice.len rows)
      (signed_eq : responder.rate.signed rate = ok bal)
      (updated : Slice.update rows chosen (freshAccount prefix_ wide bal now_s) = ok rows') :
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_
        chosen (as_mut_back rows')
  /-- End of table with no slot in bounds (empty table): return `chosen` unchanged. -/
  | empty {free oldest at_ chosen : Std.Usize} {oldest_second : Std.U64}
      (past : ¬ at_ < Slice.len rows)
      (pick : chosen = if free < Slice.len rows then free else oldest)
      (out_of_bounds : ¬ chosen < Slice.len rows) :
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_
        chosen (as_mut_back rows)

private theorem row_for_loop_to_steps {T : Type}
    (as_mut_back : Slice responder.rate.Account → T)
    (prefix_ : Array Std.U8 16#usize) (wide : Bool) (now_s : Std.U64) (rate : Std.U32)
    (rows : Slice responder.rate.Account) :
    ∀ (free oldest : Std.Usize) (oldest_second : Std.U64) (at_ : Std.Usize)
      (out_idx : Std.Usize) (out_t : T),
      responder.rate.RateLimit.row_for_loop as_mut_back prefix_ wide now_s rate rows
        free oldest oldest_second at_ = ok (out_idx, out_t) →
      RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_ out_idx out_t := by
  intro free oldest oldest_second at_ out_idx out_t h
  have hind : ∀ free oldest oldest_second at_ (r : Std.Usize × T),
      responder.rate.RateLimit.row_for_loop as_mut_back prefix_ wide now_s rate rows
        free oldest oldest_second at_ = ok r →
      match r with
      | (idx, acc) =>
        RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_ idx acc := by
    apply responder.rate.RateLimit.row_for_loop.fixpoint_induct
      as_mut_back prefix_ wide now_s rate rows
      (motive := fun f => ∀ free oldest oldest_second at_ (r : Std.Usize × T),
        f free oldest oldest_second at_ = ok r →
        match r with
        | (idx, acc) =>
          RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_ idx acc)
    · exact Loop.answers_admissible4 (fun free oldest oldest_second at_ (r : Std.Usize × T) =>
        match r with
        | (idx, acc) =>
          RowForSteps as_mut_back prefix_ wide now_s rate rows free oldest oldest_second at_ idx acc)
    · intro f ih free oldest oldest_second at_ r h
      dsimp only at h
      by_cases hlt : at_ < Slice.len rows
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨row, hread, h⟩ := Library.bind_ok_inv h
        cases hused : row.used with
        | true =>
          simp only [hused, ↓reduceIte] at h
          obtain ⟨same_p, hsp, h⟩ := Library.bind_ok_inv h
          by_cases hmatch : row.wide = wide ∧ same_p = true
          · have hmb : (decide (row.wide = wide) && same_p) = true := by simp [hmatch]
            simp only [hmb, ↓reduceIte] at h
            rw [← Library.ok_inj h]
            exact .hit hlt hread hused hmatch.1 (hmatch.2 ▸ hsp)
          · have hmb : (decide (row.wide = wide) && same_p) = false := by
              by_cases hw : row.wide = wide
              · cases hsp_val : same_p
                · simp
                · exact absurd ⟨hw, hsp_val⟩ hmatch
              · simp [hw]
            simp only [hmb, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨⟨oldest1, oldest_second1⟩, hpick, h⟩ := Library.bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            obtain ⟨at1, hinc, h⟩ := Library.bind_ok_inv h
            have hpick_eq : (oldest1, oldest_second1) =
                if oldest = Slice.len rows ∨ row.second < oldest_second then (at_, row.second)
                else (oldest, oldest_second) := by
              by_cases hob : (decide (oldest = Slice.len rows) ||
                  decide (row.second < oldest_second)) = true
              · have ho : oldest = Slice.len rows ∨ row.second < oldest_second := by
                  simpa only [Bool.or_eq_true, decide_eq_true_eq] using hob
                simp only [hob, ↓reduceIte] at hpick
                simp only [ho, ↓reduceIte]
                exact (Library.ok_inj hpick).symm
              · have hobf : (decide (oldest = Slice.len rows) ||
                    decide (row.second < oldest_second)) = false := by
                  cases h0 : (decide (oldest = Slice.len rows) ||
                    decide (row.second < oldest_second))
                  · rfl
                  · exact absurd h0 hob
                have ho : ¬ (oldest = Slice.len rows ∨ row.second < oldest_second) := by
                  intro hbad
                  apply hob
                  simpa only [Bool.or_eq_true, decide_eq_true_eq] using hbad
                simp only [hobf, Bool.false_eq_true, ↓reduceIte] at hpick
                simp only [ho, ↓reduceIte]
                exact (Library.ok_inj hpick).symm
            exact .usedOther hlt hread hused hsp hmatch hpick_eq hinc
              (ih free oldest1 oldest_second1 at1 r h)
        | false =>
          simp only [hused, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨free1, hpick, h⟩ := Library.bind_ok_inv h
          obtain ⟨at1, hinc, h⟩ := Library.bind_ok_inv h
          have hpick_eq : free1 = if free = Slice.len rows then at_ else free := by
            by_cases hf : free = Slice.len rows <;> simp only [hf, ↓reduceIte] at hpick ⊢ <;>
              exact (Library.ok_inj hpick).symm
          exact .unused hlt hread hused hpick_eq hinc
            (ih free1 oldest oldest_second at1 r h)
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨chosen, hpick, h⟩ := Library.bind_ok_inv h
        have hpick_eq : chosen = if free < Slice.len rows then free else oldest := by
          by_cases hf : free < Slice.len rows <;> simp only [hf, ↓reduceIte] at hpick ⊢ <;>
            exact (Library.ok_inj hpick).symm
        by_cases hin : chosen < Slice.len rows
        · simp only [hin, ↓reduceIte] at h
          obtain ⟨bal, hbal, h⟩ := Library.bind_ok_inv h
          obtain ⟨rows', hupd, h⟩ := Library.bind_ok_inv h
          rw [← Library.ok_inj h]
          exact .claim hlt hpick_eq hin hbal hupd
        · simp only [hin, ↓reduceIte] at h
          rw [← Library.ok_inj h]
          exact .empty hlt hpick_eq hin
  exact hind free oldest oldest_second at_ (out_idx, out_t) h

private theorem row_for_loop_of_steps {T : Type}
    {as_mut_back : Slice responder.rate.Account → T}
    {prefix_ : Array Std.U8 16#usize} {wide : Bool} {now_s : Std.U64} {rate : Std.U32}
    {rows : Slice responder.rate.Account}
    {free oldest at_ out_idx : Std.Usize} {oldest_second : Std.U64} {out_t : T}
    (steps : RowForSteps as_mut_back prefix_ wide now_s rate rows
      free oldest oldest_second at_ out_idx out_t) :
    responder.rate.RateLimit.row_for_loop as_mut_back prefix_ wide now_s rate rows
      free oldest oldest_second at_ = ok (out_idx, out_t) := by
  induction steps with
  | hit below read used same_wide same_pref =>
    rw [responder.rate.RateLimit.row_for_loop]
    simp only [below, ↓reduceIte, read, bind_ok, used, same_pref, same_wide, decide_true,
      Bool.and_self]
  | @usedOther free oldest oldest1 at_ at1 out_idx oldest_second oldest_second1 out_t row same_p
      below read used same_pref mismatch pick_oldest inc _ ih =>
    rw [responder.rate.RateLimit.row_for_loop]
    have hmb : (decide (row.wide = wide) && same_p) = false := by
      by_cases hw : row.wide = wide
      · cases same_p
        · simp
        · exact absurd ⟨hw, rfl⟩ mismatch
      · simp [hw]
    have hpick : (if (decide (oldest = Slice.len rows) || decide (row.second < oldest_second)) = true
        then ok (at_, row.second) else ok (oldest, oldest_second)) = ok (oldest1, oldest_second1) := by
      by_cases ho : oldest = Slice.len rows ∨ row.second < oldest_second
      · have hob : (decide (oldest = Slice.len rows) ||
            decide (row.second < oldest_second)) = true := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq] using ho
        simp only [hob, ↓reduceIte]
        simp only [ho, ↓reduceIte] at pick_oldest
        rw [pick_oldest]
      · have hob : (decide (oldest = Slice.len rows) ||
            decide (row.second < oldest_second)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h1 => ho (Or.inl h1), fun h2 => ho (Or.inr h2)⟩
        simp only [hob, Bool.false_eq_true, ↓reduceIte]
        simp only [ho, ↓reduceIte] at pick_oldest
        rw [pick_oldest]
    simp only [below, ↓reduceIte, read, bind_ok, used, same_pref, hmb, Bool.false_eq_true,
      hpick, uncurry_apply_pair, inc]
    exact ih
  | @unused free free1 oldest at_ at1 out_idx oldest_second out_t row
      below read unused_row pick_free inc _ ih =>
    rw [responder.rate.RateLimit.row_for_loop]
    have hpick : (if free = Slice.len rows then ok at_ else ok free) = ok free1 := by
      rw [pick_free]; split <;> rfl
    simp only [below, ↓reduceIte, read, bind_ok, unused_row, Bool.false_eq_true, hpick, inc]
    exact ih
  | @claim free oldest at_ chosen oldest_second bal rows'
      past pick in_bounds signed_eq updated =>
    rw [responder.rate.RateLimit.row_for_loop]
    have hpick : (if free < Slice.len rows then ok free else ok oldest) = ok chosen := by
      rw [pick]; split <;> rfl
    simp only [past, ↓reduceIte, hpick, bind_ok, in_bounds, signed_eq]
    unfold freshAccount at updated
    simp only [updated, bind_ok]
  | @empty free oldest at_ chosen oldest_second past pick out_of_bounds =>
    rw [responder.rate.RateLimit.row_for_loop]
    have hpick : (if free < Slice.len rows then ok free else ok oldest) = ok chosen := by
      rw [pick]; split <;> rfl
    simp only [past, ↓reduceIte, hpick, bind_ok, out_of_bounds]

/-- What a run of `RateLimit::row_for` did. -/
inductive RowForRun {T : Type}
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) (prefix_ : Array Std.U8 16#usize)
    (wide : Bool) (now_s : Std.U64) (idx : Std.Usize)
    (self' : responder.rate.RateLimit T) : Prop
  | mk {rows : Slice responder.rate.Account}
      {back : Slice responder.rate.Account → T}
      {accounts' : T}
      (view : asMut.as_mut self.accounts = ok (rows, back))
      (steps : RowForSteps back prefix_ wide now_s self.config.responses_per_second rows
        (Slice.len rows) (Slice.len rows) core.num.U64.MAX 0#usize idx accounts')
      (self_eq : self' = { self with accounts := accounts' }) :
      RowForRun asMut self prefix_ wide now_s idx self'

/-- The effect lemma of `RateLimit::row_for`. -/
theorem row_for_effect {T : Type}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) (prefix_ : Array Std.U8 16#usize)
    (wide : Bool) (now_s : Std.U64) (idx : Std.Usize)
    (self' : responder.rate.RateLimit T) :
    responder.rate.RateLimit.row_for asRef asMut self prefix_ wide now_s = ok (idx, self') ↔
      RowForRun asMut self prefix_ wide now_s idx self' := by
  unfold responder.rate.RateLimit.row_for
  constructor
  · intro h
    obtain ⟨⟨rows, back⟩, hview, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨i, t⟩, hloop, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
    exact .mk hview
      (row_for_loop_to_steps back prefix_ wide now_s self.config.responses_per_second
        rows (Slice.len rows) (Slice.len rows) core.num.U64.MAX 0#usize i t hloop)
      rfl
  · intro run
    cases run with
    | mk view steps self_eq =>
      rw [view, bind_ok]
      simp only [uncurry_apply_pair]
      rw [row_for_loop_of_steps steps, bind_ok]
      simp only [uncurry_apply_pair, self_eq]

end DnsEffect.Responder.Rate
