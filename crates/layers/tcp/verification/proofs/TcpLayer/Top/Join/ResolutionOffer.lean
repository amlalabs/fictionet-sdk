import TcpLayer.Top.Join.PrepareSteps
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! # What each offer of a row keeps

An offer reads and writes one row, and moves a reset that the row owes to the queue. What holds over each of these
(`OfferSteps`) holds over the offer (`OfferSteps.offer`). A relation of rows is such a fact (`OfferRowSteps.offer`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
  {at_ : Usize} {P : Tcp M Bf Rn Rw Ow → Prop}

/-- The queue of `after` is that of `before`. -/
structure SameQueue (before after : Tcp M Bf Rn Rw Ow) : Prop where
  owed : after.owed = before.owed := by rfl
  start : after.owed_start = before.owed_start := by rfl
  len : after.owed_len = before.owed_len := by rfl

/-- `P` holds over each write of an offer: of a row as `R` says, and of a reset that a row owes to the queue. -/
structure OfferSteps (mem : memory.Memory M Bf Rn Rw Ow) (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop)
    (P : Tcp M Bf Rn Rw Ow → Prop) : Prop where
  rows : ∀ {before after}, P before → after.rows = before.rows → SameQueue before after → P after
  write : ∀ {before after at_ old row back}, P before →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back) →
    after.rows = back (some row) → R old row → SameQueue before after → P after
  moved : ∀ {before after places at_ row back ends sq tos hop tsP tsV tsE} (owes), P before →
    mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref before.owed = ok places → before.owed_len < Slice.len places →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some row, back) →
    row.reset = .Owed ends sq tos hop tsP tsV tsE → (row.incarnation.state ≠ .Closed → owes = row.owes) →
    Tcp.owe_with_ts mem { before with rows := back (some { row with owes, reset := .None }) } ends (.Reset sq) tos hop
      tsP tsV tsE = ok after → P after

include laws in
theorem OfferSteps.offer_reset {t : U64} (walk : OfferSteps mem R P) (steps : OfferPlanSteps mem t R)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {length : Option Usize}
    (held : P before)
    (run : Tcp.offer_reset mem before at_ now = ok (length, after)) :
    P after := by
  rw [TcpEffect.Tcp.offer_reset_eq] at run
  obtain ⟨_, places, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held
  · rename_i room
    obtain ⟨⟨_, clocked⟩, stepClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have queue : SameQueue before clocked := by
      rw [TcpLayerStepClock.step_clock_ite] at stepClock
      split at stepClock <;> obtain ⟨-, rfl⟩ := Library.ok_pair_inj stepClock <;> exact {}
    replace held := walk.rows held (rows_of_step_clock stepClock) queue
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact walk.rows held (laws.rows.2.2.2 _ _ _ read) {}
    | some row =>
      simp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact walk.write held read rfl (steps.refl at_ row) {}
      · rename_i owed
        obtain ⟨⟨state, closed⟩, chosen, run⟩ := Library.bind_ok_inv run
        obtain ⟨sameState, live⟩ : row.incarnation.state = state ∧ (row.incarnation.state ≠ .Closed → closed = false) := by
          cases found : row.incarnation.state <;> simp only [found] at chosen <;>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj chosen <;> simp
        subst state
        simp only [uncurry_apply_pair] at run
        obtain ⟨owes, kept, run⟩ := Library.bind_ok_inv run
        obtain ⟨queued, owe, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        refine walk.rows (walk.moved owes held (queue.owed ▸ places) (queue.len ▸ not_le.mp room) read owed
            (fun open_ => ?_) owe) rfl {}
        rw [live open_] at kept
        exact (Library.ok_inj kept).symm

include laws in
private theorem OfferSteps.offer_plan (walk : OfferSteps mem R P) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} (steps : OfferPlanSteps mem (offerTime before now) R)
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (held : P before)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some row, back))
    (run : TcpLayerTopTimersProgress.offerTail mem before at_ now row back = ok (length, after)) :
    P after := by
  unfold TcpLayerTopTimersProgress.offerTail at run
  split at run
  · next owes =>
    obtain ⟨⟨reset, _⟩, chosen, run⟩ := Library.bind_ok_inv run
    obtain rfl : row.reset = reset := by
      cases found : row.reset <;> rw [found] at chosen <;> exact (Library.ok_pair_inj chosen).1
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, eff⟩, clock, run⟩ := Library.bind_ok_inv run
      obtain rfl : eff = offerTime before now := UScalar.eq_of_val_eq (by
        rw [offerTime_val]
        split at clock <;> cases Library.ok_inj clock <;> scalar_tac)
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, firstRow, _⟩, firstPlan, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, rowAfter, _⟩, replan, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have planned : R row firstRow := steps.planned owes firstPlan
      have replanned : R row rowAfter := by
        unfold TcpLayerTopTimersProgress.offerReplan at replan
        split at replan
        · next again =>
          obtain ⟨⟨_, _, _⟩, secondPlan, done⟩ := Library.bind_ok_inv replan
          simp only [uncurry_apply_pair] at done
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj done)
          refine steps.trans (i := at_) planned (steps.planned ?_ secondPlan)
          rcases (TcpLayerNoHangs.plan_row_cold_owes _ _ _ _ _ _ _ _ _ _ _ firstPlan).2 with same | ⟨-, none_⟩
          · exact same.trans owes
          · rw [again, PLAN_AGAIN_eq] at none_
            cases none_
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj replan)
          exact planned
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact walk.write held read rfl replanned {}
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact walk.write held read rfl replanned {}
    · exact walk.offer_reset (laws := laws) steps (walk.write held read rfl (steps.refl at_ row) {}) run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact walk.write held read rfl (steps.refl at_ row) {}

include laws in
private theorem OfferSteps.offer_after_tick (walk : OfferSteps mem R P) {before after : Tcp M Bf Rn Rw Ow}
    {now eff : U64} {length : Option Usize} (steps : OfferRowSteps mem eff R) (below : now.val ≤ eff.val)
    (due : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some row, back) →
      row.incarnation.timers.wake.val ≤ eff.val)
    (held : P before)
    (run : Tcp.offer_after_tick mem before at_ now eff = ok (length, after)) :
    P after := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact walk.rows held (laws.rows.2.2.2 _ _ _ read) {}
  | some row =>
    obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have moved : R row ticked := by
      rw [TcpEffect.tick_if_not_deferred_eq] at tick
      split at tick
      · rename_i runs
        obtain ⟨_, step, result⟩ := Library.bind_ok_inv tick
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
        exact steps.ticked runs (due read) step
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj tick)
        exact steps.refl at_ row
    obtain ⟨⟨table, reports⟩, written, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have tableEq : table = back (some ticked) := by
      split at written <;> exact (Prod.mk.inj (Library.ok_inj written)).1.symm
    obtain ⟨advice, _, run⟩ := Library.bind_ok_inv run
    let mid : Tcp M Bf Rn Rw Ow :=
      { before with rows := table, reports_owed := reports, advice_owed := advice, clock := eff }
    have written_ : P mid :=
      walk.write held read tableEq moved {}
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact walk.rows written_ (laws.rows.2.2.2 _ _ _ read) {}
    | some row =>
      have time : offerTime mid now = eff := UScalar.eq_of_val_eq ((offerTime_val ..).trans (Nat.max_eq_left below))
      exact walk.offer_plan (laws := laws) (time ▸ steps.toOfferPlanSteps) written_ read run

include laws in
theorem OfferSteps.offer (walk : OfferSteps mem R P) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} (steps : OfferRowSteps mem (offerTime before now) R)
    (held : P before)
    (run : Tcp.offer mem before at_ now = ok (length, after)) :
    P after := by
  rw [TcpEffect.Tcp.offer_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact walk.rows held (laws.rows.2.2.2 _ _ _ read) {}
  | some row =>
    dsimp only at run
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at run
    · have time : (if now < before.clock then ok before.clock else ok now) = ok (offerTime before now) :=
        (apply_ite ok ..).symm
      rw [time, bind_ok] at run
      split at run
      · rename_i due
        refine walk.offer_after_tick (laws := laws) steps (offerTime_val before now ▸ Nat.le_max_right _ _) (fun again => ?_)
          (walk.write held read rfl (steps.refl at_ row) {}) run
        obtain ⟨_, _, there, same⟩ := laws.rows.1 (back (some row)) at_
        cases Library.ok_inj (same.symm.trans again)
        cases Library.ok_inj (there.symm.trans (((laws.rows.2.1 _ _ _ _ read row).2 at_).trans (ite_eq_left rfl)))
        exact due
      · exact walk.offer_plan (laws := laws) steps.toOfferPlanSteps held read run
    · exact walk.offer_plan (laws := laws) steps.toOfferPlanSteps held read run

include laws in
/-- A relation of rows since `origin`. -/
theorem OfferPlanSteps.offerSteps {t : U64} (steps : OfferPlanSteps mem t R) (origin : Tcp M Bf Rn Rw Ow) :
    OfferSteps mem R (RowsRel mem (fun _ => R) origin) where
  rows held same _ := steps.rows held same
  write held read written one _ := steps.write laws held read written one
  moved owes held _ _ read _ kept owe := by
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact steps.write laws held read rfl (steps.reset _ owes kept)

include laws in
theorem OfferPlanSteps.offer_plan {before after origin : Tcp M Bf Rn Rw Ow} {now : U64}
    {length : Option Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (steps : OfferPlanSteps mem (offerTime before now) R)
    (held : RowsRel mem (fun _ => R) origin before)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some row, back))
    (run : TcpLayerTopTimersProgress.offerTail mem before at_ now row back = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after :=
  (steps.offerSteps (laws := laws) origin).offer_plan (laws := laws) steps held read run

include laws in
theorem OfferRowSteps.offer {before after origin : Tcp M Bf Rn Rw Ow} {now : U64}
    {length : Option Usize} (steps : OfferRowSteps mem (offerTime before now) R) (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.offer mem before at_ now = ok (length, after)) : RowsRel mem (fun _ => R) origin after :=
  (steps.offerSteps (laws := laws) origin).offer (laws := laws) steps held run

#print axioms OfferRowSteps.offer

end TcpLayerTopJoin
