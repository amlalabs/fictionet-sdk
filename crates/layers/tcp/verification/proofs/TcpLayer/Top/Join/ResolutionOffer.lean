import TcpLayer.Top.Join.PrepareSteps
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! # A relation of rows over the planner's reads and writes of a connection slot -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

include laws in
theorem OfferPlanSteps.offer_reset {t : U64} (steps : OfferPlanSteps mem t R)
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize}
    (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.offer_reset mem before at_ now = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
  rw [TcpEffect.Tcp.offer_reset_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held
  · obtain ⟨⟨_, _⟩, stepClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have clocked := steps.rows held (rows_of_step_clock stepClock)
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact steps.rows clocked (laws.rows.2.2.2 _ _ _ read)
    | some row =>
      simp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.write laws clocked read rfl (steps.refl row)
      · obtain ⟨⟨state, closed⟩, chosen, run⟩ := Library.bind_ok_inv run
        obtain ⟨sameState, live⟩ : row.incarnation.state = state ∧ (row.incarnation.state ≠ .Closed → closed = false) := by
          cases found : row.incarnation.state <;> simp only [found] at chosen <;>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj chosen <;> simp
        subst state
        simp only [uncurry_apply_pair] at run
        obtain ⟨owes, kept, run⟩ := Library.bind_ok_inv run
        obtain ⟨queued, owe, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, _, shaped⟩ := TcpEffect.owe_with_ts_frame mem owe
        subst queued
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        refine steps.write laws clocked read rfl (steps.reset row owes .None fun open_ => ?_)
        rw [live open_] at kept
        exact (Library.ok_inj kept).symm

include laws in
theorem OfferPlanSteps.offer_plan {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize} (steps : OfferPlanSteps mem (offerTime before now) R)
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (held : RowsRel mem (fun _ => R) origin before)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some row, back))
    (run : TcpLayerTopTimersProgress.offerTail mem before at_ now row back = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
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
          refine steps.trans planned (steps.planned ?_ secondPlan)
          rcases (TcpLayerNoHangs.plan_row_cold_owes _ _ _ _ _ _ _ _ _ _ _ firstPlan).2 with same | ⟨-, none_⟩
          · exact same.trans owes
          · rw [again, PLAN_AGAIN_eq] at none_
            cases none_
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj replan)
          exact planned
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.write laws held read rfl replanned
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.write laws held read rfl replanned
    · exact steps.offer_reset (laws := laws) (steps.write laws held read rfl (steps.refl row)) run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact steps.write laws held read rfl (steps.refl row)

include laws in
private theorem PrepareSteps.offer_after_tick {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now eff : U64} {length : Option Usize} (steps : PrepareSteps mem eff R) (below : now.val ≤ eff.val)
    (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.offer_after_tick mem before at_ now eff = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact steps.rows held (laws.rows.2.2.2 _ _ _ read)
  | some row =>
    obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have moved : R row ticked := by
      rw [TcpEffect.tick_if_not_deferred_eq] at tick
      split at tick
      · obtain ⟨_, step, result⟩ := Library.bind_ok_inv tick
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
        exact steps.ticked step
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj tick)
        exact steps.refl row
    obtain ⟨⟨table, reports⟩, written, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have tableEq : table = back (some ticked) := by
      split at written <;> exact (Prod.mk.inj (Library.ok_inj written)).1.symm
    obtain ⟨advice, _, run⟩ := Library.bind_ok_inv run
    let mid : Tcp M Bf Rn Rw Ow :=
      { before with rows := table, reports_owed := reports, advice_owed := advice, clock := eff }
    have written_ : RowsRel mem (fun _ => R) origin mid :=
      steps.write laws held read tableEq moved
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact steps.rows written_ (laws.rows.2.2.2 _ _ _ read)
    | some row =>
      have time : offerTime mid now = eff := UScalar.eq_of_val_eq ((offerTime_val ..).trans (Nat.max_eq_left below))
      exact (time ▸ steps.toOfferPlanSteps).offer_plan (laws := laws) written_ read run

include laws in
theorem PrepareSteps.offer {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize} (steps : PrepareSteps mem (offerTime before now) R)
    (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.offer mem before at_ now = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
  rw [TcpEffect.Tcp.offer_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact steps.rows held (laws.rows.2.2.2 _ _ _ read)
  | some row =>
    dsimp only at run
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at run
    · have time : (if now < before.clock then ok before.clock else ok now) = ok (offerTime before now) :=
        (apply_ite ok ..).symm
      rw [time, bind_ok] at run
      split at run
      · exact steps.offer_after_tick (laws := laws) (offerTime_val before now ▸ Nat.le_max_right _ _)
          (steps.write laws held read rfl (steps.refl row)) run
      · exact steps.toOfferPlanSteps.offer_plan (laws := laws) held read run
    · exact steps.toOfferPlanSteps.offer_plan (laws := laws) held read run

#print axioms PrepareSteps.offer

end TcpLayerTopJoin
