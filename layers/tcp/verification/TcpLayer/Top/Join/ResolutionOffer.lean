import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! Waiter preservation while the native TCP planner reads and writes a
connection slot. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

include laws in
theorem RowsKept.of_offer_reset
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize}
    (held : RowsKept mem origin before)
    (run : Tcp.offer_reset mem before at_ now = ok (length, after)) :
    RowsKept mem origin after := by
  rw [TcpEffect.Tcp.offer_reset_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held
  · obtain ⟨⟨_, clocked⟩, stepClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have clockedWaiters := held.of_step_clock stepClock
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact clockedWaiters.of_same_rows (laws.rows.2.2.2 _ _ _ read)
    | some row =>
      simp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact clockedWaiters.of_row_write laws read rfl (.of_waiter (by keeps_row))
      · obtain ⟨⟨state, _⟩, chosen, run⟩ := Library.bind_ok_inv run
        have sameState : row.incarnation.state = state := by
          cases found : row.incarnation.state <;> simp only [found] at chosen <;>
            exact (Library.ok_pair_inj chosen).1
        subst state
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨queued, owe, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, _, shaped⟩ := TcpEffect.owe_with_ts_frame mem owe
        subst queued
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact clockedWaiters.of_row_write laws read rfl (.of_waiter (by keeps_row))

include laws in
private theorem RowsKept.of_offer_plan
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (held : RowsKept mem origin before)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some row, back))
    (run : TcpLayerTopTimersProgress.offerTail mem before at_ now row back = ok (length, after)) :
    RowsKept mem origin after := by
  unfold TcpLayerTopTimersProgress.offerTail at run
  split at run
  · obtain ⟨⟨reset, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, firstRow, _⟩, firstPlan, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, rowAfter, _⟩, replan, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have firstMark : TcpEffect.Keeps firstRow row := by
        have mark := TcpEffect.plan_row_waiter firstPlan
        exact mark
      have marker : TcpEffect.Keeps rowAfter row := by
        unfold TcpLayerTopTimersProgress.offerReplan at replan
        split at replan
        · obtain ⟨⟨_, _, _⟩, secondPlan, done⟩ := Library.bind_ok_inv replan
          simp only [uncurry_apply_pair] at done
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj done)
          exact (TcpEffect.plan_row_waiter secondPlan).trans firstMark
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj replan)
          exact firstMark
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact held.of_row_write laws read rfl (.of_waiter marker)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact held.of_row_write laws read rfl (.of_waiter marker)
    · have changed := held.of_row_write laws read
        (after := {before with rows := back (some {row with reset := reset})})
        (row := {row with reset := reset}) rfl
        (.of_waiter (by keeps_row))
      exact changed.of_offer_reset (laws := laws) run
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held.of_row_write laws read rfl (.of_waiter (by keeps_row))

include laws in
private theorem RowsKept.of_offer_after_tick
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now eff : U64} {length : Option Usize}
    (held : RowsKept mem origin before)
    (run : Tcp.offer_after_tick mem before at_ now eff = ok (length, after)) :
    RowsKept mem origin after := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held.of_same_rows (laws.rows.2.2.2 _ _ _ read)
  | some row =>
    obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have tickedMark : TcpEffect.Keeps ticked row := by
      rw [TcpEffect.tick_if_not_deferred_eq] at tick
      simp only [lift, bind_ok] at tick
      split at tick
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj tick)
        keeps_row
      · obtain ⟨_, step, result⟩ := Library.bind_ok_inv tick
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
        exact TcpEffect.tick_waiter step
    obtain ⟨⟨table, reports⟩, written, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have tableEq : table = back (some ticked) := by
      split at written <;> exact (Prod.mk.inj (Library.ok_inj written)).1.symm
    obtain ⟨advice, _, run⟩ := Library.bind_ok_inv run
    let mid : Tcp M Bf Rn Rw Ow :=
      { before with rows := table, reports_owed := reports, advice_owed := advice, clock := eff }
    have midWaiters : RowsKept mem origin mid :=
      held.of_row_write laws read tableEq (.of_waiter tickedMark)
    obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact midWaiters.of_same_rows (laws.rows.2.2.2 _ _ _ read)
    | some row =>
      exact midWaiters.of_offer_plan (laws := laws) read run

include laws in
theorem RowsKept.of_offer
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {length : Option Usize}
    (held : RowsKept mem origin before)
    (run : Tcp.offer mem before at_ now = ok (length, after)) :
    RowsKept mem origin after := by
  rw [TcpEffect.Tcp.offer_eq] at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held.of_same_rows (laws.rows.2.2.2 _ _ _ read)
  | some row =>
    dsimp only at run
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact (held.of_row_write laws read rfl (.of_waiter (by keeps_row))).of_offer_after_tick
          (laws := laws) run
      · exact held.of_offer_plan (laws := laws) read run
    · exact held.of_offer_plan (laws := laws) read run

#print axioms RowsKept.of_offer

end TcpLayerTopJoin
