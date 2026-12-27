import TcpLayer.Top.Join.ResolutionOffer
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # A relation of rows over `prepare`

Both scans of `prepare` move the clock, clear deferrals and offer rows (`PrepareSteps.prepare`). So the rows are held
as they were (`RowsKept.of_prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}
  {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

include laws in
theorem PrepareSteps.clear_if_needed (steps : PrepareSteps mem R) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} (held : RowsRel mem (fun _ => R) origin before)
    (run : (if before.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem before now
      else ok before) = ok after) : RowsRel mem (fun _ => R) origin after := by
  split at run
  · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
    split at run
    · have cleared := run
      rw [TcpEffect.Tcp.clear_deferred_eq] at run
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, count, _⟩ := Library.bind_ok_inv run
        exact steps.then_ held (.of_clear_deferred laws steps.walked count cleared)
      · obtain rfl := Library.ok_inj run
        exact steps.rows held rfl
    · obtain rfl := Library.ok_inj run
      exact held
  · obtain rfl := Library.ok_inj run
    exact held

include laws in
private theorem PrepareSteps.choose_walk (steps : PrepareSteps mem R) {now : U64} {count first : Usize}
    (start : first.val < count.val) (fuel : Nat)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {length : Option Usize}
    (inside : i.val < count.val) (remaining : TcpEffect.Tcp.chooseLenRem count first i ≤ fuel)
    (held : RowsRel mem (fun _ => R) origin before)
    (run : TcpEffect.Tcp.chooseLenWalk₀ mem now before count first i = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
  induction fuel generalizing before i with
  | zero =>
    have positive := TcpEffect.Tcp.chooseLenRem_pos start inside
    omega
  | succ fuel ih =>
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ start inside] at run
    obtain ⟨⟨chosen, next⟩, offer, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have nextWaiters := steps.offer (laws := laws) held offer
    cases chosen with
    | some len =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact nextWaiters
    | none =>
      obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, wrap, run⟩ := Library.bind_ok_inv run
      have advanceVal := TcpLayerScoreboard.add_ok _ _ _ advance
      obtain ⟨nextInside, _, _, shortens, _⟩ :=
        TcpEffect.Tcp.chooseLenStep_next start inside (by simpa using advanceVal) wrap
      split at run
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.rows nextWaiters rfl
      · rename_i continues
        have less := shortens continues
        exact ih nextInside (by omega) nextWaiters run

include laws in
private theorem PrepareSteps.scan (steps : PrepareSteps mem R) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} {count : Usize}
    (held : RowsRel mem (fun _ => R) origin before)
    (run : (do
      let first ← if before.turn < count then ok before.turn else ok 0#usize
      TcpEffect.Tcp.chooseLenWalk₀ mem now before count first first) = ok (length, after))
    (positive : count > 0#usize) :
    RowsRel mem (fun _ => R) origin after := by
  obtain ⟨first, chosen, walk⟩ := Library.bind_ok_inv run
  have inside : first.val < count.val := by
    split at chosen
    · obtain rfl := Library.ok_inj chosen
      assumption
    · obtain rfl := Library.ok_inj chosen
      exact positive
  exact steps.choose_walk (laws := laws) inside _ inside (Nat.le_refl _) held walk

include laws in
private theorem PrepareSteps.cold_walk (steps : PrepareSteps mem R) {now : U64} {count : Usize}
    (fuel : Nat) {before after : Tcp M Bf Rn Rw Ow} {i seen : Usize}
    {result : Option (Usize × Usize)} (remaining : count.val - seen.val ≤ fuel)
    (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.choose_rows_cold_loop mem before now count i seen = ok (result, after)) :
    RowsRel mem (fun _ => R) origin after := by
  induction fuel generalizing before i seen with
  | zero =>
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
    have done : ¬ seen < count := by intro more; change seen.val < count.val at more; omega
    rw [ite_eq_right done] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact held
  | succ fuel ih =>
    have next : ∀ {s : Tcp M Bf Rn Rw Ow}, RowsRel mem (fun _ => R) origin s →
        (do
          let seen' ← seen + 1#usize
          let i' ← i + 1#usize
          if i' = count then Tcp.choose_rows_cold_loop mem s now count 0#usize seen'
          else Tcp.choose_rows_cold_loop mem s now count i' seen') = ok (result, after) →
        RowsRel mem (fun _ => R) origin after := by
      intro s marks run
      obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have seenVal := TcpLayerScoreboard.add_ok _ _ _ advance
      change _ = seen.val + 1 at seenVal
      split at run <;> exact ih (by omega) marks run
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
    split at run
    · obtain ⟨⟨choice, nextState⟩, offer, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have nextMarks := steps.offer (laws := laws) held offer
      cases choice with
      | none => exact next nextMarks run
      | some len =>
        cases prepared : nextState.prepared with
        | Nothing | Row =>
          rw [prepared] at run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          exact nextMarks
        | Reset =>
          rw [prepared] at run
          obtain ⟨⟨choice, retried⟩, offer, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          have retryMarks : RowsRel mem (fun _ => R) origin
              {nextState with prepared := .Nothing} := steps.rows nextMarks rfl
          have retriedMarks := steps.offer (laws := laws) retryMarks offer
          cases choice with
          | none => exact next retriedMarks run
          | some len =>
            cases prepared : retried.prepared with
            | Nothing => rw [prepared] at run; exact next retriedMarks run
            | Reset =>
              rw [prepared] at run
              have dismissed : RowsRel mem (fun _ => R) origin
                  {retried with prepared := .Nothing} := steps.rows retriedMarks rfl
              exact next dismissed run
            | Row =>
              rw [prepared] at run
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
              exact retriedMarks
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact held

include laws in
private theorem PrepareSteps.choose_len (steps : PrepareSteps mem R) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.choose_len mem before now = ok (length, after)) :
    RowsRel mem (fun _ => R) origin after := by
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok] at run
  split at run
  · obtain ⟨⟨eff, clocked⟩, stepClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
    have marks := steps.clear_if_needed (laws := laws) (steps.rows held (rows_of_step_clock stepClock)) clear
    split at run
    · simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨⟨choice, next⟩, cold, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        rw [TcpEffect.Tcp.choose_rows_cold_eq] at cold
        obtain ⟨count, _, cold⟩ := Library.bind_ok_inv cold
        obtain ⟨_, _, walk⟩ := Library.bind_ok_inv cold
        have nextMarks := steps.cold_walk (laws := laws) count.val (Nat.sub_le ..) marks walk
        cases choice with
        | none =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact steps.rows nextMarks rfl
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact steps.rows nextMarks rfl
        | some pair =>
          rcases pair with ⟨_, _⟩
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          exact steps.rows nextMarks rfl
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.rows marks rfl
    · obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i positive
        exact steps.scan (laws := laws) marks run positive
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact steps.rows marks rfl
  · obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i positive
      obtain ⟨first, chosen, walk⟩ := Library.bind_ok_inv run
      have inside : first.val < count.val := by
        split at chosen
        · obtain rfl := Library.ok_inj chosen
          assumption
        · obtain rfl := Library.ok_inj chosen
          exact positive
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ inside inside] at walk
      exact steps.choose_walk (laws := laws) inside _ inside (Nat.le_refl _) held walk
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact steps.rows held rfl

include laws in
theorem PrepareSteps.prepare (steps : PrepareSteps mem R) {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (held : RowsRel mem (fun _ => R) origin before)
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) :
    RowsRel mem (fun _ => R) origin after := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem before now =
    ok (header, after) at run
  obtain ⟨_, choose⟩ := ((TcpEffect.Tcp.prepare_effect mem before now _ _).mp run).chosen_len
  exact steps.choose_len (laws := laws) held choose

include laws in
theorem RowsKept.of_clear_if_needed {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    (held : RowsKept mem origin before)
    (run : (if before.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem before now
      else ok before) = ok after) : RowsKept mem origin after :=
  PrepareSteps.holders.clear_if_needed (laws := laws) held run

include laws in
theorem RowsKept.of_prepare {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (held : RowsKept mem origin before)
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) : RowsKept mem origin after :=
  PrepareSteps.holders.prepare (laws := laws) held run

#print axioms RowsKept.of_prepare

end TcpLayerTopJoin
