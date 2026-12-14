import TcpLayer.Top.Join.ResolutionOffer
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! Both native preparation scans keep the resolution markers while moving
the clock, clearing scheduling deferrals and offering rows. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {waits : Nat → Option Nat}

include laws in
private theorem WaitersAccounted.of_clear_if_needed {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} (accounted : WaitersAccounted (mem := mem) before waits)
    (run : (if before.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem before now
      else ok before) = ok after) : WaitersAccounted (mem := mem) after waits := by
  split at run
  · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
    split at run
    · have cleared := run
      rw [TcpEffect.Tcp.clear_deferred_eq] at run
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, count, _⟩ := Library.bind_ok_inv run
        exact accounted.of_clear_deferred (laws := laws) count cleared
      · obtain rfl := Library.ok_inj run
        exact accounted.of_same_rows rfl
    · obtain rfl := Library.ok_inj run
      exact accounted
  · obtain rfl := Library.ok_inj run
    exact accounted

include laws in
private theorem WaitersAccounted.of_choose_walk {now : U64} {count first : Usize}
    (start : first.val < count.val) (fuel : Nat)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {length : Option Usize}
    (inside : i.val < count.val) (remaining : TcpEffect.Tcp.chooseLenRem count first i ≤ fuel)
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : TcpEffect.Tcp.chooseLenWalk₀ mem now before count first i = ok (length, after)) :
    WaitersAccounted (mem := mem) after waits := by
  induction fuel generalizing before i with
  | zero =>
    have positive := TcpEffect.Tcp.chooseLenRem_pos start inside
    omega
  | succ fuel ih =>
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ start inside] at run
    obtain ⟨⟨chosen, next⟩, offer, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have nextWaiters := accounted.of_offer (laws := laws) offer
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
        exact nextWaiters.of_same_rows rfl
      · rename_i continues
        have less := shortens continues
        exact ih nextInside (by omega) nextWaiters run

include laws in
private theorem WaitersAccounted.of_scan {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} {count : Usize}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : (do
      let first ← if before.turn < count then ok before.turn else ok 0#usize
      TcpEffect.Tcp.chooseLenWalk₀ mem now before count first first) = ok (length, after))
    (positive : count > 0#usize) :
    WaitersAccounted (mem := mem) after waits := by
  obtain ⟨first, chosen, walk⟩ := Library.bind_ok_inv run
  have inside : first.val < count.val := by
    split at chosen
    · obtain rfl := Library.ok_inj chosen
      assumption
    · obtain rfl := Library.ok_inj chosen
      exact positive
  exact accounted.of_choose_walk (laws := laws) inside _
    inside (Nat.le_refl _) walk

include laws in
private theorem WaitersAccounted.of_cold_walk {now : U64} {count : Usize}
    (fuel : Nat) {before after : Tcp M Bf Rn Rw Ow} {i seen : Usize}
    {result : Option (Usize × Usize)} (remaining : count.val - seen.val ≤ fuel)
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.choose_rows_cold_loop mem before now count i seen = ok (result, after)) :
    WaitersAccounted (mem := mem) after waits := by
  induction fuel generalizing before i seen with
  | zero =>
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
    have done : ¬ seen < count := by intro more; change seen.val < count.val at more; omega
    rw [ite_eq_right done] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact accounted
  | succ fuel ih =>
    have next : ∀ {s : Tcp M Bf Rn Rw Ow}, WaitersAccounted (mem := mem) s waits →
        (do
          let seen' ← seen + 1#usize
          let i' ← i + 1#usize
          if i' = count then Tcp.choose_rows_cold_loop mem s now count 0#usize seen'
          else Tcp.choose_rows_cold_loop mem s now count i' seen') = ok (result, after) →
        WaitersAccounted (mem := mem) after waits := by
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
      have nextMarks := accounted.of_offer (laws := laws) offer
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
          have retryMarks : WaitersAccounted (mem := mem)
              {nextState with prepared := .Nothing} waits := nextMarks.of_same_rows rfl
          have retriedMarks := retryMarks.of_offer (laws := laws) offer
          cases choice with
          | none => exact next retriedMarks run
          | some len =>
            cases prepared : retried.prepared with
            | Nothing => rw [prepared] at run; exact next retriedMarks run
            | Reset =>
              rw [prepared] at run
              have dismissed : WaitersAccounted (mem := mem)
                  {retried with prepared := .Nothing} waits := retriedMarks.of_same_rows rfl
              exact next dismissed run
            | Row =>
              rw [prepared] at run
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
              exact retriedMarks
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact accounted

include laws in
private theorem WaitersAccounted.of_choose_len {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {length : Option Usize} (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.choose_len mem before now = ok (length, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok] at run
  split at run
  · obtain ⟨⟨eff, clocked⟩, stepClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
    have marks := (accounted.of_step_clock stepClock).of_clear_if_needed (laws := laws) clear
    split at run
    · simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨⟨choice, next⟩, cold, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        rw [TcpEffect.Tcp.choose_rows_cold_eq] at cold
        obtain ⟨count, _, cold⟩ := Library.bind_ok_inv cold
        obtain ⟨_, _, walk⟩ := Library.bind_ok_inv cold
        have nextMarks := marks.of_cold_walk (laws := laws) count.val
          (Nat.sub_le ..) walk
        cases choice with
        | none =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact nextMarks.of_same_rows rfl
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
            exact nextMarks.of_same_rows rfl
        | some pair =>
          rcases pair with ⟨_, _⟩
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          exact nextMarks.of_same_rows rfl
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact marks.of_same_rows rfl
    · obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i positive
        exact marks.of_scan (laws := laws) run positive
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact marks.of_same_rows rfl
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
      exact accounted.of_choose_walk (laws := laws) inside _ inside (Nat.le_refl _) walk
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact accounted.of_same_rows rfl

include laws in
theorem WaitersAccounted.of_prepare {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) :
    WaitersAccounted (mem := mem) after waits := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem before now =
    ok (header, after) at run
  rw [TcpEffect.Tcp.layer_prepare_eq] at run
  obtain ⟨⟨choice, selected⟩, choose, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have marks := accounted.of_choose_len (laws := laws) choose
  cases choice with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact marks
  | some len =>
    cases shape : selected.prepared with
    | Nothing =>
      rw [shape] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact marks
    | Reset =>
      rw [shape] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact marks
    | Row i =>
      rw [shape] at run
      obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
      cases row with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact marks
      | some row =>
        simp only [lift, bind_ok] at run
        obtain ⟨⟨_, ⟨_, _⟩⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact marks.of_same_rows rfl

#print axioms WaitersAccounted.of_prepare

end TcpLayerTopJoin
