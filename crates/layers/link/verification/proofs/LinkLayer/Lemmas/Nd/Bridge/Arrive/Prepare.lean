import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.AskTotal
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.NdRecvDeps
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

Bridges `LinkLayerNdCore`, `LinkLayerNdWire`, `LinkLayerNdRecv`, `LinkLayerArp`,
`LinkLayerEthArrive`, and `LinkLayerProgress` into the 7 clean exported theorems
consumed by `LinkLayerTop`:

1. `ndRecvDeps`: instantiates all 17 fields of `LinkLayerNdRecv.NdRecvDeps`.
2. `request_top_spec`: `discovery.Link.request` with `CleanAt` preservation.
3. `confirm6_top_spec`: `discovery.Link.confirm6` with `CleanAt` preservation.
4. `timers_top_spec`: `discovery.Link.timers` (for `s.due ≤ s.now`) with `CleanAt` preservation.
5. `prune_owed_top_spec`: `discovery.Link.prune_owed` with `CleanAt` and post-prune invariants.
6. `resolve6_top_spec`: `discovery.Link.resolve6` with `CleanAt`, `Busy`, and `wake ≠ U64.max`.
7. `arrive_dispatch_top_spec`: `lm.takes.arrive` with `CleanAt` and exact refused-control readback.

This file: `prepare_prefix_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 7: `arrive_dispatch_top_spec` (`CleanAt` + exact refused-control readback) -/

theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [Std.bind_ok]

/-- `Eth.Receives b (.ok f1)` and `Eth.Receives b (.ok f2)` determine `f1 = f2`. -/
theorem eth_receives_ok_det {b : _root_.Link.Bytes} {f1 f2 : _root_.Link.Eth.Frame}
    (h1 : _root_.Link.Eth.Receives b (.ok f1)) (h2 : _root_.Link.Eth.Receives b (.ok f2)) :
    f1 = f2 := by
  exact _root_.Link.Eth.Receives.ok_unique h1 h2

/-- Direct readback of `prepare`'s actual post-timer and post-prune prefix states
(`advance` → due `timers` → `if owed_len > 0 then prune_owed else ok`), with zero clock-margin
assumptions. -/
theorem prepare_prefix_spec {c : _root_.Link.Calls.Config}
    {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ s_t s_p q_p,
      let s1 : lm.State := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers lm.mem s1 s1.now else ok s1) = ok s_t ∧
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed lm.mem s_t s1.now else ok s_t) = ok s_p ∧
      s_t.now = s1.now ∧ s_p.now = s1.now ∧ StateInv c s_p q_p := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hnow_le
  obtain ⟨s_t, q_t, hs_t, hs_t_now, inv_t⟩ :
      ∃ s_t q_t,
        (if s1.now ≥ s1.due then discovery.Link.timers lm.mem s1 s1.now else ok s1) = ok s_t ∧
        s_t.now = s1.now ∧ StateInv c s_t q_t := by
    by_cases hdue : s1.due ≤ s1.now
    · obtain ⟨s_t, _, q_t, timers_post⟩ := LinkLayerNdCore.timers_spec inv1
      have htim := timers_post.run
      have hnow_t := timers_post.now_eq
      have inv_t := timers_post.inv
      exact ⟨s_t, q_t, by rw [ite_eq_left hdue]; exact htim, hnow_t, inv_t⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hdue], rfl, inv1⟩
  by_cases hpos : s_t.owed_len > 0#usize
  · obtain ⟨s_p, _, q_p, prune_owed_post⟩ := LinkLayerNdCore.prune_owed_spec inv_t
    have hpr := prune_owed_post.run
    have hnow_p := prune_owed_post.now_eq
    have inv_p := prune_owed_post.inv
    exact ⟨s_t, s_p, q_p, hs_t, by rw [ite_eq_left hpos, ← hs_t_now]; exact hpr,
      hs_t_now, hnow_p.trans hs_t_now, inv_p⟩
  · exact ⟨s_t, s_t, q_t, hs_t, by rw [ite_eq_right hpos], hs_t_now, hs_t_now, inv_t⟩

end LinkLayerNdBridge
