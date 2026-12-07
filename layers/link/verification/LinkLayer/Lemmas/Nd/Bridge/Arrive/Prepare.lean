import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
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
7. `arrive_dispatch_top_spec`: `linkTakes.arrive` with `CleanAt` and exact refused-control readback.

This file: `prepare_prefix_spec`, `owes_of_prepare_prefix_ready`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

/-! ## Section 7: `arrive_dispatch_top_spec` (`CleanAt` + exact refused-control readback) -/

theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [Std.bind_ok]

/-- `Eth.Receives b (.ok f1)` and `Eth.Receives b (.ok f2)` determine `f1 = f2`. -/
theorem eth_receives_ok_det {b : _root_.Link.Bytes} {f1 f2 : _root_.Link.Eth.Frame}
    (h1 : _root_.Link.Eth.Receives b (.ok f1)) (h2 : _root_.Link.Eth.Receives b (.ok f2)) :
    f1 = f2 := by
  exact _root_.Link.Eth.Receives.ok_unique h1 h2

/-- Every `Owed` item has a valid frame length `Link.owed_len_of Mem o = ok len`. -/
private theorem owed_len_of_ok (o : Owed) : ∃ len : Usize, Link.owed_len_of Mem o = ok len := by
  unfold Link.owed_len_of
  cases o with
  | Arp _ => exact ⟨MIN_FRAME, rfl⟩
  | Nd out =>
    unfold ndwire.packet_len
    have hopt : ∃ op : Usize, (match out.option with
        | .Nothing => ok 0#usize | .Source => ok 8#usize | .Target => ok 8#usize) = ok op ∧ op.val ≤ 8 := by
      cases out.option <;> exact ⟨_, rfl, by decide⟩
    have hfix : ∃ fl : Usize, ndwire.fixed_len out.header = ok fl ∧ fl.val ≤ 40 := by
      unfold ndwire.fixed_len; cases out.header <;> exact ⟨_, rfl, by decide⟩
    obtain ⟨op, hop, hop_le⟩ := hopt
    obtain ⟨fl, hfl, hfl_le⟩ := hfix
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := fl) (by simp [ndwire.IPV6_HEADER]; scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := op) (by have : i1.val = 40 + fl.val := (by simpa [ndwire.IPV6_HEADER] using hi1v); scalar_tac))
    obtain ⟨i3, hi3, -⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := i2)
        (by have : i2.val = i1.val + op.val := by simpa using hi2v
            have : i1.val = 40 + fl.val := by simpa [ndwire.IPV6_HEADER] using hi1v
            simp [HEADER]; scalar_tac))
    refine ⟨i3, ?_⟩
    cases ho : out.option <;> simp only [ho, ok.injEq] at hop <;> subst hop <;>
      simp only [ho, Std.bind_ok, hfl, hi1, hi2, hi3]

/-- Direct readback of `prepare`'s actual post-timer and post-prune prefix states
(`advance` → due `timers` → `if owed_len > 0 then prune_owed else ok`), with zero clock-margin
assumptions. -/
theorem prepare_prefix_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ s_t s_p q_p,
      let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p ∧
      s_t.now = s1.now ∧ s_p.now = s1.now ∧ StateInv c s_p q_p := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hnow_le
  obtain ⟨s_t, q_t, hs_t, hs_t_now, inv_t⟩ :
      ∃ s_t q_t,
        (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
        s_t.now = s1.now ∧ StateInv c s_t q_t := by
    by_cases hdue : s1.due ≤ s1.now
    · obtain ⟨s_t, _, q_t, timers_post⟩ := LinkLayerNdCore.timers_spec inv1 hdue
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

/-- Unconditional `OwesPrepare` readback on `prepare`'s actual post-timer and post-prune state
`(s_t, s_p)`, with zero `max s.now now + 1 < U64.max` clock-margin hypothesis: whenever `s_p` has
any owed frame (`0 < s_p.owed_len.val`), or any ready due ND frame (`nd_ready_len > 0`), or any
ready due ARP request (`request_header = some`), `Machines.Calls.OwesPrepare linkTakes s now`
holds. -/
theorem owes_of_prepare_prefix_ready {c : _root_.Link.Calls.Config}
    {s s_t s_p : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (ht : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t)
    (hpr : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p)
    (hready_branch :
      0 < s_p.owed_len.val ∨
      (let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
       ∃ len : Usize, s1.now ≥ s_p.due ∧ discovery.Link.nd_ready_len Mem s_p s1.now = ok len ∧ 0 < len.val) ∨
      (let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
       ∃ hd s_req, s1.now ≥ s_p.arp_due ∧
         (if s1.now ≥ s_p.due then
            (do let due ← discovery.Link.next_due Mem s_p; Link.request_header Mem { s_p with due := due })
          else Link.request_header Mem s_p) = ok (some hd, s_req))) :
    Machines.Calls.OwesPrepare linkTakes s now := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  obtain ⟨s_t', s_p', q_p, ht', hpr', _, hs_p_now, inv_p⟩ := prepare_prefix_spec inv now
  have hs_t_eq : s_t' = s_t := by
    have h1 : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t := ht
    have h2 : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t' := ht'
    rw [h1, ok.injEq] at h2; exact h2.symm
  subst hs_t_eq
  have hs_p_eq : s_p' = s_p := by
    have h1 : (if s_t'.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t' s1.now else ok s_t') = ok s_p := hpr
    have h2 : (if s_t'.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t' s1.now else ok s_t') = ok s_p' := hpr'
    rw [h1, ok.injEq] at h2; exact h2.symm
  subst hs_p_eq
  have settle : LinkEffect.PrepareSettle Mem s now s1 s_t' s_p' :=
    { advance := advance_spec s now, timers := LinkEffect.timers_of_ite Mem (s1 := s1) ht'
      prune := LinkEffect.prune_of_ite Mem (s2 := s_t') (now := s1.now) hpr' }
  have prepared : ∀ {header s'}, LinkEffect.PrepareRun Mem s now header s' →
      linkTakes.LayerInst.prepare s now = ok (header, s') := fun run =>
    (LinkEffect.prepare_effect Mem s now _ _).mpr run
  by_cases hready_eq : s_p'.owed_len = 0#usize
  · rcases hready_branch with hpos | ⟨len, hdue, hlen_ok, hlen_pos⟩ | ⟨hd, s_req, harp, hreq⟩
    · rw [hready_eq] at hpos; simp at hpos
    · have hlen_gt : len > 0#usize := hlen_pos
      exact ⟨{ len := len, requested := (), least := 0#usize }, s_p',
        prepared (.nd settle hready_eq hdue hlen_ok hlen_gt)⟩
    · have hnot_lt_arp : ¬ (s1.now < s_p'.arp_due) := by
        intro hlt
        have h1 : s1.now.val < s_p'.arp_due.val := hlt
        have h2 : s_p'.arp_due.val ≤ s1.now.val := harp
        omega
      by_cases hdue : s1.now ≥ s_p'.due
      · obtain ⟨len, _, _, _, _, _, _, _, _, hlen_ok, -⟩ := LinkLayerNdWire.nd_ready_len_spec s_p' s1.now inv_p.own_len_le
        by_cases hpos : len > 0#usize
        · exact ⟨{ len := len, requested := (), least := 0#usize }, s_p',
            prepared (.nd settle hready_eq hdue hlen_ok hpos)⟩
        · obtain ⟨due, hdue_ok, -, -⟩ := LinkLayerNdCore.next_due_spec s_p' inv_p.own_len_le
          have hreq' : Link.request_header Mem { s_p' with due := due } = ok (some hd, s_req) := by
            dsimp only at hreq
            rw [ite_eq_left hdue, hdue_ok, Std.bind_ok] at hreq
            exact hreq
          exact ⟨hd, s_req,
            prepared (.due settle hready_eq hdue hlen_ok hpos hdue_ok (.request hnot_lt_arp hreq'))⟩
      · have hreq' : Link.request_header Mem s_p' = ok (some hd, s_req) := by
          dsimp only at hreq
          rw [ite_eq_right hdue] at hreq
          exact hreq
        exact ⟨hd, s_req, prepared (.idle settle hready_eq hdue (.request hnot_lt_arp hreq'))⟩
  · obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s_p'.owed.to_slice s_p'.owed_start
        (by simp [Slice.length, Array.val_to_slice]; exact inv_p.owed_start_lt))
    obtain ⟨len, hlen⟩ := owed_len_of_ok o
    refine ⟨{ len := len, requested := (), least := 0#usize }, s_p', ?_⟩
    exact prepared (.owed settle hready_eq (mem_owed_ref s_p'.owed) ho hlen)

end LinkLayerNdBridge
