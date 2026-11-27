import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerNdRecv
import LinkLayerNdBridgeBase
import LinkLayerEthArrive
import LinkLayerProgress
import LinkStationSend
import LinkNdHostRfc
import LinkRfc
import RfcFormLinkCalls
import LayerRfc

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
7. `arrive_dispatch_top_spec`: `linkTakes.arrive` with `CleanAt` and exact refused-control readback. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerEthArrive LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge
/-! ## Section 7: `arrive_dispatch_top_spec` (`CleanAt` + exact refused-control readback) -/

private theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [Std.bind_ok]

/-- `Eth.Receives b (.ok f1)` and `Eth.Receives b (.ok f2)` determine `f1 = f2`. -/
private theorem eth_receives_ok_det {b : _root_.Link.Bytes} {f1 f2 : _root_.Link.Eth.Frame}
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
      simp only [ho, Std.bind_ok, bind_tc_ok, hfl, hi1, hi2, hi3]

/-- Direct readback of `prepare`'s actual post-timer and post-prune prefix states
(`advance` → due `timers` → `if owed_len > 0 then prune_owed else ok`), with zero clock-margin
assumptions. -/
theorem prepare_prefix_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ s_t s_p q_p,
      let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p ∧
      s_t.now = s1.now ∧ s_p.now = s1.now ∧ StateInv c s_p q_p := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hnow_le
  obtain ⟨s_t, q_t, hs_t, hs_t_now, inv_t⟩ :
      ∃ s_t q_t,
        (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
        s_t.now = s1.now ∧ StateInv c s_t q_t := by
    by_cases hdue : s1.due ≤ s1.now
    · obtain ⟨s_t, _, q_t, htim, _, _, hnow_t, _, _, inv_t⟩ := LinkLayerNdCore.timers_spec inv1 hdue
      exact ⟨s_t, q_t, by rw [ite_eq_left hdue]; exact htim, hnow_t, inv_t⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hdue], rfl, inv1⟩
  by_cases hpos : s_t.owed_len > 0#usize
  · obtain ⟨s_p, _, q_p, hpr, _, _, hnow_p, _, _, _, _, inv_p⟩ := LinkLayerNdCore.prune_owed_spec inv_t
    exact ⟨s_t, s_p, q_p, hs_t, by rw [ite_eq_left hpos, ← hs_t_now]; exact hpr,
      hs_t_now, hnow_p.trans hs_t_now, inv_p⟩
  · exact ⟨s_t, s_t, q_t, hs_t, by rw [ite_eq_right hpos], hs_t_now, hs_t_now, inv_t⟩

/-- Unconditional `OwesPrepare` readback on `prepare`'s actual post-timer and post-prune state
`(s_t, s_p)`, with zero `max s.now now + 1 < U64.max` clock-margin hypothesis: whenever `s_p` has
any ready owed frame (`ready_owed_offset < owed_len` or a ready `.Arp` / `.Known` `.Nd` entry in
`s_p.owed`), or any ready due ND frame (`nd_ready_len > 0`), or any ready due ARP request
(`request_header = some`), `Machines.Calls.OwesPrepare linkTakes s now` holds. -/
theorem owes_of_prepare_prefix_ready {c : _root_.Link.Calls.Config}
    {s s_t s_p : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (ht : let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t)
    (hpr : let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p)
    (hready_branch :
      (∃ ready, discovery.Link.ready_owed_offset Mem s_p = ok ready ∧ ready.val < s_p.owed_len.val) ∨
      (∃ o ∈ ringElems s_p.owed.val s_p.owed_start.val s_p.owed_len.val 8,
        match o with | .Arp _ => true | .Nd out => out.target_link = .Known) ∨
      (let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
       ∃ len : Usize, s1.now ≥ s_p.due ∧ discovery.Link.nd_ready_len Mem s_p s1.now = ok len ∧ 0 < len.val) ∨
      (let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
       ∃ hd s_req, s1.now ≥ s_p.arp_due ∧
         (if s1.now ≥ s_p.due then
            (do let due ← discovery.Link.next_due Mem s_p; Link.request_header Mem { s_p with due := due })
          else Link.request_header Mem s_p) = ok (some hd, s_req))) :
    Machines.Calls.OwesPrepare linkTakes s now := by
  let now1 : U64 := if now > s.now then now else s.now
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
  obtain ⟨ready, hready, hready_le, hall_res, -⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s_p' inv_p.owed_start_lt inv_p.owed_len_le
  have hprep_prefix :
      linkTakes.LayerInst.prepare s now =
      (if ready = s_p'.owed_len then
        if s1.now ≥ s_p'.due then do
          let len ← discovery.Link.nd_ready_len Mem s_p' s1.now
          if len > 0#usize then
            ok (some ({ len, requested := (), least := 0#usize } :
              fictionet_core.layer.Header fictionet_interface_frames.Device), s_p')
          else do
            let due ← discovery.Link.next_due Mem s_p'
            if s1.now < s_p'.arp_due then ok (none, { s_p' with due := due })
            else Link.request_header Mem { s_p' with due := due }
        else if s1.now < s_p'.arp_due then ok (none, s_p')
        else Link.request_header Mem s_p'
      else do
        let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s_p'.owed
        let index ← ring_at s_p'.owed_start ready (Slice.len sl)
        let item ← Slice.index_usize sl index
        let len ← Link.owed_len_of Mem item
        ok (some ({ len, requested := (), least := 0#usize } :
          fictionet_core.layer.Header fictionet_interface_frames.Device), s_p')) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [advance_spec, Std.bind_ok]
    have ht_rw : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t' := ht'
    have hpr_rw : (if s_t'.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t' s1.now else ok s_t') = ok s_p' := hpr'
    simp only [s1, now1] at ht_rw hpr_rw ⊢
    rw [ht_rw, Std.bind_ok, hpr_rw, Std.bind_ok, hready, Std.bind_ok]
  have howes_of_ready_ne : ready ≠ s_p'.owed_len → Machines.Calls.OwesPrepare linkTakes s now := by
    intro hready_ne
    have hready_lt8 : ready.val < 8 := by
      have hne : ready.val ≠ s_p'.owed_len.val := fun h => hready_ne (UScalar.eq_of_val_eq h)
      have := inv_p.owed_len_le; omega
    have hlen8 : Slice.len s_p'.owed.to_slice = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s_p'.owed_start ready 8#usize inv_p.owed_start_lt hready_lt8 (by decide)
    have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s_p'.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨len, hlen⟩ := owed_len_of_ok o
    refine ⟨{ len := len, requested := (), least := 0#usize }, s_p', ?_⟩
    rw [hprep_prefix, ite_eq_right hready_ne, mem_owed_ref, Std.bind_ok,
      hlen8, hidx, Std.bind_ok, ho, Std.bind_ok, hlen, Std.bind_ok]
  by_cases hready_eq : ready = s_p'.owed_len
  · rcases hready_branch with ⟨r, hr, hr_lt⟩ | ⟨o, ho_mem, ho_rdy⟩ | ⟨len, hdue, hlen_ok, hlen_pos⟩ | ⟨hd, s_req, harp, hreq⟩
    · rw [hready, ok.injEq] at hr; subst hr
      rw [hready_eq] at hr_lt; omega
    · exfalso
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho_mem
      have hj_lt : j < s_p'.owed_len.val := by simpa [ringElems] using hj
      obtain ⟨out, hout, hres⟩ := hall_res j (by rw [hready_eq]; exact hj_lt)
      have hge := List.getElem?_eq_getElem hj
      rw [hout, Option.some.injEq] at hge; rw [← hge] at ho_rdy; simp [hres] at ho_rdy
    · have hlen_gt : len > 0#usize := hlen_pos
      refine ⟨{ len := len, requested := (), least := 0#usize }, s_p', ?_⟩
      rw [hprep_prefix, ite_eq_left hready_eq, ite_eq_left hdue, hlen_ok, Std.bind_ok, ite_eq_left hlen_gt]
    · have hnot_lt_arp : ¬ (s1.now < s_p'.arp_due) := by
        intro hlt
        have h1 : s1.now.val < s_p'.arp_due.val := hlt
        have h2 : s_p'.arp_due.val ≤ s1.now.val := harp
        omega
      by_cases hdue : s1.now ≥ s_p'.due
      · obtain ⟨len, _, _, _, _, _, _, _, _, hlen_ok, -⟩ := LinkLayerNdWire.nd_ready_len_spec s_p' s1.now inv_p.own_len_le
        by_cases hpos : len > 0#usize
        · refine ⟨{ len := len, requested := (), least := 0#usize }, s_p', ?_⟩
          rw [hprep_prefix, ite_eq_left hready_eq, ite_eq_left hdue, hlen_ok, Std.bind_ok, ite_eq_left hpos]
        · obtain ⟨due, hdue_ok, -, -⟩ := LinkLayerNdCore.next_due_spec s_p' inv_p.own_len_le
          have hreq' : Link.request_header Mem { s_p' with due := due } = ok (some hd, s_req) := by
            dsimp only at hreq
            rw [ite_eq_left hdue, hdue_ok, Std.bind_ok] at hreq
            exact hreq
          refine ⟨hd, s_req, ?_⟩
          rw [hprep_prefix, ite_eq_left hready_eq, ite_eq_left hdue, hlen_ok, Std.bind_ok,
            ite_eq_right hpos, hdue_ok, Std.bind_ok, ite_eq_right hnot_lt_arp, hreq']
      · have hreq' : Link.request_header Mem s_p' = ok (some hd, s_req) := by
          dsimp only at hreq
          rw [ite_eq_right hdue] at hreq
          exact hreq
        refine ⟨hd, s_req, ?_⟩
        rw [hprep_prefix, ite_eq_left hready_eq, ite_eq_right hdue, ite_eq_right hnot_lt_arp, hreq']
  · exact howes_of_ready_ne hready_eq

/-- Direct `prepare = ok (none, s_none)` readback on `prepare`'s actual post-timer and post-prune
state `(s_t, s_p)`: every owed entry in `s_p.owed` is unresolved (`ready_owed_offset = owed_len`
and no `.Arp` or `.Known` `.Nd` entry exists), no due ND frame is ready, and no due ARP request
header is produced. -/
theorem prepare_none_of_prefix_readback {c : _root_.Link.Calls.Config}
    {s s_t s_p s_none : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (ht : let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t)
    (hpr : let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p)
    (hnone : linkTakes.LayerInst.prepare s now = ok (none, s_none)) :
    discovery.Link.ready_owed_offset Mem s_p = ok s_p.owed_len ∧
    (∀ o ∈ ringElems s_p.owed.val s_p.owed_start.val s_p.owed_len.val 8,
      match o with | .Arp _ => False | .Nd out => out.target_link = .Resolve) ∧
    (let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
     s1.now ≥ s_p.due → discovery.Link.nd_ready_len Mem s_p s1.now = ok 0#usize) := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  obtain ⟨s_t', s_p', q_p, ht', hpr', _, _, inv_p⟩ := prepare_prefix_spec inv now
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
  have hnot_owes : ¬ Machines.Calls.OwesPrepare linkTakes s now := by
    rintro ⟨hd, s_some, hsome⟩
    rw [hnone, ok.injEq, Prod.mk.injEq] at hsome
    cases hsome.1
  obtain ⟨ready, hready, hready_le, hall_res, -⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s_p' inv_p.owed_start_lt inv_p.owed_len_le
  have hready_eq : ready = s_p'.owed_len := by
    by_contra hne
    have hlt : ready.val < s_p'.owed_len.val := by
      have : ready.val ≠ s_p'.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
    exact hnot_owes (owes_of_prepare_prefix_ready inv now ht' hpr' (Or.inl ⟨ready, hready, hlt⟩))
  refine ⟨by rw [← hready_eq]; exact hready, ?_, ?_⟩
  · intro o ho_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho_mem
    have hj_lt : j < s_p'.owed_len.val := by simpa [ringElems] using hj
    obtain ⟨out, hout, hres⟩ := hall_res j (by rw [hready_eq]; exact hj_lt)
    have hge := List.getElem?_eq_getElem hj
    rw [hout, Option.some.injEq] at hge
    rw [← hge]; exact hres
  · dsimp only; intro hdue
    obtain ⟨len, _, _, _, _, _, _, _, _, hlen_ok, -⟩ := LinkLayerNdWire.nd_ready_len_spec s_p' s1.now inv_p.own_len_le
    have hlen_zero : len = 0#usize := by
      by_contra hne
      have hpos : 0 < len.val := by
        have : len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); omega
      exact hnot_owes (owes_of_prepare_prefix_ready inv now ht' hpr'
        (Or.inr (Or.inr (Or.inl ⟨len, hdue, hlen_ok, hpos⟩))))
    rwa [hlen_zero] at hlen_ok

/-- Exact native admission readback when `linkTakes.arrive s now below` leaves a control frame
unconsumed (`a = .Done`, `below = []`, `up = []`) on a full lower reply queue (`s'.owed_len = 8`).
- Assigned NS: after `advance` + due `timers` + `expire_anycast_owed`, an accepted Neighbor
  Solicitation for an assigned address met `s'.owed_len = 8` with
  `replace_pending_reply = ok (false, s')`, leaving `s'` unchanged with no learning and no reply.
- ARP: after `advance` + `prune_owed`, an ARP frame still met `s'.owed_len = 8`.
In either case, unconditionally (for every `now : U64`, with zero clock-margin assumption),
whenever `prepare`'s actual post-timer and post-prune state `(s_t, s_p)` has any ready owed item
(`ready_owed_offset < owed_len` or a ready `.Arp` / `.Known` `.Nd` entry) or any ready due ND/ARP
header, `Machines.Calls.OwesPrepare linkTakes s now` holds. -/
def RefusedControlAdmission (s s' : ArrayLink) (now : U64) : Prop :=
  s'.owed_len.val = 8 ∧
  ((∃ (env : ndwire.Envelope) (target : U128) (slla : Option (Std.Array U8 6#usize))
      (index : Usize) (own : nd.Own) (before learned : Option nd.Entry),
      nd.Nd.own_place Mem s'.nd target = ok index ∧
      index ≠ s'.nd.own_len ∧
      s'.nd.own.val[index.val]? = some own ∧
      own.state = .Assigned ∧
      nd.Nd.entry Mem s'.nd env.source = ok before ∧
      nd.ns_learn env.source slla before = ok learned ∧
      discovery.Link.replace_pending_reply Mem s' env.source learned = ok (false, s') ∧
      discovery.Link.solicited Mem s' s'.now env target slla = ok s') ∨
   (let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
    discovery.Link.prune_owed Mem s1 s1.now = ok s')) ∧
  (∀ s_t s_p,
    let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
    (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t →
    (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p →
    ((∃ ready, discovery.Link.ready_owed_offset Mem s_p = ok ready ∧ ready.val < s_p.owed_len.val) ∨
     (∃ o ∈ ringElems s_p.owed.val s_p.owed_start.val s_p.owed_len.val 8,
       match o with | .Arp _ => true | .Nd out => out.target_link = .Known) ∨
     (∃ len : Usize, s1.now ≥ s_p.due ∧ discovery.Link.nd_ready_len Mem s_p s1.now = ok len ∧ 0 < len.val) ∨
     (∃ hd s_req, s1.now ≥ s_p.arp_due ∧
       (if s1.now ≥ s_p.due then
          (do let due ← discovery.Link.next_due Mem s_p; Link.request_header Mem { s_p with due := due })
        else Link.request_header Mem s_p) = ok (some hd, s_req))) →
    Machines.Calls.OwesPrepare linkTakes s now)

/-- Non-assigned Neighbor Solicitation (`idx = own_len`, `Tentative`, or `Duplicate`) never touches
the lower reply queue and always consumes the frame, even when `s.owed_len = 8`. -/
private theorem solicited_non_assigned_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (idx : Usize)
    (hidx_ok : nd.Nd.own_place Mem s.nd target = ok idx)
    (hidx_le : idx.val ≤ s.nd.own_len.val)
    (hidx_ne : ∀ j < idx.val, ∀ o, s.nd.own.val[j]? = some o → o.address ≠ target)
    (hidx_lt : idx.val < s.nd.own_len.val → ∃ o, s.nd.own.val[idx.val]? = some o ∧ o.address = target)
    (hnot_ass : ∀ o, idx ≠ s.nd.own_len → s.nd.own.val[idx.val]? = some o → o.state ≠ .Assigned)
    (hup_len : s.owed_up_len.val ≤ 32)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp (.accept (.ns (ip6Of target)) os)) :
    ∃ s' es q',
      discovery.Link.solicited Mem s s.now env target slla = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline <;> simp [hm0_mono, *]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  unfold discovery.Link.solicited
  rw [hidx_ok, Std.bind_ok]
  by_cases heq_len : idx = s.nd.own_len
  · simp only [heq_len, ↓reduceIte]
    have hnone_both : q.nd.test (ip6Of target) = none ∧ q.nd.assigned (ip6Of target) = false := by
      apply (own_mem_iff_of_stateInv inv target).1.mpr
      intro i hi o ho ha
      have hne := hidx_ne i (by rw [heq_len]; exact hi)
      rw [ho] at hne; exact absurd ha (by simpa using hne)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_nd : _root_.Link.Calls.Step c q
        (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
      refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
      · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
      · simp only [_root_.Link.Calls.Accepts, hnone_both.1, hnone_both.2, Bool.false_eq_true, ↓reduceIte]
      · simp
      · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hnone_both.1, hm0_or]
    refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
      rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
      inv.with_missedDeadline m0 hm0_mono⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
  · simp only [heq_len, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
    have hlt_val : idx.val < s.nd.own_len.val := by
      have hne : idx.val ≠ s.nd.own_len.val := fun e => heq_len (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho, ho_addr⟩ := hidx_lt hlt_val
    have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
    have hidx_get : Slice.index_usize s.nd.own.to_slice idx = ok o := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, ho]
    rw [hidx_get, Std.bind_ok]
    cases host : o.state with
    | Assigned => exact absurd host (hnot_ass o heq_len ho)
    | Duplicate =>
      simp only [bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.2 host
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, Bool.false_eq_true, ↓reduceIte]
        · simp
        · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hta.1, hm0_or]
      refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
        rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
        inv.with_missedDeadline m0 hm0_mono⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Tentative =>
      simp only [bind_ok_pair, ↓reduceIte]
      have hrz : o.dad.received = 0#u32 := (inv.own_dad_inv idx.val hlt_val o ho host).2.1
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).1 host
      have hmut_idx : Slice.index_mut_usize s.nd.own.to_slice idx =
          ok (o, fun v => s.nd.own.to_slice.set idx v) := by
        rw [Slice.index_mut_usize, hidx_get, Std.bind_tc_ok]
      by_cases hsrc0 : env.source = 0#u128
      · have hdad_ok : nd.dad_on_ns s.nd.loopback env.source o.dad =
            ok ({ o.dad with received := 1#u32 }, nd.Verdict.Duplicate) := by
          unfold nd.dad_on_ns
          rw [inv.loopback_s, hsrc0, hrz]
          obtain ⟨u1, hu1, hu1v⟩ := LinkStationSend.ok_of_spec
            (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
          have hu1_eq : u1 = 1#u32 := UScalar.eq_of_val_eq (by simpa using hu1v)
          subst hu1_eq
          simp [hu1]
        rw [hdad_ok, bind_ok_pair, array_as_mut_eq, bind_ok_pair, hmut_idx, bind_ok_pair]
        simp only [Std.bind_ok, ↓reduceIte]
        let o_dad : nd.Own := { o with dad := { o.dad with received := 1#u32 } }
        let s_dad : ArrayLink :=
          { s with nd := { s.nd with own := arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o_dad) } }
        have hs_dad_own : s_dad.nd.own.val = s.nd.own.val.set idx.val o_dad := by
          change (arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o_dad)).val = _
          rw [arrayMutBack_val _ _ (by simp [Slice.set, Slice.setAtNat, Array.val_to_slice, hlen4])]
          simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        have hs_dad_get : s_dad.nd.own.val[idx.val]? = some o_dad := by
          rw [hs_dad_own, List.getElem?_set_self (by omega)]
        obtain ⟨s', hfd_ok, hs'_eq, hown_val', hup_len', hup_ring'⟩ :=
          LinkLayerNdCore.found_duplicate_spec s_dad idx o_dad hidx4 hs_dad_get inv.owed_up_start_lt hup_len
        have hs'_eq_s : s' = { s with
            nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
            owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
          rw [hs'_eq]
        have hown_val_s : s'.nd.own.val =
            s.nd.own.val.set idx.val { o with dad := { o.dad with received := 1#u32 }, state := .Duplicate, deadline := core.num.U64.MAX } := by
          rw [hown_val', hs_dad_own, List.set_set]
        have hup_ring_s : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
            _root_.Link.Calls.pushOwedUp (some 16)
              ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
              [readOwedUp (OwedUp.Address (.Duplicate o.address false))] := by
          simpa [s_dad, o_dad] using hup_ring'
        obtain ⟨hends, hdis, ht_b, ht_a, ha_a, inv'⟩ :=
          found_duplicate_stateInv inv idx o { o.dad with received := 1#u32 } hlt_val ho host
            hs'_eq_s hown_val_s hup_len' hup_ring_s hm0
        have hdad_spec : _root_.Link.Nd.Host.dadOnNs c.loopback ip.src ⟨o.dad.sent.val, o.dad.received.val⟩ =
            (⟨o.dad.sent.val, o.dad.received.val + 1⟩, .duplicate) := by
          unfold _root_.Link.Nd.Host.dadOnNs
          rw [inv.loopback_c, hip_src, hsrc0, ip6Of_zero]
          simp
        let n' : _root_.Link.Calls.NdState :=
          { q.nd with
            own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
            owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
              [.report (.duplicate (ip6Of o.address).toList false)] }
        let q' : _root_.Link.Calls.State :=
          { q.at s.now.val with
            nd := { n' with missedDeadline := n'.missedDeadline || m0 }
            dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
              else q.dups ++ [(ip6Of o.address, false)] }
        have hends_after_setTest :
            (q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val + 1⟩).Ends c (ip6Of target) .duplicate n' := by
          have hwo_set : _root_.Link.Nd.Host.without
              (q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val + 1⟩).own (ip6Of target) =
              _root_.Link.Nd.Host.without q.nd.own (ip6Of target) := by
            unfold _root_.Link.Calls.NdState.setTest _root_.Link.Nd.Host.without
            simp only [List.filter_map]
            induction q.nd.own with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons, List.map_cons]
              by_cases hxa : x.address = ip6Of target
              · cases hst : x.status <;> simp [hxa, hst, ih]
              · simp [hxa, ih]
          refine ⟨_root_.Link.Nd.Host.without q.nd.own (ip6Of o.address),
            [.duplicate (ip6Of o.address).toList false],
            ⟨false, by simp, by rw [ho_addr]; rfl, by rw [ho_addr, hwo_set]⟩, ?_⟩
          simp [n', _root_.Link.Calls.NdState.setTest, inv.ipv6_enabled]
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, n', ?_, ?_, ?_⟩
          · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, hdad_spec]
            exact hends_after_setTest
          · simp [n', inv.ipv6_enabled]
          · simp only [ho_addr, inv.ipv6_enabled] at ht_b ht_a ha_a ⊢
            simp [q', n', ht_b, ht_a, ha_a, hdis, ho_addr, inv.ipv6_enabled]
        refine ⟨s', [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          hfd_ok, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_,
          by rw [hs'_eq_s]; exact rsFieldsPreserved_refl s, inv'⟩
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
      · have hdad_ok : nd.dad_on_ns s.nd.loopback env.source o.dad = ok (o.dad, nd.Verdict.Pending) := by
          unfold nd.dad_on_ns
          have hne : (env.source != 0#u128) = true := bne_iff_ne.mpr hsrc0
          simp [hne]
        rw [hdad_ok, bind_ok_pair, array_as_mut_eq, bind_ok_pair, hmut_idx, bind_ok_pair]
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hs_unch : { s with nd := { s.nd with own := arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o) } } = s := by
          have harr : arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o) = s.nd.own := by
            apply Std.Array.ext
            rw [arrayMutBack_val _ _ (by simp [Slice.set, Slice.setAtNat, Array.val_to_slice, hlen4])]
            simp only [Slice.set, Slice.setAtNat, Array.val_to_slice, Slice.from_val]
            apply List.ext_getElem (by simp)
            intro k hk1 hk2
            by_cases hk : k = idx.val
            · subst hk
              rw [List.getElem_set_self]
              rw [List.getElem?_eq_getElem hk2] at ho
              exact (Option.some.inj ho).symm
            · exact List.getElem_set_ne (Ne.symm hk) hk1
          simp [harr]
        rw [hs_unch]
        have hdad_spec : _root_.Link.Nd.Host.dadOnNs c.loopback ip.src ⟨o.dad.sent.val, o.dad.received.val⟩ =
            (⟨o.dad.sent.val, o.dad.received.val⟩, .pending) := by
          unfold _root_.Link.Nd.Host.dadOnNs
          have hunsp : ip.src ≠ _root_.Link.Nd.unspecified := by
            rw [hip_src, ← ip6Of_zero]; exact fun e => hsrc0 (ip6Of_inj e)
          simp [hunsp]
        have hsetTest_id : q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val⟩ = q.nd := by
          unfold _root_.Link.Calls.NdState.setTest
          rcases q with ⟨arp, a4, dups, ndst⟩
          dsimp only
          have hmap_pt : ∀ x ∈ ndst.own, (if x.address = ip6Of target then
              match x.status with
              | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
              | .assigned _ => x
            else x) = x := by
            intro x hx
            split
            · rename_i hxa
              cases hxs : x.status with
              | assigned _ => rfl
              | tentative d =>
                have htest_x : ndst.test (ip6Of target) = some d := by
                  rw [inv.own_eq, List.mem_filterMap] at hx
                  obtain ⟨o2, ho2m, ho2f⟩ := hx
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
                  have hj' : j < s.nd.own_len.val := by
                    have := inv.own_len_le
                    rw [List.length_take, s.nd.own.property] at hj; omega
                  have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
                    rw [List.getElem_take, List.getElem?_eq_getElem (by rw [hlen4]; have := inv.own_len_le; omega)]
                  cases hst2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).state with
                  | Duplicate => rw [hst2] at ho2f; cases ho2f
                  | Assigned => rw [hst2] at ho2f; cases ho2f; simp at hxs
                  | Tentative =>
                    rw [hst2] at ho2f; cases ho2f
                    have ha2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).address = o.address :=
                      ip6Of_inj (hxa.trans (by rw [ho_addr]))
                    have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho ha2
                    subst hij; rw [ho] at hg2; cases hg2
                    cases hxs; exact hta.1
                rw [hta.1] at htest_x; cases htest_x
                dsimp only; cases x; simp only at hxs; simp [hxs]
            · rfl
          have hmap : ∀ (l : List _root_.Link.Nd.Host.OwnAddress),
              (∀ x ∈ l, (if x.address = ip6Of target then
                match x.status with
                | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
                | .assigned _ => x
              else x) = x) →
              l.map (fun x => if x.address = ip6Of target then
                match x.status with
                | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
                | .assigned _ => x
              else x) = l := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.map_cons, hl a (List.mem_cons_self),
                ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have hm := hmap ndst.own hmap_pt
          clear * - hm
          cases ndst
          simp only [_root_.Link.Calls.NdState.mk.injEq, true_and, and_true]
          exact hm
        let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
          · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, hdad_spec, hsetTest_id]
          · simp
          · have htent_t : q.nd.tentative (ip6Of target) = true := by
              simp [_root_.Link.Calls.NdState.tentative, hta.1]
            simp [q', hqat, htent_t, hm0_or]
        refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
          inv.with_missedDeadline m0 hm0_mono⟩
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl

/-- Read-and-dispatch tail of `discovery.Link.discovery` when `s.owed_len = 8`:
every non-NS message, every non-assigned NS, every NS freed by `expire_anycast_owed`, and every
assigned NS admitted by `replace_pending_reply = ok (true, _)` consumes the frame; only an
assigned NS with `s'.owed_len = 8` and `replace_pending_reply = ok (false, s')` is refused. -/
private theorem discovery_full_dispatch_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8) (env : ndwire.Envelope)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535)
    (hfull : s.owed_len.val = 8)
    (hquiesc : TimersQuiescent s)
    (hcarries :
      let ip : _root_.Link.Nd.IpFields :=
        { src := ip6Of env.source, dst := ip6Of env.destination,
          hopLimit := env.hop_limit.val,
          extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
          securityOverhead := 0, checksumDestination := none }
      let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
      _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst) :
    ∃ s' es q',
      (do
        let b_l ← nd.Nd.listens Mem s.nd env.destination
        let b1 ← nd.is_multicast env.source
        if ((¬ b_l) || (env.source = 1#u128)) || b1 then ok (true, s)
        else do
          let s4 ← nd.Nd.owned Mem s.nd
          let s5 ← lift (Array.to_slice s.nd.dests)
          let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache
          let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref s.nd.routers
          let o1 ← ndwire.read p env s4 s5 s6 s7
          match o1 with
          | none => ok (true, s)
          | some read => do
            let self3 ← if s.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem s s.now else ok s
            match read.header with
            | .RouterSolicitation => ok (true, self3)
            | .RouterAdvertisement _ _ _ _ _ _ => do
              let self4 ← discovery.Link.router_advertised Mem self3 s.now env read
              ok (true, self4)
            | .NeighborSolicitation target => do
              let self4 ← discovery.Link.solicited Mem self3 s.now env target read.slla
              ok (true, self4)
            | .NeighborAdvertisement router solicited overrides target => do
              let self4 ← discovery.Link.advertised Mem self3 s.now target (router, solicited, overrides) read.tlla
              ok (true, self4)
            | .Redirect target destination => do
              let self4 ← discovery.Link.redirected Mem self3 s.now target destination read.tlla
              ok (true, self4)) = ok (true, s') ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
      StateInv c s' q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∨
       (es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        s'.owed_len.val = 8 ∧
        ∃ (target : U128) (slla : Option (Std.Array U8 6#usize))
          (index : Usize) (own : nd.Own) (before learned : Option nd.Entry),
          nd.Nd.own_place Mem s'.nd target = ok index ∧
          index ≠ s'.nd.own_len ∧
          s'.nd.own.val[index.val]? = some own ∧
          own.state = .Assigned ∧
          nd.Nd.entry Mem s'.nd env.source = ok before ∧
          nd.ns_learn env.source slla before = ok learned ∧
          discovery.Link.replace_pending_reply Mem s' env.source learned = ok (false, s') ∧
          discovery.Link.solicited Mem s' s'.now env target slla = ok s')) := by
  let deps := ndRecvDeps c
  let ip : _root_.Link.Nd.IpFields :=
    { src := ip6Of env.source, dst := ip6Of env.destination,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
  rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  by_cases hdrop : (((¬ decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of env.destination))) ||
      (env.source = 1#u128)) || _root_.Link.Nd.isMulticast (ip6Of env.source)) = true
  · simp only [hdrop, ↓reduceIte]
    have hnot_cond : ¬ (q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
        _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false) := by
      rintro ⟨_, hident, hnlb, hnmc⟩
      have h1 : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp hnlb
      simp [ip, hident, h1, hnmc] at hdrop
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
      refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, rfl, by rw [hqat]⟩
      simp only [hnot_cond, ↓reduceIte]
    refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q', rfl, runs_single hstep_dis,
      rfl, rfl, rfl, ?_, ?_, inv.with_missedDeadline m0 hm0_mono, Or.inl rfl⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro hnm hnod
      have hmf : m0 = false := by
        cases h : m0 with
        | false => rfl
        | true =>
          exfalso; rcases hm0.mp h with h1 | h2
          · rw [hnm] at h1; cases h1
          · exact hnod h2
      exact ⟨hmf, hnod⟩
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, Bool.not_eq_true] at hdrop
    have hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst := hdrop.1.1
    have hnlb : _root_.Link.Nd.isLoopback ip.src = false := (ip6Of_not_loopback_iff env.source).mpr hdrop.1.2
    have hnmc : _root_.Link.Nd.isMulticast ip.src = false := hdrop.2
    obtain ⟨ownSl, hown_ok, hown_val, -⟩ := deps.owned_spec s.nd inv.own_len_le
    rw [hown_ok, Std.bind_ok]
    simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨res, hread_ok, hread_spec⟩ :=
      LinkLayerReceive.read_spec inv p env hstart hlt hend hsize ownSl hown_val hquiesc.2.2
    rw [hread_ok, Std.bind_ok]
    cases res with
    | none =>
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, rfl, by rw [hqat]⟩
        simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]
        exact hread_spec
      refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q', rfl, runs_single hstep_dis,
        rfl, rfl, rfl, ?_, ?_, inv.with_missedDeadline m0 hm0_mono, Or.inl rfl⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro hnm hnod
        have hmf : m0 = false := by
          cases h : m0 with
          | false => rfl
          | true =>
            exfalso; rcases hm0.mp h with h1 | h2
            · rw [hnm] at h1; cases h1
            · exact hnod h2
        exact ⟨hmf, hnod⟩
    | some rd =>
      obtain ⟨os, hrec, hslla, htlla, hmtu⟩ := hread_spec
      change _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
        (.accept (LinkNdValidate.bodyView rd.header) os) at hrec
      have hpos : s.owed_len > 0#usize := by scalar_tac
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
      obtain ⟨s_e, es_e, q_e, hexp_ok, hs_e_eq, hs_e_len, hrun_e, hsil_e, hqe_own, hqe_cache,
        hqe_routers, hqe_dest, hqe_vars, hqe_dis, hqe_clean, inv_e, hnoexp_e⟩ :=
        deps.expire_anycast_owed_spec inv
      dsimp only
      rw [hexp_ok, Std.bind_ok]
      have hs_e_now : s_e.now = s.now := by rw [hs_e_eq]
      have hs_e_up : s_e.owed_up_len.val ≤ 32 := inv_e.owed_up_len_le
      have hs_e_quiesc : TimersQuiescent s_e := by
        unfold TimersQuiescent at hquiesc ⊢; rw [hs_e_eq]; exact hquiesc
      have hident_e : _root_.Link.Nd.Host.Identifies q_e.nd.own (fun _ => false) ip.dst := by
        rw [hqe_own]; exact hident
      have hrx_e : q_e.nd.rx s_e.now.val = q.nd.rx s.now.val := by
        rw [hs_e_now]
        unfold _root_.Link.Calls.NdState.rx
        have h1 : q_e.nd.firstHopRouter s.now.val = q.nd.firstHopRouter s.now.val := by
          funext a; simp only [_root_.Link.Calls.NdState.firstHopRouter, hqe_routers, hqe_cache, hqe_dest]
        have h2 : q_e.nd.assigned = q.nd.assigned := by
          funext a; simp only [_root_.Link.Calls.NdState.assigned, hqe_own]
        have h3 : q_e.nd.tentative = q.nd.tentative := by
          funext a; simp only [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hqe_own]
        rw [h1, h2, h3]
      have hrec_e : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
          (.accept (LinkNdValidate.bodyView rd.header) os) := by
        rw [hrx_e]; exact hrec
      have hfinish_e : ∀ {s' : ArrayLink} {es_d : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State},
          Machines.Rfc.Runs (fun x => x = q_e) (_root_.Link.Calls.Step c) es_d q' →
          es_d.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
          es_d.flatMap (_root_.Link.Calls.rfc c).above = [] →
          es_d.flatMap (_root_.Link.Calls.rfc c).up = [] →
          es_d.flatMap (_root_.Link.Calls.rfc c).down = [] →
          (∀ e ∈ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s_e.now.val) →
          (∀ e ∈ es_d, IsRecvCleanEv s_e.now.val e) →
          StateInv c s' q' →
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_e ++ es_d) q' ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es_e ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
            q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
          StateInv c s' q' ∧
          ((es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∨
           ((es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).below = [] ∧
            s'.owed_len.val = 8 ∧
            ∃ (target : U128) (slla : Option (Std.Array U8 6#usize))
              (index : Usize) (own : nd.Own) (before learned : Option nd.Entry),
              nd.Nd.own_place Mem s'.nd target = ok index ∧
              index ≠ s'.nd.own_len ∧
              s'.nd.own.val[index.val]? = some own ∧
              own.state = .Assigned ∧
              nd.Nd.entry Mem s'.nd env.source = ok before ∧
              nd.ns_learn env.source slla before = ok learned ∧
              discovery.Link.replace_pending_reply Mem s' env.source learned = ok (false, s') ∧
              discovery.Link.solicited Mem s' s'.now env target slla = ok s')) := by
        intro s' es_d q' hrun_d hb_d ha_d hu_d hd_d ht_d hcl_d inv'
        refine ⟨LinkLayerState.runs_append hrun_e hrun_d,
          by rw [List.flatMap_append, flatMap_silent_above hsil_e, List.nil_append, ha_d],
          by rw [List.flatMap_append, flatMap_silent_up hsil_e, List.nil_append, hu_d],
          by rw [List.flatMap_append, flatMap_silent_down hsil_e, List.nil_append, hd_d],
          fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_e e h1).2.2.2.2) (fun h2 => hs_e_now ▸ ht_d e h2),
          fun hnm hnod => by
            obtain ⟨hnm_e, hnod_e⟩ := hqe_clean hnm hnod
            have hnoexp_q := no_expired_of_clean_noExpiredAnycast inv_e hnoexp_e hnm_e (hs_e_now.symm ▸ hnod_e)
            obtain ⟨h1, h2, -, -⟩ := runs_recv_clean_preserves hrun_d hcl_d hnm_e (hs_e_now.symm ▸ hnod_e)
              (fun a act hm => by
                have hm' := inv_e.owedNs_perm.mem_iff.mp hm
                rw [List.mem_filterMap] at hm'
                obtain ⟨nb, hnb, hfm⟩ := hm'
                by_cases hnz : nb.address = 0#u128
                · simp [hnz] at hfm
                · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
                  obtain ⟨act', hws, hax, _⟩ := hfm
                  have hsome : ∃ en, q_e.nd.cache a = some en := by
                    have hwant : nb.want_ns ≠ .Nothing := fun h => by rw [h] at hws; simp [readSolicit] at hws
                    rw [← hax]
                    exact ⟨_, LinkLayerNdCore.cache_of_live inv_e hnb hnz
                      (LinkLayerNdCore.live_of_want inv_e hnb hnz hwant)⟩
                  obtain ⟨en, hca⟩ := hsome
                  have hcompat := owedNs_reach_compat inv_e hca
                  exact ⟨fun h => by subst h; simp [hca, hcompat.1 hm],
                         fun h => by subst h; simp [hca, hcompat.2 hm]⟩)
              hnoexp_q
            exact ⟨h1, hs_e_now ▸ h2⟩,
          inv', Or.inl (by rw [List.flatMap_append, flatMap_silent_below hsil_e, List.nil_append, hb_d])⟩
      cases hhdr : rd.header with
      | RouterSolicitation =>
        dsimp only
        obtain ⟨me, hme⟩ := _root_.Link.Calls.exists_missedAt c q_e.nd s_e.now.val
        have hme_mono : q_e.nd.missedDeadline = true → me = true := fun h => hme.mpr (Or.inl h)
        have hme_or : (q_e.nd.missedDeadline || me) = me := by
          cases hqm : q_e.nd.missedDeadline <;> simp [hme_mono, *]
        have hqat_e : q_e.at s_e.now.val = q_e := state_at_eq inv_e.clock_eq
        let q' : _root_.Link.Calls.State := { q_e with nd := { q_e.nd with missedDeadline := me } }
        have hstep_rs : _root_.Link.Calls.Step c q_e (.nd b f s_e.now.val ip icmp (.accept .rs os) false) q' := by
          refine ⟨by rw [inv_e.clock_eq], inv_e.bareIp_false, hcarries, hrecog, ?_, me, hme, q_e.nd, rfl, by simp, ?_⟩
          · simp only [inv_e.ipv6_enabled, hident_e, hnlb, hnmc, and_self, ↓reduceIte]
            simpa [hhdr, LinkNdValidate.bodyView] using hrec_e
          · simp [q', hqat_e, hme_or]
        exact ⟨s_e, es_e ++ [.nd b f s_e.now.val ip icmp (.accept .rs os) false], q', rfl,
          hfinish_e (runs_single hstep_rs) rfl rfl rfl rfl
            (fun e he => by simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl)
            (fun e he => by simp only [List.mem_singleton] at he; subst he; rfl)
            (inv_e.with_missedDeadline me hme_mono)⟩
      | RouterAdvertisement hop managed other lifetime reachable_time retrans_timer =>
        dsimp only
        obtain ⟨s', es_d, q', hra_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
          router_advertised_spec deps inv_e b f ip icmp env rd hop managed other lifetime
            reachable_time retrans_timer os hs_e_up hs_e_quiesc.2.2 hcarries hrecog hident_e
            hnlb hnmc rfl hhdr hrec_e hslla hmtu
        rw [hs_e_now] at hra_ok
        rw [hra_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩
      | NeighborAdvertisement router solicited overrides target =>
        dsimp only
        have hrec_na : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
            (.accept (.na router solicited overrides (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', hadv_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
          advertised_spec deps inv_e b f ip icmp router solicited overrides target rd.tlla os hs_e_up
            hcarries hrecog hident_e hnlb hnmc hrec_na htlla
        rw [hs_e_now] at hadv_ok
        rw [hadv_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩
      | Redirect target destination =>
        dsimp only
        have hrec_rd : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
            (.accept (.redirect (ip6Of target) (ip6Of destination)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', hred_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
          redirected_spec deps inv_e b f ip icmp target destination rd.tlla os
            hcarries hrecog hident_e hnlb hnmc hrec_rd htlla
        rw [hs_e_now] at hred_ok
        rw [hred_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩
      | NeighborSolicitation target =>
        dsimp only
        have hrec_ns : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp (.accept (.ns (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        by_cases hse_lt8 : s_e.owed_len.val < 8
        · obtain ⟨s', es_d, q', hsol_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
            solicited_spec deps inv_e b f ip icmp env target rd.slla os
              (Or.inl hse_lt8) hs_e_up hs_e_quiesc
              hcarries hrecog hident_e rfl rfl hnlb hnmc hrec_ns hslla
          rw [hs_e_now] at hsol_ok
          rw [hsol_ok, Std.bind_ok]
          exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩
        · have hse_full : s_e.owed_len.val = 8 := by have := inv_e.owed_len_le; omega
          obtain ⟨idx, hidx_ok, hidx_le, hidx_ne, hidx_lt⟩ :=
            deps.own_place_spec s_e.nd target inv_e.own_len_le
          by_cases hass : ∃ o, idx ≠ s_e.nd.own_len ∧ s_e.nd.own.val[idx.val]? = some o ∧ o.state = .Assigned
          · obtain ⟨o, hidx_ne_len, ho, host⟩ := hass
            obtain ⟨before, hbefore, -⟩ := LinkLayerNdCore.entry_spec s_e.nd env.source
            obtain ⟨learned, hlearned, -⟩ := ns_learn_ok env.source rd.slla before
            obtain ⟨admitted, initial, hrep, hrep_f, -⟩ :=
              LinkLayerNdCore.replace_pending_reply_spec s_e env.source learned inv_e.owed_start_lt hse_full
            cases hadm : admitted with
            | true =>
              rw [hadm] at hrep
              have hadmission : s_e.owed_len.val < 8 ∨
                  s_e.owed_len.val = 8 ∧ ∀ (before' learned' : Option nd.Entry),
                    nd.Nd.entry Mem s_e.nd env.source = ok before' →
                    nd.ns_learn env.source rd.slla before' = ok learned' →
                    ∃ init, discovery.Link.replace_pending_reply Mem s_e env.source learned' = ok (true, init) := by
                refine Or.inr ⟨hse_full, fun b' l' hb' hl' => ?_⟩
                rw [hbefore, ok.injEq] at hb'; subst hb'
                rw [hlearned, ok.injEq] at hl'; subst hl'
                exact ⟨initial, hrep⟩
              obtain ⟨s', es_d, q', hsol_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
                solicited_spec deps inv_e b f ip icmp env target rd.slla os
                  hadmission hs_e_up hs_e_quiesc
                  hcarries hrecog hident_e rfl rfl hnlb hnmc hrec_ns hslla
              rw [hs_e_now] at hsol_ok
              rw [hsol_ok, Std.bind_ok]
              exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩
            | false =>
              have hinit_eq : initial = s_e := hrep_f hadm
              rw [hadm, hinit_eq] at hrep
              have hsol_ref : discovery.Link.solicited Mem s_e s_e.now env target rd.slla = ok s_e :=
                solicited_full_refused env target rd.slla idx o before learned
                  hidx_ok hidx_ne_len ho host hse_full hbefore hlearned hrep
              have hsol_ref' : discovery.Link.solicited Mem s_e s.now env target rd.slla = ok s_e :=
                hs_e_now ▸ hsol_ref
              rw [hsol_ref', Std.bind_ok]
              exact ⟨s_e, es_e, q_e, rfl, hrun_e,
                flatMap_silent_above hsil_e, flatMap_silent_up hsil_e, flatMap_silent_down hsil_e,
                fun e he => (hsil_e e he).2.2.2.2, hqe_clean, inv_e,
                Or.inr ⟨flatMap_silent_below hsil_e, hse_full, target, rd.slla, idx, o, before, learned,
                  hidx_ok, hidx_ne_len, ho, host, hbefore, hlearned, hrep, hsol_ref⟩⟩
          · have hnot_ass : ∀ o, idx ≠ s_e.nd.own_len → s_e.nd.own.val[idx.val]? = some o → o.state ≠ .Assigned :=
              fun o h1 h2 h3 => hass ⟨o, h1, h2, h3⟩
            obtain ⟨s', es_d, q', hsol_ok, hrun, hbel, hab, hup, hdn, htm, hcl, -, inv'⟩ :=
              solicited_non_assigned_spec inv_e b f ip icmp env target rd.slla os idx
                hidx_ok hidx_le (fun j hj o ho ha => hidx_ne j hj (by simp [ho, ha]))
                hidx_lt hnot_ass hs_e_up hcarries hrecog hident_e rfl hnlb hnmc hrec_ns
            rw [hs_e_now] at hsol_ok
            rw [hsol_ok, Std.bind_ok]
            exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl inv'⟩

/-- Bridge for `LinkLayerTop.TopDeps.arrive_dispatch_spec` with exact refused-control readback. -/
theorem arrive_dispatch_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)) :
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      StateInv c s' q' ∧
      s'.now.val = max s.now.val now.val ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) ∧
      ((es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = (match a with | .Up x => [readToIp x] | _ => [])) ∨
       (a = .Done ∧ RefusedControlAdmission s s' now ∧
        (_root_.Link.Calls.rfc c).controlOnly [] (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
        es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = [])) := by
  let b : _root_.Link.Bytes := below.bytes.val.map _root_.Link.ofWire
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s with
    | mk medium _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hm := inv.medium; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep_tick : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hnow_le, m_tick, hm_tick, rfl⟩
  have hrun_tick : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep_tick
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hnow_le).with_missedDeadline m_tick (fun h => hm_tick.mpr (Or.inl h))
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 (max s.now.val now.val) := by
    intro hcl
    have hnm1 : q1.nd.missedDeadline = false := missedAt_false hm_tick hcl.1 (hnow1_val.symm ▸ hcl.2.1)
    have := cleanAt_of_not_overdue inv1 hnm1 (by change ¬ q.nd.Overdue c now1.val; rw [hnow1_val]; exact hcl.2.1)
    simpa only [s1, hnow1_val] using this
  -- Unfold arrive through medium check and advance
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode below.bytes
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 frame.destination s1.address
            if b1 && b2 then ok (.Done, s1)
            else match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
                  below.bytes { start := span.start, «end» := span.end }
                Link.client Mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    have hmed : s.medium = .Ethernet := inv.medium
    simp only [hmed, Std.bind_tc_ok, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, s1, now1]; rfl
  rw [harrive_unfold]
  obtain ⟨dec_out, hdec, hreceives⟩ := LinkRfc.eth_receives_rfc below.bytes
  rw [hdec, Std.bind_ok]
  -- Helper: any run of ARP events (`below = [.frame b]` where `f.payload = .typed etherTypeArp _`) contains no `.nd` event!
  have hno_nd_of_arp : ∀ (f : _root_.Link.Eth.Frame) (d_arp : _root_.Link.Bytes)
      (hrec : _root_.Link.Eth.Receives b (.ok f))
      (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp d_arp)
      (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
      ∀ e ∈ xs, ∀ b' f' t' ip icmp out d, e ≠ .nd b' f' t' ip icmp out d := by
    intro f d_arp hrec hpay qa qb xs hr hbel e he b' f' t' ip icmp out d hnd
    subst hnd
    have hb_eq : b' = b := by
      have hm : _root_.Link.Calls.Below.frame b' ∈ xs.flatMap (_root_.Link.Calls.rfc c).below :=
        List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
      rw [hbel, List.mem_singleton] at hm; cases hm; rfl
    subst hb_eq
    have hstep_mem : ∀ {S E : Type} {Step : S → E → S → Prop} {x0 xf : S} {l : List E} {ev : E},
        Machines.Rfc.Runs (fun x => x = x0) Step l xf → ev ∈ l → ∃ s_a s_b, Step s_a ev s_b := by
      intro S E Step x0 xf l ev hrun hm
      induction hrun with
      | nil _ => cases hm
      | snoc _ hst ih =>
        rcases List.mem_append.mp hm with h1 | h2
        · exact ih h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
    obtain ⟨sa, sb, hst_nd⟩ := hstep_mem hr he
    have hcar : _root_.Link.Calls.CarriesNd b f' ip icmp := hst_nd.2.2.1
    have hrec' : _root_.Link.Eth.Receives b (.ok f') := hcar.1
    have hf_eq := eth_receives_ok_det hrec hrec'
    subst hf_eq
    obtain ⟨_, _, d6, hf6, _, _⟩ := hcar
    rw [hpay] at hf6; cases hf6
  cases dec_out with
  | Err err =>
    dsimp only at hreceives ⊢
    let err' : _root_.Link.Eth.Error := match err with
      | .TooShort => .tooShort | .TooLong => .tooLong | .UndefinedLengthType => .undefinedLengthType
      | .LengthMismatch => .lengthMismatch | .ReservedVid => .reservedVid
    have hstep_bad : _root_.Link.Calls.Step c q1 (.station (.bad b err')) q1 := by
      cases err <;> exact ⟨q1.arp, q1.nd.missedDeadline, ⟨hreceives, rfl⟩, rfl, by cases q1; rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
    refine ⟨.Done, s1, [.tick now1.val, .station (.bad b err')], q1, rfl, Or.inl rfl,
      .snoc hrun_tick hstep_bad, rfl, rfl,
      fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
      inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
  | Ok frame =>
    dsimp only at hreceives ⊢
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination, src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    by_cases htagged : frame.tag.isSome = true
    · -- A tagged frame: not this station's (RFC 894, RFC 826, RFC 2464 section 3)
      simp only [core.option.Option.is_some, htagged, ↓reduceIte]
      have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
        LinkLayerEthArrive.tagged_ip_step inv1 hrec_f (by intro h; simp [f] at h; simp [h] at htagged)
      exact ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
        .snoc hrun_tick hstep_ip, rfl, rfl,
        fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
        inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
    have hftag : f.tag = none := by cases h : frame.tag <;> simp_all [f]
    simp only [core.option.Option.is_some, htagged, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cast, hcast_ok, hcast_eq, hbr_iff, hmc_iff, huni_iff⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
    rw [hcast_ok, Std.bind_ok]
    have hb1 : ∀ x : fictionet_interface_packets.LinkCast,
        (match x with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false) = ok (!isGroupCast x) := fun x => by cases x <;> rfl
    rw [hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok]
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hnot_grp := huni_iff.mp hcast_uni
      have hnrecog : ¬ c.station.recog.Recognizes f.dst := fun hrec => by
        rcases (recognizes_iff_of_stateInv inv1 frame.destination).mp hrec with hg | heq
        · rw [hnot_grp] at hg; cases hg
        · exact hdrop_uni.2 heq
      cases harpf : _root_.Link.Arp.ofFrame f with
      | none =>
        have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
          ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_unrecognized hnrecog, rfl⟩,
            rfl, by cases q1; rfl, fun _ _ _ h => by cases h; exact ⟨fun ⟨h1, _⟩ => hnrecog h1, Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ip, rfl, rfl,
          fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
          inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
      | some x =>
        have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
          ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inl hnrecog, rfl⟩,
            rfl, by cases q1; rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ign, rfl, rfl,
          fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
          inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false => right; by_contra hne; apply hdrop_uni; simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        have hf_llc : f.payload = .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by simp [f, hpl]
        cases harpf : _root_.Link.Arp.ofFrame f with
        | none =>
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_llc_none hf_llc, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by
                cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_llc] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
        | some x =>
          have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩,
              rfl, by cases q1; rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ign, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
      | Typed kind span =>
        dsimp only
        obtain ⟨hb1_le, hb2_le⟩ := eth_decode_typed_bounds below.bytes hdec hpl
        obtain ⟨sub, hsub_ok, hsub_val⟩ := eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
        rw [hsub_ok, Std.bind_ok]
        have hf_typed : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by simp [f, hpl, hsub_val]
        unfold Link.client
        obtain ⟨own, hown_ok, hown_iff⟩ := sent_here_spec s1 frame.source kind cast
        rw [hown_ok, Std.bind_ok]
        by_cases hown_t : own = true
        · have hsent := hown_iff.mp hown_t
          subst hown_t
          simp only [↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hsent.2.1, ipv4_val]
          have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
            (ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mpr hsent
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline,
              ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v4]; decide,
               handsUp_own hownf, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by
                cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_v4] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
          exact ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
        have hsent : ¬ (cast = .Multicast ∧ kind = IPV4 ∧ frame.source.val = s1.address.val) :=
          fun h => hown_t (hown_iff.mpr h)
        simp only [Bool.not_eq_true] at hown_t
        subst hown_t
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnown : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f :=
          fun h => hsent ((ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mp h)
        obtain ⟨o_in, ho_in, ho4, ho6, ho_none⟩ := input_of_spec kind cast sub
        rw [ho_in, Std.bind_ok]
        by_cases hk4 : kind = IPV4
        · rw [ho4 hk4]
          have hne6 : kind ≠ IPV6 := fun h => by have := hk4.symm.trans h; simp [IPV4, IPV6] at this
          simp only [hne6, ↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk4, ipv4_val]
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv4 sub cast))))) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline,
              ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v4]; decide,
               handsUp_typed_ipv4 hrecog hftag hnown hf_v4 hcast_eq, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by
                cases h; refine ⟨(fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_v4] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
          refine ⟨.Up (.Packet (.Ipv4 sub cast)), s1,
            [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv4 sub cast))))], q1,
            rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hk6 : kind = IPV6
          · rw [ho6 hk6]; simp only [hk6, ↓reduceIte]
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk6, ipv6_val]
            obtain ⟨env_opt, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec sub
            unfold discovery.Link.discovery
            rw [henv_ok, Std.bind_ok]
            cases env_opt with
            | none =>
              simp only [Std.bind_ok]
              have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                cases hcg : cast with
                | Unicast => exact (huni_iff.mp hcg).symm
                | Multicast => exact (hmc_iff.mp hcg).2.symm
                | Broadcast => show true = _root_.Link.Eth.isGroup (macOf frame.destination); rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 :=
                ⟨q1.arp, q1.nd.missedDeadline,
                  ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_v6]; decide,
                   handsUp_typed_ipv6 hrecog hftag hf_v6 hgrp_eq, rfl⟩,
                  rfl, by cases q1; rfl, fun _ _ _ h => by
                    cases h; exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_ok hnd, Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
              refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))), s1,
                [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))], q1,
                rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl,
                fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
                inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
            | some env =>
              obtain ⟨hstart, hlt, hend, -, hsize, hmatch, hkind⟩ := henv_spec
              have hcarries :
                  let ip : _root_.Link.Nd.IpFields :=
                    { src := ip6Of env.source, dst := ip6Of env.destination,
                      hopLimit := env.hop_limit.val,
                      extensionHeaders := LinkLayerReceive.wireSlice sub 40 env.start.val,
                      securityOverhead := 0, checksumDestination := none }
                  let icmp := LinkLayerReceive.wireSlice sub env.start.val env.end.val
                  _root_.Link.Calls.CarriesNd b f ip icmp :=
                ⟨hrec_f, hftag, sub.val.map _root_.Link.ofWire, hf_v6, hmatch, hkind⟩
              have hctrl_nd : (_root_.Link.Calls.rfc c).controlOnly [] (.frame b) :=
                Or.inr ⟨f, _, _, hcarries⟩
              -- Step 1: `if now1 ≥ s1.due then timers s1 now1 else ok s1`
              have hstep_tim : ∃ st es_t qt,
                  (if now1 ≥ s1.due then discovery.Link.timers Mem s1 now1 else ok s1) = ok st ∧
                  st.now = now1 ∧
                  Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_t qt ∧
                  (∀ e ∈ es_t, LinkLayerNdRecv.SilentAt c now1.val e) ∧
                  StateInv c st qt ∧
                  TimersQuiescent st := by
                by_cases hdue1 : now1 ≥ s1.due
                · have hdue_v : s1.due.val ≤ s1.now.val := by scalar_tac
                  obtain ⟨st, es_t, qt, htim, hrun_t, hsil_t, hst_now, _, _, _, _, _, _, _, _, inv_t, hq_t, _, _⟩ :=
                    timers_quiescent_full inv1 hdue_v
                  exact ⟨st, es_t, qt, by rw [ite_eq_left hdue1]; exact htim, hst_now,
                    hrun_t, hsil_t, inv_t, hq_t⟩
                · have hlt_due : s1.now.val < s1.due.val := by scalar_tac
                  exact ⟨s1, [], q1, by rw [ite_eq_right hdue1], rfl,
                    .nil rfl, by simp, inv1, timersQuiescent_of_lt_due inv1 hlt_due⟩
              obtain ⟨st, es_t, qt, htim_ok, hst_now, hrun_t, hsil_t, inv_t, hq_t⟩ := hstep_tim
              have htim_ok' : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok st := htim_ok
              dsimp only
              rw [htim_ok', Std.bind_ok]
              by_cases hst_lt8 : st.owed_len.val < 8
              · obtain ⟨s_out, es_d, q_out, hdisp, hrun_d, hbel_d, hab_d, hup_d, hdn_d, htm_d, hcl_d, -, inv_out⟩ :=
                  LinkLayerNdRecv.discovery_read_dispatch_spec (ndRecvDeps c) inv_t b f sub env
                    hstart hlt hend hsize (fun _ => hst_lt8) inv_t.owed_up_len_le hq_t hcarries hrecog
                have hdisp' := hst_now ▸ hdisp
                have htm_all : ∀ e ∈ es_t ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some now1.val :=
                  fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_t e h1).2.2.2.2) (fun h2 => hst_now ▸ htm_d e h2)
                have hs_out_now : s_out.now.val = max s.now.val now.val := by
                  rw [← inv_out.clock_eq, runs_clock_const (LinkLayerState.runs_append hrun_t hrun_d) htm_all rfl, hnow1_val]
                have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.tick now1.val] ++ (es_t ++ es_d)) q_out :=
                  LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_t hrun_d)
                refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out, ?_, Or.inl rfl,
                  hrun_all,
                  by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl,
                  by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl,
                  fun e he => by
                    rcases List.mem_append.mp he with h1 | h2
                    · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                    · exact hnow1_val ▸ htm_all e h2,
                  inv_out, hs_out_now, ?_,
                  Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩⟩
                · exact (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
                · intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm1, hnod1⟩ := runs_silent_preserves_not_overdue hrun_t hsil_t hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                  obtain ⟨hnm2, hnod2⟩ := hcl_d hnm1 (hst_now.symm ▸ hnod1)
                  have := cleanAt_of_not_overdue inv_out hnm2 (by rw [hs_out_now, ← hnow1_val, ← hst_now]; exact hnod2)
                  rwa [hs_out_now] at this
              · have hst_full : st.owed_len.val = 8 := by have := inv_t.owed_len_le; omega
                obtain ⟨s_out, es_d, q_out, hdisp, hrun_d, hab_d, hup_d, hdn_d, htm_d, hcl_d, inv_out, hbel_or⟩ :=
                  discovery_full_dispatch_spec inv_t b f sub env hstart hlt hend hsize hst_full hq_t hcarries hrecog
                have hdisp' := hst_now ▸ hdisp
                have htm_all : ∀ e ∈ es_t ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some now1.val :=
                  fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_t e h1).2.2.2.2) (fun h2 => hst_now ▸ htm_d e h2)
                have hs_out_now : s_out.now.val = max s.now.val now.val := by
                  rw [← inv_out.clock_eq, runs_clock_const (LinkLayerState.runs_append hrun_t hrun_d) htm_all rfl, hnow1_val]
                have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.tick now1.val] ++ (es_t ++ es_d)) q_out :=
                  LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_t hrun_d)
                have hcl_out : CleanAt c s q (max s.now.val now.val) → CleanAt c s_out q_out (max s.now.val now.val) := by
                  intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm1, hnod1⟩ := runs_silent_preserves_not_overdue hrun_t hsil_t hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                  obtain ⟨hnm2, hnod2⟩ := hcl_d hnm1 (hst_now.symm ▸ hnod1)
                  have := cleanAt_of_not_overdue inv_out hnm2 (by rw [hs_out_now, ← hnow1_val, ← hst_now]; exact hnod2)
                  rwa [hs_out_now] at this
                rcases hbel_or with hbel_d | ⟨hbel_nil, hs'_full, target, slla, idx, own_e, before, learned,
                    hidx, hne, ho, host, hbef, hlrn, hrep, hsol⟩
                · refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out, ?_, Or.inl rfl,
                    hrun_all,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm_all e h2,
                    inv_out, hs_out_now, hcl_out,
                    Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_d]; rfl,
                      by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩⟩
                  exact (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
                · have href_ns : RefusedControlAdmission s s_out now :=
                    ⟨hs'_full,
                     Or.inl ⟨env, target, slla, idx, own_e, before, learned,
                       hidx, hne, ho, host, hbef, hlrn, hrep, hsol⟩,
                     fun _ _ ht hpr hready_br => owes_of_prepare_prefix_ready inv now ht hpr hready_br⟩
                  refine ⟨.Done, s_out, [.tick now1.val] ++ (es_t ++ es_d), q_out, ?_, Or.inl rfl,
                    hrun_all,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_t, hab_d]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_t, hdn_d]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm_all e h2,
                    inv_out, hs_out_now, hcl_out,
                    Or.inr ⟨rfl, href_ns, hctrl_nd,
                      by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_t, hbel_nil]; rfl,
                      by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_t, hup_d]; rfl⟩⟩
                  exact (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                    fun h => by rw [h, bind_tc_ok]) hdisp'
          · rw [ho_none hk4 hk6]
            by_cases hkarp : kind = ARP
            · simp only [hkarp, ↓reduceIte]
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec inv1 b f sub hrec_f hrecog hftag hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩
              · rw [harpf_eq]
                obtain ⟨s2, es_pr, q2, hpr_ok, hrun_pr, hsil_pr, hs2_now, -, -, -, -, inv2⟩ :=
                  LinkLayerNdCore.prune_owed_spec inv1
                have hbel_pr := flatMap_silent_below hsil_pr
                have hab_pr := flatMap_silent_above hsil_pr
                have hup_pr := flatMap_silent_up hsil_pr
                have hdn_pr := flatMap_silent_down hsil_pr
                have htm_pr : ∀ e ∈ es_pr, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some s1.now.val := fun e he => (hsil_pr e he).2.2.2.2
                have hcl_pr : CleanAt c s1 q1 s1.now.val → CleanAt c s2 q2 s1.now.val := fun hclean => by
                  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_pr hsil_pr hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv1)
                  exact hs2_now ▸ cleanAt_of_not_overdue inv2 hnm' (hs2_now.symm ▸ hnod')
                rw [hpr_ok, Std.bind_ok]
                by_cases hfull2 : s2.owed_len = 8#usize
                · rw [ite_eq_left hfull2, Std.bind_ok]
                  have hfull2_v : s2.owed_len.val = 8 := by rw [hfull2]; rfl
                  have href_arp : RefusedControlAdmission s s2 now :=
                    ⟨hfull2_v, Or.inr hpr_ok,
                     fun _ _ ht hpr hready_br => owes_of_prepare_prefix_ready inv now ht hpr hready_br⟩
                  have hctrl_arp : (_root_.Link.Calls.rfc c).controlOnly [] (.frame b) :=
                    Or.inl ⟨f, hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_arp]⟩
                  refine ⟨.Done, s2, [.tick now1.val] ++ es_pr, q2, rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick hrun_pr,
                    by rw [List.flatMap_append, hab_pr]; rfl,
                    by rw [List.flatMap_append, hdn_pr]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm_pr e h2,
                    inv2, by rw [hs2_now]; exact hnow1_val,
                    fun hclean => hnow1_val ▸ hcl_pr (hnow1_val.symm ▸ hclean1 hclean),
                    Or.inr ⟨rfl, href_arp, hctrl_arp,
                      by rw [List.flatMap_append, hbel_pr]; rfl,
                      by rw [List.flatMap_append, hup_pr]; rfl⟩⟩
                · rw [ite_eq_right hfull2]
                  have hlt8 : s2.owed_len.val < 8 := by
                    have := inv2.owed_len_le
                    have : s2.owed_len.val ≠ 8 := fun h => hfull2 (UScalar.eq_of_val_eq h)
                    omega
                  obtain ⟨s', es_a, q', harp_ok, hrun_a, hbel_a, hab_a, hup_a, hdn_a, htm_a, inv'⟩ :=
                    LinkLayerArp.arp_spec inv2 b f sub hrec_f hrecog hftag hf_arp hlt8
                  rw [hs2_now] at harp_ok
                  rw [harp_ok, Std.bind_ok]
                  have hno_nd_a := hno_nd_of_arp f _ hrec_f hf_arp q2 q' es_a hrun_a hbel_a
                  have hs'_now : s'.now.val = max s.now.val now.val := by
                    rw [← inv'.clock_eq, runs_clock_const hrun_a (by simpa [hs2_now] using htm_a) (by rw [inv2.clock_eq, hs2_now]), hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ (es_pr ++ es_a), q', rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_pr hrun_a),
                    by rw [List.flatMap_append, List.flatMap_append, hab_pr, hab_a]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, hdn_pr, hdn_a]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · rcases List.mem_append.mp h2 with hp | ha
                        · exact hnow1_val ▸ htm_pr e hp
                        · exact hnow1_val ▸ (by simpa [hs2_now] using htm_a e ha),
                    inv', hs'_now, ?_,
                    Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, hbel_pr, hbel_a]; rfl,
                      by rw [List.flatMap_append, List.flatMap_append, hup_pr, hup_a]; rfl⟩⟩
                  intro hclean
                  have hcl2 := hcl_pr (hnow1_val.symm ▸ hclean1 hclean)
                  obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun_a hab_a hup_a hdn_a
                    (by simpa [hs2_now] using htm_a) hno_nd_a hcl2.1 hcl2.2.1 (owedNsMatched_of_stateInv inv2)
                  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                  rwa [hs'_now] at this
              · rw [harpf_ok, Std.bind_ok]
                have hno_nd_2 := hno_nd_of_arp f _ hrec_f hf_arp q1 q' es2 hrun2 hbel2
                have hs'_now : s'.now.val = max s.now.val now.val := by
                  rw [← inv'.clock_eq, runs_clock_const hrun2 htm2 rfl, hnow1_val]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  LinkLayerState.runs_append hrun_tick hrun2,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  fun e he => by
                    rcases List.mem_append.mp he with h1 | h2
                    · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                    · exact hnow1_val ▸ htm2 e h2,
                  inv', hs'_now, ?_,
                  Or.inl ⟨by rw [List.flatMap_append, hbel2]; rfl, by rw [List.flatMap_append, hup2]; rfl⟩⟩
                intro hclean
                have hcl1 := hclean1 hclean
                obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun2 hab2 hup2 hdn2 htm2 hno_nd_2
                  hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                rwa [hs'_now] at this
            · simp only [hkarp, ↓reduceIte]
              have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h => hk4 (UScalar.eq_of_val_eq (by rw [h, ipv4_val]))
              have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h => hk6 (UScalar.eq_of_val_eq (by rw [h, ipv6_val]))
              have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h => hkarp (UScalar.eq_of_val_eq (by rw [h, arp_val]))
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
                ⟨q1.arp, q1.nd.missedDeadline,
                  ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag, hf_typed, hnearp_v],
                   handsUp_typed_other hf_typed hne4_v hne6_v, rfl⟩,
                  rfl, by cases q1; rfl, fun _ _ _ h => by
                    cases h; refine ⟨fun ⟨_, ⟨_, _, _, _, d, hfd, _⟩⟩ => by rw [hf_typed] at hfd; exact hne6_v (_root_.Link.Eth.Payload.typed.inj hfd).1, Or.inl inv1.ipv6_enabled⟩, Or.inr inv1.bareIp_false⟩
              refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
                .snoc hrun_tick hstep_ip, rfl, rfl,
                fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
                inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩

#print axioms prepare_prefix_spec
#print axioms owes_of_prepare_prefix_ready
#print axioms prepare_none_of_prefix_readback
#print axioms arrive_dispatch_top_spec

end LinkLayerNdBridge
