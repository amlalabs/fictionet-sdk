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

This file: `prepare_prefix_spec`, `owes_of_prepare_prefix_ready`, `reclaim_unready_owed_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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
      simp only [ho, Std.bind_ok, bind_tc_ok, hfl, hi1, hi2, hi3]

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
any ready owed frame (`ready_owed_offset < owed_len` or a ready `.Arp` / `.Known` `.Nd` entry in
`s_p.owed`), or any ready due ND frame (`nd_ready_len > 0`), or any ready due ARP request
(`request_header = some`), `Machines.Calls.OwesPrepare linkTakes s now` holds. -/
theorem owes_of_prepare_prefix_ready {c : _root_.Link.Calls.Config}
    {s s_t s_p : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (ht : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t)
    (hpr : let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now };
      (if s_t.owed_len > 0#usize then discovery.Link.prune_owed Mem s_t s1.now else ok s_t) = ok s_p)
    (hready_branch :
      (∃ ready, discovery.Link.ready_owed_offset Mem s_p = ok ready ∧ ready.val < s_p.owed_len.val) ∨
      (∃ o ∈ ringElems s_p.owed.val s_p.owed_start.val s_p.owed_len.val 8,
        match o with | .Arp _ => true | .Nd out => out.target_link = .Known) ∨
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
  obtain ⟨ready, ready_owed_offset_post⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s_p' inv_p.owed_start_lt inv_p.owed_len_le
  have hready := ready_owed_offset_post.off_run
  have hready_le := ready_owed_offset_post.le
  have hall_res := ready_owed_offset_post.ready_all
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

/-- What `reclaim_unready_owed_spec` gives about `admitted`, `s'`, `es`, `q'`. -/
structure ReclaimUnreadyOwedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (admitted : Bool) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.reclaim_unready_owed Mem s s.now = ok (admitted, s')
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, LinkLayerNdRecv.SilentAt c s.now.val e)
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  subset : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8))
  inv : StateInv c s' q'
  admitted_true : (admitted = true → s'.owed_len.val < 8)
  admitted_false : (admitted = false →
      s' = s ∧ es = [] ∧ q' = q ∧ s.owed_len.val = 8 ∧
      ((∃ ready, discovery.Link.ready_owed_offset Mem s = ok ready ∧ ready.val < s.owed_len.val) ∨
       (∃ len : Usize, s.now ≥ s.due ∧ discovery.Link.nd_ready_len Mem s s.now = ok len ∧ 0 < len.val)))

/-- Spec for `discovery.Link.reclaim_unready_owed`: either room is already available (`owed_len < 8`),
or the queue is full and `prepare` owes a ready owed frame or due ND frame (`admitted = false`, state
unchanged), or all 8 queued items are unresolved unicast NAs and `pop_owed 0` reclaims the oldest
slot via `.dropUnresolvedNa` (valid because 7 unresolved NAs remain), returning `(true, s')` with
`s'.owed_len = 7 < 8` and `StateInv c s' q'`. -/
theorem reclaim_unready_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ admitted s' es q', ReclaimUnreadyOwedSpecPost c s q admitted s' es q' := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  by_cases hlt : s.owed_len < 8#usize
  · refine ⟨true, s, [], q,
      { run := ?_, runs := .nil rfl, silent := by simp, frame := rfl,
        subset := fun _ h => h, inv := inv,
        admitted_true := (fun _ => hlt),
        admitted_false := (fun h => by cases h) }⟩
    unfold discovery.Link.reclaim_unready_owed
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
    rw [ite_eq_left hlt]
  · have hfull : s.owed_len.val = 8 := by
      have := inv.owed_len_le
      have : ¬ (s.owed_len.val < 8) := hlt
      omega
    obtain ⟨ready, hready, hready_le, hall_res, -⟩ :=
      LinkLayerProgress.ready_owed_offset_spec s inv.owed_start_lt inv.owed_len_le
    by_cases hr_lt : ready < s.owed_len
    · refine ⟨false, s, [], q,
        { run := ?_, runs := .nil rfl, silent := by simp, frame := rfl,
          subset := fun _ h => h, inv := inv,
          admitted_true := (fun h => by cases h),
          admitted_false := (fun _ => ⟨rfl, rfl, rfl, hfull, Or.inl ⟨ready, hready, hr_lt⟩⟩) }⟩
      unfold discovery.Link.reclaim_unready_owed
      simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
      rw [ite_eq_right hlt]
      rw [hready, Std.bind_ok]
      rw [ite_eq_left hr_lt]
    · have hready_eq : ready.val = 8 := by
        have : ¬ (ready.val < s.owed_len.val) := hr_lt
        omega
      have hpop_reclaim :
          ∃ s' es q',
            (do let (_, self1) ← Link.pop_owed Mem s 0#usize; ok (true, self1)) = ok (true, s') ∧
            Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
            (∀ e ∈ es, LinkLayerNdRecv.SilentAt c s.now.val e) ∧
            s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
            (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
              out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) ∧
            StateInv c s' q' ∧ s'.owed_len.val < 8 := by
        obtain ⟨out0, hout0, htl0⟩ := hall_res 0 (by omega)
        have hmem0 : Owed.Nd out0 ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
          List.mem_of_getElem? hout0
        have hpend0 : ∃ x ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8,
            pendingFor out0.destination x = true :=
          ⟨Owed.Nd out0, hmem0, by simp [pendingFor, htl0, isResolve]⟩
        have hge2 : 2 ≤ unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
          have hlen_ring : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = 8 := by
            simp [ringElems, hfull]
          have hge_all : ∀ k ≤ 8,
              k ≤ unresolvedCount ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k) := by
            intro k hk
            induction k with
            | zero => simp [unresolvedCount]
            | succ k ih =>
              obtain ⟨outk, houtk, htlk⟩ := hall_res k (by omega)
              have htk : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (k + 1) =
                  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k ++ [Owed.Nd outk] := by
                rw [List.take_add_one, houtk]; simp
              rw [htk, unresolvedCount_append]
              have h1 : unresolvedCount [Owed.Nd outk] = 1 := by simp [unresolvedCount, htlk, isResolve]
              have := ih (by omega); omega
          have h8 := hge_all 8 (le_refl _)
          rw [List.take_of_length_le (by omega)] at h8; omega
        obtain ⟨s', sol, q', hdrop, hs'_eq, hs'_len, -, hstep, hsil, inv'⟩ :=
          LinkLayerNdCore.drop_oldest_unresolved_spec inv out0.destination hpend0 hge2
        have h0_val : (0#usize).val = 0 := rfl
        obtain ⟨item0, s_pop, hpop, -, -, -, -, hpop_ring⟩ :=
          LinkLayerArp.pop_owed_spec s 0#usize inv.owed_start_lt inv.owed_len_le (by omega)
        have hpop_eq : s_pop = s' := by
          have hdrop_u := hdrop
          unfold discovery.Link.drop_oldest_unresolved at hdrop_u
          simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8] at hdrop_u
          rw [discovery.Link.drop_oldest_unresolved_loop.eq_1] at hdrop_u
          have h0lt : 0#usize < s.owed_len := by change (0 : Nat) < s.owed_len.val; omega
          rw [ite_eq_left h0lt] at hdrop_u
          obtain ⟨idx0, hidx0, hidx0v⟩ := ring_at_spec s.owed_start 0#usize 8#usize inv.owed_start_lt (by decide) (by decide)
          have hidx0_eq : idx0.val = (s.owed_start.val + 0) % 8 := by simpa using hidx0v
          have hget0 : s.owed.val[idx0.val]? = some (Owed.Nd out0) := by
            have hlt8 : (s.owed_start.val + 0) % 8 < s.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
            simp only [ringElems, List.getElem?_map, List.getElem?_range (by omega : 0 < s.owed_len.val),
              Option.map_some, List.getD_eq_getElem _ _ hlt8, Option.some.injEq] at hout0
            rw [List.getElem?_eq_getElem (by rw [hidx0_eq]; exact hlt8)]
            congr 1; simpa [hidx0_eq] using hout0
          have hindex0 : Slice.index_usize s.owed.to_slice idx0 = ok (Owed.Nd out0) := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hget0]
          simp only [hidx0, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hindex0, htl0,
            beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte, hpop, uncurry_apply_pair, ok.injEq] at hdrop_u
          exact hdrop_u
        subst hpop_eq
        refine ⟨s_pop, [.dropUnresolvedNa s.now.val sol], q', ?_, runs_single hstep, ?_,
          hs'_eq, ?_, inv', by omega⟩
        · rw [hpop, Std.bind_ok]; rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact hsil
        · intro out hout
          rw [list_mem_owedNds_iff, hpop_ring] at hout
          rw [list_mem_owedNds_iff]
          simpa [h0_val] using List.mem_of_mem_drop hout
      by_cases hdue : s.now ≥ s.due
      · obtain ⟨len, _, _, _, _, _, _, _, _, hlen_ok, -⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
        by_cases hpos : len > 0#usize
        · refine ⟨false, s, [], q,
            { run := ?_, runs := .nil rfl, silent := by simp, frame := rfl,
              subset := fun _ h => h, inv := inv,
              admitted_true := (fun h => by cases h),
              admitted_false := (fun _ => ⟨rfl, rfl, rfl, hfull, Or.inr ⟨len, hdue, hlen_ok, hpos⟩⟩) }⟩
          unfold discovery.Link.reclaim_unready_owed
          simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
          rw [ite_eq_right hlt]
          rw [hready, Std.bind_ok]
          rw [ite_eq_right hr_lt]
          rw [ite_eq_left hdue]
          rw [hlen_ok, Std.bind_ok]
          rw [ite_eq_left hpos]
        · obtain ⟨s', es, q', hpop_ok, hrun, hsil, hs'_eq, hsub, inv', hs'_lt⟩ := hpop_reclaim
          refine ⟨true, s', es, q',
            { run := ?_, runs := hrun, silent := hsil, frame := hs'_eq,
              subset := hsub, inv := inv',
              admitted_true := (fun _ => hs'_lt),
              admitted_false := (fun h => by cases h) }⟩
          unfold discovery.Link.reclaim_unready_owed
          simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
          rw [ite_eq_right hlt]
          rw [hready, Std.bind_ok]
          rw [ite_eq_right hr_lt]
          rw [ite_eq_left hdue]
          rw [hlen_ok, Std.bind_ok]
          rw [ite_eq_right hpos]
          exact hpop_ok
      · obtain ⟨s', es, q', hpop_ok, hrun, hsil, hs'_eq, hsub, inv', hs'_lt⟩ := hpop_reclaim
        refine ⟨true, s', es, q',
          { run := ?_, runs := hrun, silent := hsil, frame := hs'_eq,
            subset := hsub, inv := inv',
            admitted_true := (fun _ => hs'_lt),
            admitted_false := (fun h => by cases h) }⟩
        unfold discovery.Link.reclaim_unready_owed
        simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
        rw [ite_eq_right hlt]
        rw [hready, Std.bind_ok]
        rw [ite_eq_right hr_lt]
        rw [ite_eq_right hdue]
        exact hpop_ok

/-- Accepting a Neighbor Solicitation depends on the receiver's own-address table, not on
its neighbor cache or first-hop router view. -/
theorem receives_ns_of_own_eq {q1 q2 : _root_.Link.Calls.State} {t1 t2 : Nat}
    {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    (hown : q2.nd.own = q1.nd.own)
    (hrec : _root_.Link.Nd.Receives (q1.nd.rx t1) ip icmp (.accept (.ns target) os)) :
    _root_.Link.Nd.Receives (q2.nd.rx t2) ip icmp (.accept (.ns target) os) := by
  have hvalid : q2.nd.assigned = q1.nd.assigned := by
    funext a; simp [_root_.Link.Calls.NdState.assigned, hown]
  have htent : q2.nd.tentative = q1.nd.tentative := by
    funext a; simp [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hown]
  have hwf : (q2.nd.rx t2).WellFormed := by
    have hwf1 := hrec.1
    unfold _root_.Link.Nd.Receiver.WellFormed at hwf1 ⊢
    simpa [_root_.Link.Calls.NdState.rx, hvalid, htent] using hwf1
  have hmust : ∀ o, _root_.Link.Nd.mustIgnore
      { role := .host, firstHop := q2.nd.firstHopRouter t2, valid := q2.nd.assigned,
        proxied := fun _ => false, tentative := q2.nd.tentative, configuredMtu := none } o =
      _root_.Link.Nd.mustIgnore
      { role := .host, firstHop := q1.nd.firstHopRouter t1, valid := q1.nd.assigned,
        proxied := fun _ => false, tentative := q1.nd.tentative, configuredMtu := none } o := fun o => by
    cases o <;> rfl
  have hmay : ∀ o, _root_.Link.Nd.mayIgnore
      { role := .host, firstHop := q2.nd.firstHopRouter t2, valid := q2.nd.assigned,
        proxied := fun _ => false, tentative := q2.nd.tentative, configuredMtu := none } o =
      _root_.Link.Nd.mayIgnore
      { role := .host, firstHop := q1.nd.firstHopRouter t1, valid := q1.nd.assigned,
        proxied := fun _ => false, tentative := q1.nd.tentative, configuredMtu := none } o := fun o => by
    cases o <;> rfl
  unfold _root_.Link.Nd.Receives at hrec ⊢
  simp only [_root_.Link.Calls.NdState.rx, reduceCtorEq, false_and, ↓reduceIte] at hrec ⊢
  refine ⟨hwf, ?_⟩
  rcases hrec.2 with ⟨-, hdis⟩ | ⟨m, hm_val, hm_case⟩
  · cases hdis
  · right
    refine ⟨m, ?_, ?_⟩
    · obtain ⟨_, k, hk, hbr, hred, hdec⟩ := hm_val
      have hbody : m.body = .ns target := by
        rcases hm_case with ⟨_, _, hacc⟩ | ⟨_, hdis⟩
        · exact (_root_.Link.Nd.Outcome.accept.inj hacc).1.symm
        · cases hdis
      have hns_props : ¬ icmp.length < k.fixedLen ∧ _root_.Link.Nd.bodyOf k icmp = .ns target ∧ k = .neighborSolicitation := by
        unfold _root_.Link.Nd.decodeFields at hdec
        split at hdec
        · cases hdec
        · rename_i hns
          cases hpo : _root_.Link.Nd.parseOptions (icmp.drop k.fixedLen) with
          | error _ => rw [hpo] at hdec; cases hdec
          | ok _ =>
            rw [hpo] at hdec; cases hdec
            have hb : _root_.Link.Nd.bodyOf k icmp = .ns target := hbody
            have hk_ns : k = .neighborSolicitation := by
              cases k <;> simp [_root_.Link.Nd.bodyOf] at hb
              rfl
            exact ⟨hns, hb, hk_ns⟩
      have hbr2 : _root_.Link.Nd.broken (q2.nd.rx t2) k ip icmp = [] := by
        have hbr_eq : _root_.Link.Nd.broken (q2.nd.rx t2) k ip icmp =
            _root_.Link.Nd.broken (q1.nd.rx t1) k ip icmp := by
          unfold _root_.Link.Nd.broken
          rw [hns_props.2.2]
          simp only [_root_.Link.Calls.NdState.rx, reduceCtorEq, false_and, and_false, ↓reduceIte,
            hns_props.1]
          have hb_ns : _root_.Link.Nd.bodyOf .neighborSolicitation icmp = .ns target := by
            simpa [hns_props.2.2] using hns_props.2.1
          rw [hb_ns]
          have hv : q2.nd.assigned target = q1.nd.assigned target := congrFun hvalid target
          have ht : q2.nd.tentative target = q1.nd.tentative target := congrFun htent target
          simp [hv, ht]
        rw [hbr_eq]; exact hbr
      exact ⟨hwf, k, hk, hbr2, hred, hdec⟩
    · rcases hm_case with ⟨ign, hign, hacc⟩ | ⟨_, hdis⟩
      · left; exact ⟨ign, fun o ho => by rw [hmay o]; exact hign o ho,
          by simpa only [hmust] using hacc⟩
      · cases hdis

/-- What `prune_owed_quiescent_assigned_spec` gives about `s_p`, `es_p`, `q_p`. -/
structure PruneOwedQuiescentAssignedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s_p : ArrayLink) (es_p : List _root_.Link.Calls.Ev) (q_p : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed Mem s s.now = ok s_p
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_p q_p
  silent : (∀ e ∈ es_p, LinkLayerNdRecv.SilentAt c s.now.val e)
  now_eq : s_p.now = s.now
  own_eq : s_p.nd.own = s.nd.own
  own_len_eq : s_p.nd.own_len = s.nd.own_len
  q_own_eq : q_p.nd.own = q.nd.own
  quiescent : TimersQuiescent s_p
  no_expired : NoExpiredAnycast s_p
  deadline_clean : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
      q_p.nd.missedDeadline = false ∧ ¬ q_p.nd.Overdue c s_p.now.val)
  inv : StateInv c s_p q_p

/-- When `TimersQuiescent s` holds and the interface has an assigned IPv6 address, `prune_owed`
preserves `s.nd.own`, `s.nd.own_len`, `q.nd.own`, `TimersQuiescent`, and establishes
`NoExpiredAnycast`, while preserving `CleanAt` (not overdue). -/
theorem prune_owed_quiescent_assigned_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hq : TimersQuiescent s) (hass : ∃ a, q.nd.assigned a = true) :
    ∃ s_p es_p q_p, PruneOwedQuiescentAssignedSpecPost c s q s_p es_p q_p := by
  have hasrc_nz : nd.Nd.assigned_source Mem s.nd ≠ ok 0#u128 := by
    obtain ⟨asrc, hasrc, _, hasrc_z⟩ := LinkLayerNdCore.assigned_source_spec s.nd inv.own_len_le
      (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    rw [hasrc]; intro h; rw [ok.injEq] at h
    obtain ⟨a, ha⟩ := hass
    unfold _root_.Link.Calls.NdState.assigned at ha
    rw [inv.own_eq, List.any_eq_true] at ha
    obtain ⟨oa, hoa, hcond⟩ := ha
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
    cases hst : o.state with
    | Assigned => exact hasrc_z h o ho hst
    | Tentative => simp [hst] at hfm; subst hfm; simp at hcond
    | Duplicate => simp [hst] at hfm
  -- Step 1: `if s.now ≥ s.due then timers else ok s` — quiet under `TimersQuiescentFull s` + assigned address!
  have hstep1 : ∃ s1 : ArrayLink,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := s1.nd.ns_unheld, solicit_at := s1.nd.solicit_at }, due := s1.due } ∧
      TimersQuiescent s1 ∧
      StateInv c s1 q := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, _, timers_quiescent_full_post⟩ :=
        timers_quiescent_full inv hdue
      have htim := timers_quiescent_full_post.run
      have hq1 := timers_quiescent_full_post.quiescent
      have hquiet1 := timers_quiescent_full_post.quiet
      obtain ⟨hs1_eq, inv1_q⟩ := hquiet1 (timersQuiescentFull_of_timersQuiescent hq) (fun h => absurd h hasrc_nz)
      exact ⟨s1, by rw [ite_eq_left hdue]; exact htim, hs1_eq, hq1, inv1_q⟩
    · exact ⟨s, by rw [ite_eq_right hdue],
        by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl, hq, inv⟩
  obtain ⟨s1, hs1_exec, hs1_eq, hq1, inv1⟩ := hstep1
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_own : s1.nd.own = s.nd.own := by rw [hs1_eq]
  have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
  -- Step 2: `expire_anycast_owed`
  obtain ⟨s2, es2, q2, expire_anycast_owed_post⟩ :=
    LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hexp_exec := expire_anycast_owed_post.run
  have hruns2 := expire_anycast_owed_post.runs
  have hsil2 := expire_anycast_owed_post.silent
  have hs2_eq := expire_anycast_owed_post.frame
  have hnoexp2 := expire_anycast_owed_post.anycast_fresh
  have inv2 := expire_anycast_owed_post.inv
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hs2_nd : s2.nd = s1.nd := by rw [hs2_eq]
  have hq2 : TimersQuiescent s2 := by
    unfold TimersQuiescent at hq1 ⊢; rw [hs2_eq]; exact hq1
  have hlen8 : s2.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  -- Step 3: `prune_owed_loop0`
  obtain ⟨s3, es3, q3, prune_owed_loop0_with_up_post⟩ :=
    LinkLayerNdCore.prune_owed_loop0_with_up_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hloop0 := prune_owed_loop0_with_up_post.run
  have hruns3 := prune_owed_loop0_with_up_post.runs
  have hsil3 := prune_owed_loop0_with_up_post.silent
  have hs3_now := prune_owed_loop0_with_up_post.now_eq
  have hs3_ow := prune_owed_loop0_with_up_post.owed_eq
  have hs3_ost := prune_owed_loop0_with_up_post.owed_start_eq
  have hs3_olen := prune_owed_loop0_with_up_post.owed_len_eq
  obtain ⟨_, _, _, _, _, _, _, _, _, hmax3⟩ := prune_owed_loop0_with_up_post.fields_kept
  have inv3 := prune_owed_loop0_with_up_post.inv
  have hup3 := prune_owed_loop0_with_up_post.owed_up_len_eq
  obtain ⟨hs3_eq, hfr3⟩ :=
    LinkLayerNdCore.prune_owed_loop0_cache_fresh s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp) hloop0
  have hq3 : TimersQuiescent s3 := by
    have hret_pos : 0 < s2.nd.retrans_ms.val := by have := inv2.retrans_bounds.1; omega
    have hreach_pos : 0 < s2.nd.reachable_ms.val := by have := inv2.reachable_bounds.1; omega
    have hs3_own : s3.nd.own = s2.nd.own := by rw [hs3_eq]
    have hs3_own_len : s3.nd.own_len = s2.nd.own_len := by rw [hs3_eq]
    have hs3_ret : s3.nd.retrans_ms = s2.nd.retrans_ms := by rw [hs3_eq]
    have hs3_reach : s3.nd.reachable_ms = s2.nd.reachable_ms := by rw [hs3_eq]
    have hs3_rtr : s3.nd.routers = s2.nd.routers := by rw [hs3_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hs3_own_len, hs3_own, hs3_now, hs3_ret]; exact hq2.1
    · intro n hn hnz hlive hwn
      rcases hfr3 n hn hnz with hmem2 | hsince2
      · rw [hs3_now, hs3_reach, hs3_ret, hup3]
        exact hq2.2.1 n hmem2 hnz hlive hwn
      · rw [hs3_now, hs3_reach, hs3_ret, hsince2]
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · rw [hs3_rtr, hs3_now]; exact hq2.2.2
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_ost, hs3_olen, hs3_now, hs2_now]; exact hnoexp2
  have hmax_cache3 : s3.due = core.num.U64.MAX → s3.owed_up_len = 0#usize →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax quiet out hout hne_all
    obtain ⟨hs3_s2, hhit⟩ := hmax3 hmax
    rw [hs3_s2] at hout ⊢
    exact hhit quiet out (by simpa using hout) hne_all
  -- Step 4: `prune_owed_loop1`
  obtain ⟨s_p, es4, q_p, hloop1, hruns4, hsil4, hs_p_eq, _, hnoexp_p, _, _, inv_p⟩ :=
    LinkLayerNdCore.prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by simp)
      hnoexp3 hmax_cache3 (by intro out hout; simp at hout)
  have hruns_all := LinkLayerState.runs_append hruns2 (LinkLayerState.runs_append hruns3 hruns4)
  have hs_p_now : s_p.now = s.now := by
    have : s_p.now = s3.now := by rw [hs_p_eq]
    exact this.trans (hs3_now.trans (hs2_now.trans hs1_now))
  have hs_p_own : s_p.nd.own = s.nd.own := by
    have h1 : s_p.nd = s3.nd := by rw [hs_p_eq]
    have h2 : s3.nd.own = s2.nd.own := by rw [hs3_eq]
    rw [h1, h2, hs2_nd, hs1_own]
  have hs_p_own_len : s_p.nd.own_len = s.nd.own_len := by
    have h1 : s_p.nd = s3.nd := by rw [hs_p_eq]
    have h2 : s3.nd.own_len = s2.nd.own_len := by rw [hs3_eq]
    rw [h1, h2, hs2_nd, hs1_own_len]
  have hqp_own : q_p.nd.own = q.nd.own := by
    rw [inv_p.own_eq, inv.own_eq, hs_p_own, hs_p_own_len]
  have hq_p : TimersQuiescent s_p := by
    unfold TimersQuiescent at hq3 ⊢; rw [hs_p_eq]; exact hq3
  have hsil_all : ∀ e ∈ es2 ++ (es3 ++ es4), LinkLayerNdRecv.SilentAt c s.now.val e := by
    intro e he
    rcases List.mem_append.mp he with h2 | h34
    · exact hs1_now ▸ hsil2 e h2
    · rcases List.mem_append.mp h34 with h3 | h4
      · exact (hs2_now.trans hs1_now) ▸ hsil3 e h3
      · exact (hs3_now.trans (hs2_now.trans hs1_now)) ▸ hsil4 e h4
  refine ⟨s_p, es2 ++ (es3 ++ es4), q_p, { run := ?_,
                                           runs := hruns_all,
                                           silent := hsil_all,
                                           now_eq := hs_p_now,
                                           own_eq := hs_p_own,
                                           own_len_eq := hs_p_own_len,
                                           q_own_eq := hqp_own,
                                           quiescent := hq_p,
                                           no_expired := hnoexp_p,
                                           deadline_clean := ?_,
                                           inv := inv_p }⟩
  · unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp_exec, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop0, uncurry_apply_pair, hloop1]
    rw [hs_p_eq]
  · intro hnm hnod
    obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns_all hsil_all hnm hnod
      (owedNsMatched_of_stateInv inv)
    exact ⟨hnm', hs_p_now ▸ hnod'⟩

end LinkLayerNdBridge
