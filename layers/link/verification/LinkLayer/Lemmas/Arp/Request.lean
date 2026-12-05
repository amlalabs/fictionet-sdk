import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `request_header_spec_with_nd`, `request_header_spec`, `request_header_preserves_resolution_capacity`, `learn_no_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- What `request_header_spec_with_nd` gives about `o`, `s'`, `es`, `q'`. -/
structure RequestHeaderSpecWithNdPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.request_header Mem s = ok (o, s')
  frame : s' = { s with
      neighbours := s'.neighbours
      owed_up := s'.owed_up
      owed_up_len := s'.owed_up_len
      arp_due := s'.arp_due }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c s.now es
  inv : StateInv c s' q'
  some_header : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
      ∃ idx, fictionet_layer_link.Link.wanted Mem s' s'.now = ok idx ∧ idx.val < 8)
  none_header : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
      (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
        ∀ n ∈ s'.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes)))
  nd_stable : ArpPreservesNdAt c s.now q q'

theorem request_header_spec_with_nd {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', RequestHeaderSpecWithNdPost c s q o s' es q' := by
  by_cases early : s.now < s.arp_due
  · refine ⟨none, s, [], q, { run := ?_, frame := rfl, runs := .nil rfl, silent := by simp [ArpSilentAt],
                              inv := inv, some_header := (fun _ impossible => by cases impossible),
                              none_header := (fun _ => ⟨fun _ => Or.inl early, fun never => ?_⟩),
                              nd_stable := fun _ _ => rfl }⟩
    · unfold fictionet_layer_link.Link.request_header
      rw [ite_eq_left early]
    by_cases noLocal : s.addresses_len.val = 0
    · exact Or.inl noLocal
    · right
      intro row member ⟨unresolved, wanted⟩
      have bound := inv.arp_due_bound (Nat.pos_of_ne_zero noLocal) row member unresolved wanted
      unfold activeAt at bound
      have := u64_max_nat
      omega
  · obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨es, q1, scan_post⟩ := arp_failure_scan_runs trace inv rfl
    have scannedInv := scan_post.inv
    have frame := scan_post.frame
    have now : scanned.now = s.now := by conv_lhs => rw [frame]
    obtain ⟨o, final, after_post⟩ := request_header_after_scan_spec scannedInv
    have fields := after_post.frame
    have available := after_post.header_some
    have absent := after_post.header_none
    refine ⟨o, final, es, q1, { run := ?_, frame := ?_, runs := scan_post.runs, silent := scan_post.silent,
                                inv := after_post.inv, some_header := ?_, none_header := ?_,
                                nd_stable := scan_post.nd_stable }⟩
    · unfold fictionet_layer_link.Link.request_header
      rw [ite_eq_right early, run, Std.bind_ok]
      rw [← now]
      exact after_post.run
    · calc
        final = { scanned with arp_due := final.arp_due } := fields
        _ = _ := by
          have rows : final.neighbours = scanned.neighbours := congrArg (·.neighbours) fields
          have queue : final.owed_up = scanned.owed_up := congrArg (·.owed_up) fields
          have length : final.owed_up_len = scanned.owed_up_len := congrArg (·.owed_up_len) fields
          rw [rows, queue, length, frame]
    · intro hd h
      obtain ⟨same, preserve, i, read, valid⟩ := available hd h
      exact ⟨same, i, by rwa [preserve], valid⟩
    · intro h
      obtain ⟨progress, maxSpec⟩ := absent h
      refine ⟨fun time => ?_, fun timer => ?_⟩
      · have future := progress (by rwa [now])
        rw [now] at future
        rcases future with active | exhausted
        · exact Or.inl active
        · exact Or.inr (by rw [fields]; exact exhausted)
      · have maxed := maxSpec timer
        rw [fields]
        exact maxed

/-- What `request_header_spec` gives about `o`, `s'`, `es`, `q'`. -/
structure RequestHeaderSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.request_header Mem s = ok (o, s')
  frame : s' = { s with
      neighbours := s'.neighbours
      owed_up := s'.owed_up
      owed_up_len := s'.owed_up_len
      arp_due := s'.arp_due }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c s.now es
  inv : StateInv c s' q'
  some_header : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
      ∃ idx, fictionet_layer_link.Link.wanted Mem s' s'.now = ok idx ∧ idx.val < 8)
  none_header : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
      (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
        ∀ n ∈ s'.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes)))

theorem request_header_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', RequestHeaderSpecPost c s q o s' es q' := by
  obtain ⟨output, final, log, state, request_header_spec_with_nd_post⟩ :=
    request_header_spec_with_nd inv
  have run := request_header_spec_with_nd_post.run
  have physical := request_header_spec_with_nd_post.frame
  have runs := request_header_spec_with_nd_post.runs
  have silent := request_header_spec_with_nd_post.silent
  have valid := request_header_spec_with_nd_post.inv
  have available := request_header_spec_with_nd_post.some_header
  have absent := request_header_spec_with_nd_post.none_header
  exact ⟨output, final, log, state, { run := run,
                                      frame := physical,
                                      runs := runs,
                                      silent := silent,
                                      inv := valid,
                                      some_header := available,
                                      none_header := absent }⟩

/-- Preparing an ARP request preserves the reservations of waiting resolutions. -/
theorem request_header_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s final : ArrayLink} {q : _root_.Link.Calls.State} {output}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header Mem s = ok (output, final))
    (cap : ResolutionCapacity s) : ResolutionCapacity final := by
  unfold fictionet_layer_link.Link.request_header at run
  by_cases early : s.now < s.arp_due
  · rw [ite_eq_left early, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact cap
  · rw [ite_eq_right early] at run
    obtain ⟨scanned, _, scanRun, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨_, _, arp_failure_scan_runs_post⟩ := arp_failure_scan_runs trace inv rfl
    have scannedInv := arp_failure_scan_runs_post.inv
    have frame := arp_failure_scan_runs_post.frame
    have clock : scanned.now = s.now := congrArg (·.now) frame
    rw [scanRun, Std.bind_ok, ← clock] at run
    change requestHeaderAfterScan scanned = ok (output, final) at run
    obtain ⟨_, _, request_header_after_scan_post⟩ := request_header_after_scan_spec scannedInv
    have finish := request_header_after_scan_post.run
    have fields := request_header_after_scan_post.frame
    rw [run, ok.injEq, Prod.mk.injEq] at finish
    rw [finish.2, fields]
    exact (trace.preserves_capacity cap).frame rfl rfl (le_refl _)

#print axioms request_header_preserves_resolution_capacity

/-- What `learn_no_spec` gives about `merged`, `s'`. -/
structure LearnNoSpecPost (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize) (merged : Bool) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.learn Mem s addr link s.now .No = ok (merged, s')
  frame : s' = { s with neighbours := s'.neighbours, unheld_since := s'.unheld_since }
  merge_false : (merged = false → s' = s ∧
      ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
  merge_true : (merged = true →
      ∃ idx < 8, ∃ n, s.neighbours.val[idx]? = some n ∧
        n.kept = .Resolved ∧ n.address = addr ∧ s.now.val < n.until.val ∧
        s'.neighbours.val = s.neighbours.val.set idx
          { n with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms } ∧
        (s.now.val + s.keep_ms.val > U64.max → s'.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now) ∧
        (s.now.val + s.keep_ms.val ≤ U64.max → s'.unheld_since = s.unheld_since))

theorem learn_no_spec (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (ordinary : fictionet_layer_link.Link.arp_group4 Mem s addr = ok false)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address) :
    ∃ merged s', LearnNoSpecPost s addr link merged s' := by
  obtain ⟨idx, place_of_post⟩ := place_of_spec s addr
  have hidx := place_of_post.run
  have hidx_le := place_of_post.idx_le
  have hidx_ok := place_of_post.found
  have hidx_prev := place_of_post.none_before
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  by_cases hlt8 : idx.val < 8
  · obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hlt8
    by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
    · obtain ⟨⟨n1, back_nb⟩, hmut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
      have hn1_eq : n1 = n := by
        simp only [Array.val_to_slice] at hn1v
        rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hn_get
        exact hn1v.trans (Option.some.inj hn_get)
      subst hn1_eq
      obtain ⟨lim, hlim, hlimv⟩ := LinkStationSend.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := s.keep_ms) (by
          have := u64_max_val; have := u64_max_nat; have := s.keep_ms.hBounds; simp [UScalarTy.numBits] at *; omega))
      have hlim_nat : lim.val = U64.max - s.keep_ms.val := by rw [u64_max_val] at hlimv; omega
      let n_new : Neighbour := { n1 with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms }
      let t_nb := arrayMutBack s.neighbours (back_nb n_new)
      have ht_val : t_nb.val = s.neighbours.val.set idx.val n_new := by
        have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
          rw [hback_nb, slice_set_val, Array.val_to_slice]
        rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
      by_cases hovf : s.now > lim
      · have hgt : s.now.val + s.keep_ms.val > U64.max := by
          have : s.now.val > lim.val := by scalar_tac
          have := s.keep_ms.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
        let s' : ArrayLink := { s with neighbours := t_nb, unheld_since := unheldFrom s.unheld_since s.keep_ms s.now }
        have hrun : (let (s1, as_mut_back) := (s.neighbours.to_slice, arrayMutBack s.neighbours)
          do let (n', index_mut_back) ← s1.index_mut_usize idx
             let i ← core.num.U64.MAX - s.keep_ms
             if s.now > i then
               let self1 ← fictionet_layer_link.Link.unheld Mem
                 { s with neighbours := as_mut_back (index_mut_back { n' with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms }) } s.now
               ok (true, self1)
             else
               ok (true, { s with neighbours := as_mut_back (index_mut_back { n' with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms }) })) = ok (true, s') := by
          simp only [hmut, hlim, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hovf), unheld_spec]; rfl
        refine ⟨true, s', { run := ?_, frame := rfl, merge_false := (fun h => by cases h),
                            merge_true := fun _ => ⟨idx.val, hlt8, n1, hn_get, hheld.1, haddr, hheld.2, ht_val, fun _ => rfl, fun hle => by omega⟩ }⟩
        unfold fictionet_layer_link.Link.learn
        simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
        rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
        rw [hn_get]
        simp only [hheld, decide_true, ↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok]
        exact hrun
      · have hle : s.now.val + s.keep_ms.val ≤ U64.max := by
          have : ¬ (s.now.val > lim.val) := fun hc => hovf (by scalar_tac)
          have := s.keep_ms.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
        let s' : ArrayLink := { s with neighbours := t_nb }
        have hrun : (let (s1, as_mut_back) := (s.neighbours.to_slice, arrayMutBack s.neighbours)
          do let (n', index_mut_back) ← s1.index_mut_usize idx
             let i ← core.num.U64.MAX - s.keep_ms
             if s.now > i then
               let self1 ← fictionet_layer_link.Link.unheld Mem
                 { s with neighbours := as_mut_back (index_mut_back { n' with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms }) } s.now
               ok (true, self1)
             else
               ok (true, { s with neighbours := as_mut_back (index_mut_back { n' with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms }) })) = ok (true, s') := by
          simp only [hmut, hlim, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hovf)]; rfl
        refine ⟨true, s', { run := ?_, frame := rfl, merge_false := (fun h => by cases h),
                            merge_true := fun _ => ⟨idx.val, hlt8, n1, hn_get, hheld.1, haddr, hheld.2, ht_val, fun hgt => by omega, fun _ => rfl⟩ }⟩
        unfold fictionet_layer_link.Link.learn
        simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
        rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
        rw [hn_get]
        simp only [hheld, decide_true, ↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok]
        exact hrun
    · refine ⟨false, s, { run := ?_, frame := rfl, merge_false := fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩,
                            merge_true := fun h => by cases h }⟩
      · unfold fictionet_layer_link.Link.learn
        simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
        rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
        rw [hn_get]
        simp only [hheld, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hmh; exact hheld hmh
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn_get
          (by rw [hmh.1]; decide) hne (hma.trans haddr.symm)
  · have hidx8 : idx.val = 8 := by omega
    have hnone : s.neighbours.val[idx.val]? = none := List.getElem?_eq_none (by rw [hnb8]; omega)
    refine ⟨false, s, { run := ?_, frame := rfl, merge_false := fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩,
                          merge_true := fun h => by cases h }⟩
    · unfold fictionet_layer_link.Link.learn
      simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
      rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
      rw [hnone]
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmh.1]; decide) hma

end LinkLayerArp
