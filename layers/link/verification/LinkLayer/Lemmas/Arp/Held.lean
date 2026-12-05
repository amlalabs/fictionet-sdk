import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `held_eq_spec`, `spaced_spec`, `unheld_live_spec`, `unheld_spec`, `wanted_loop_spec`, `wanted_spec`, and more. -/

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

theorem held_eq_spec (s : ArrayLink) (at' : Usize) (now : U64) :
    fictionet_layer_link.Link.held Mem s at' now =
      ok (match s.neighbours.val[at'.val]? with
        | some n => decide (n.kept = .Resolved ∧ now.val < n.until.val)
        | none => false) := by
  unfold fictionet_layer_link.Link.held
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
  rw [hlen8]
  by_cases hge : at' ≥ 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
    have hnone : s.neighbours.val[at'.val]? = none :=
      List.getElem?_eq_none (by rw [s.neighbours.property]; scalar_tac)
    rw [hnone]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
    have hlt : at'.val < 8 := by
      have : ¬ (at'.val ≥ 8) := fun hc => hge (by scalar_tac)
      omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [nb_len_8]; omega)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    rw [hget]
    cases hk : n.kept <;> simp only [Std.bind_ok, Bool.false_and, Bool.true_and, ok.injEq]
    · simp [hk]
    · simp [hk]
    · simp only [hk, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac

theorem spaced_spec (w : When) (now : U64) :
    spaced w now = ok (match w with | .Never => true | .At t => decide (t.val + 1000 ≤ now.val)) := by
  unfold spaced
  rw [when_elapsed_spec]
  have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
  cases w <;> simp [h1000]

theorem unheld_live_spec (s : ArrayLink) (now : U64) :
    fictionet_layer_link.Link.unheld_live Mem s now =
      ok (match s.unheld_since with | .Never => false | .At u => decide (now.val < u.val + s.keep_ms.val)) := by
  unfold fictionet_layer_link.Link.unheld_live
  rw [when_elapsed_spec, Std.bind_ok]
  cases s.unheld_since with
  | Never => rfl
  | At u =>
    simp only [ok.injEq]
    by_cases h : u.val + s.keep_ms.val ≤ now.val
    · simp [h, show ¬ (now.val < u.val + s.keep_ms.val) by omega]
    · simp [h, show now.val < u.val + s.keep_ms.val by omega]

theorem unheld_spec (s : ArrayLink) (now : U64) :
    fictionet_layer_link.Link.unheld Mem s now =
      ok { s with unheld_since := unheldFrom s.unheld_since s.keep_ms now } := by
  unfold fictionet_layer_link.Link.unheld
  rw [unheld_live_spec, Std.bind_ok]
  cases hu : s.unheld_since with
  | Never => simp [unheldFrom, hu]
  | At u =>
    by_cases h : now.val < u.val + s.keep_ms.val
    · simp [unheldFrom, h]; cases s; simp_all
    · simp [unheldFrom, h]

/-- What `wanted_loop_spec` gives about `idx`. -/
structure WantedLoopSpecPost (s : ArrayLink) (now : U64) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.wanted_loop Mem s.neighbours now 8#usize at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧
      n.kept = .Unresolved ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
      (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val))
  none_between : (∀ j, at'.val ≤ j → j < idx.val → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
      ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000)

theorem wanted_loop_spec (s : ArrayLink) (now : U64) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, WantedLoopSpecPost s now at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                       found := fun h => by scalar_tac, none_between := fun j h1 h2 => by scalar_tac }⟩
    rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < 8#usize := by scalar_tac
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hfalse_cont :
        (n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
          ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000) →
        fictionet_layer_link.Link.wanted_loop Mem s.neighbours now 8#usize at' =
          (do let at1 ← at' + 1#usize
              fictionet_layer_link.Link.wanted_loop Mem s.neighbours now 8#usize at1) →
        ∃ idx, WantedLoopSpecPost s now at' idx := by
      intro hno_here hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, post⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := post.ge
      have h4 := post.none_between
      refine ⟨idx, { run := ?_, ge := by omega, idx_le := post.idx_le, found := post.found,
                     none_between := fun j hj1 hj2 n' hn' hku hwy tries => ?_ }⟩
      · rw [hloop, hat1, Std.bind_ok]
        exact post.run
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hn'; cases hn'; exact hno_here hku hwy tries
      · exact h4 j (by scalar_tac) hj2 n' hn' hku hwy tries
    cases hk' : n.kept with
    | Empty | Resolved =>
      apply hfalse_cont (fun h => by rw [hk'] at h; cases h)
      rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
      rw [hn, Std.bind_ok, spaced_spec]
      cases n.want <;> simp only [hk', Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | Unresolved =>
      cases hw' : n.want with
      | No =>
        apply hfalse_cont (fun _ h => by rw [hw'] at h; cases h)
        rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
        rw [hn, Std.bind_ok, spaced_spec]
        simp only [hk', hw', Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Yes =>
        have attempts : ARP_ATTEMPTS.val = 3 := by simp [ARP_ATTEMPTS]
        by_cases available : n.sent < ARP_ATTEMPTS
        · have tries : n.sent.val < 3 := by scalar_tac
          cases asked : n.asked with
          | Never =>
            refine ⟨at', { run := ?_, ge := le_refl _, idx_le := hle,
                           found := fun _ => ⟨n, hget, hk', hw', tries, by simp [asked]⟩,
                           none_between := by omega }⟩
            rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
            rw [hn, Std.bind_ok, spaced_spec]
            simp only [hk', hw', asked, Std.bind_ok, Bool.true_and, available, decide_true, ↓reduceIte]
          | At t =>
            by_cases spaced : t.val + 1000 ≤ now.val
            · refine ⟨at', { run := ?_, ge := le_refl _, idx_le := hle,
                             found := fun _ => ⟨n, hget, hk', hw', tries, by simp [asked, spaced]⟩,
                             none_between := by omega }⟩
              rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
              simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
              rw [hn, Std.bind_ok, spaced_spec]
              simp only [hk', hw', asked, Std.bind_ok, Bool.true_and, available, spaced, decide_true, ↓reduceIte]
            · apply hfalse_cont (fun _ _ _ => ⟨t, asked, by omega⟩)
              rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
              simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
              rw [hn, Std.bind_ok, spaced_spec]
              simp only [hk', hw', asked, Std.bind_ok, Bool.true_and, available, decide_true, spaced, decide_false,
                Bool.false_eq_true, ↓reduceIte]
        · apply hfalse_cont (fun _ _ tries => False.elim (available (by scalar_tac)))
          rw [fictionet_layer_link.Link.wanted_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
          rw [hn, Std.bind_ok, spaced_spec]
          simp only [hk', hw', Std.bind_ok, Bool.true_and, available, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]

/-- What `wanted_spec` gives about `idx`. -/
structure WantedSpecPost (s : ArrayLink) (now : U64) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.wanted Mem s now = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 →
      s.addresses_len.val > 0 ∧
      (match s.unheld_since with | .Never => True | .At u => u.val + s.keep_ms.val ≤ now.val) ∧
      ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept = .Unresolved ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
        (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val))
  none_ready : (idx.val = 8 →
      s.addresses_len.val = 0 ∨
      (∃ u : U64, s.unheld_since = .At u ∧ now.val < u.val + s.keep_ms.val) ∨
      (∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
        ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000))

theorem wanted_spec (s : ArrayLink) (now : U64) :
    ∃ idx, WantedSpecPost s now idx := by
  by_cases h0 : s.addresses_len = 0#usize
  · refine ⟨8#usize, { run := ?_, idx_le := by scalar_tac, found := fun h => by scalar_tac,
                       none_ready := fun _ => Or.inl (by rw [h0]; rfl) }⟩
    unfold fictionet_layer_link.Link.wanted
    rw [neighbours_len_eq, Std.bind_ok, unheld_live_spec, Std.bind_ok]
    simp only [h0, decide_true, Bool.true_or, ↓reduceIte]
  · have hpos : s.addresses_len.val > 0 := by
      have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
      omega
    cases hu : s.unheld_since with
    | Never =>
      obtain ⟨idx, loop_post⟩ := wanted_loop_spec s now 8 0#usize (by decide) (by decide)
      have hok := loop_post.found
      have hno := loop_post.none_between
      refine ⟨idx, { run := ?_, idx_le := loop_post.idx_le, found := fun hlt => ⟨hpos, by simp [hu], hok hlt⟩,
                     none_ready := fun h8 => Or.inr (Or.inr fun n hn hku hwy tries => ?_) }⟩
      · unfold fictionet_layer_link.Link.wanted
        rw [neighbours_len_eq, Std.bind_ok, unheld_live_spec, Std.bind_ok]
        simp only [h0, hu, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact loop_post.run
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [nb_len_8] at hj; exact hj
      exact hno j (Nat.zero_le _) (by omega) _ (List.getElem?_eq_getElem hj) hku hwy tries
    | At u =>
      by_cases hlive : now.val < u.val + s.keep_ms.val
      · refine ⟨8#usize, { run := ?_, idx_le := by scalar_tac, found := fun h => by scalar_tac,
                           none_ready := fun _ => Or.inr (Or.inl ⟨u, hu, hlive⟩) }⟩
        unfold fictionet_layer_link.Link.wanted
        rw [neighbours_len_eq, Std.bind_ok, unheld_live_spec, Std.bind_ok]
        simp only [h0, hu, hlive, decide_true, Bool.or_true, ↓reduceIte]
      · obtain ⟨idx, loop_post⟩ := wanted_loop_spec s now 8 0#usize (by decide) (by decide)
        have hok := loop_post.found
        have hno := loop_post.none_between
        refine ⟨idx, { run := ?_, idx_le := loop_post.idx_le, found := fun hlt => ⟨hpos, by simp only [hu]; omega, hok hlt⟩,
                       none_ready := fun h8 => Or.inr (Or.inr fun n hn hku hwy tries => ?_) }⟩
        · unfold fictionet_layer_link.Link.wanted
          rw [neighbours_len_eq, Std.bind_ok, unheld_live_spec, Std.bind_ok]
          simp only [h0, hu, hlive, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact loop_post.run
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [nb_len_8] at hj; exact hj
        exact hno j (Nat.zero_le _) (by omega) _ (List.getElem?_eq_getElem hj) hku hwy tries

/-- What `request_header_after_scan_spec` gives about `o`, `s'`. -/
structure RequestHeaderAfterScanSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : ArrayLink) : Prop where
  run : requestHeaderAfterScan s = ok (o, s')
  frame : s' = { s with arp_due := s'.arp_due }
  inv : StateInv c s' q
  header_some : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧ s' = s ∧
      ∃ idx, fictionet_layer_link.Link.wanted Mem s s.now = ok idx ∧ idx.val < 8)
  header_none : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s) ∧
      (s'.arp_due.val = U64.max → s.addresses_len.val = 0 ∨
        ∀ n ∈ s.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes)))

theorem request_header_after_scan_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s', RequestHeaderAfterScanSpecPost c s q o s' := by
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hno := wanted_post.none_ready
  have hle := wanted_post.idx_le
  by_cases h8 : idx = 8#usize
  · obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec s
    obtain ⟨due1, hdue1_eq, hdue1_bound, hdue1_gt, hdue1_max⟩ :
        ∃ due1 : U64,
          (if (s.addresses_len = 0#usize) &&
              (match s.unheld_since with | .Never => false | .At u => decide (s.now.val < u.val + s.keep_ms.val))
           then do
             let unheld ← when_ready_at s.unheld_since s.keep_ms
             let unheld1 ← if unheld = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unheld
             if unheld1 < due then ok unheld1 else ok due
           else ok due) = ok due1 ∧
          (s.addresses_len.val > 0 → ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
            due1.val ≤ activeAt (max (whenReady n.asked 1000) (whenReady s.unheld_since s.keep_ms.val))) ∧
          (s.now.val < U64.max / 2 → s.now.val < due1.val ∨ ExhaustedArpRow s) ∧
          (due1.val = U64.max →
            (s.addresses_len.val = 0 ∧ (match s.unheld_since with | .Never => True | .At u => u.val + s.keep_ms.val ≤ s.now.val)) ∨
            (s.addresses_len.val > 0 ∧ ∀ n ∈ s.neighbours.val, ¬ (n.kept = .Unresolved ∧ n.want = .Yes))) := by
      have hnow_gt_due :
          s.now.val < U64.max / 2 → s.now.val < due.val ∨ ExhaustedArpRow s := by
        intro hhalf
        by_cases exhausted : ExhaustedArpRow s
        · exact Or.inr exhausted
        left
        by_cases h0 : s.addresses_len.val = 0
        · rw [hdue0 h0]; have := u64_max_nat; omega
        · rcases (hduepos (by omega)).2 with hmax | ⟨n, hn, hku, hwy, heq⟩
          · rw [hmax]; have := u64_max_nat; omega
          · have tries : n.sent.val < 3 := by
              by_contra h
              exact exhausted ⟨n, hn, hku, hwy, by omega⟩
            have notSpent : n.sent ≠ ARP_ATTEMPTS := by
              intro spent
              rw [spent] at tries
              have count : ARP_ATTEMPTS.val = 3 := by unfold ARP_ATTEMPTS; rfl
              omega
            rw [heq, arpRetryAt, ite_eq_right notSpent]
            rcases hno (by rw [h8]; rfl) with h0' | ⟨u, hu, hlive⟩ | hall
            · omega
            · have h1 : s.now.val < whenReady s.unheld_since s.keep_ms.val := by
                rw [hu]; unfold whenReady; dsimp only
                have hkm : s.keep_ms.val = 60000 := by rw [inv.keep_ms_eq]; simp [KEEP_MS]
                have hule := inv.unheld_le.1 u hu
                have := u64_max_nat; omega
              unfold activeAt; have := u64_max_nat; omega
            · obtain ⟨t, ht, htl⟩ := hall n hn hku hwy tries
              have h1 : s.now.val < whenReady n.asked 1000 := by
                rw [ht]; unfold whenReady; dsimp only
                have htle := inv.nb_asked_le n hn t ht
                have := u64_max_nat; omega
              unfold activeAt; have := u64_max_nat; omega
      by_cases h0u : (s.addresses_len = 0#usize) &&
          (match s.unheld_since with | .Never => false | .At u => decide (s.now.val < u.val + s.keep_ms.val))
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0u)]
        have ⟨h0, hul⟩ : s.addresses_len = 0#usize ∧
            ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h0u
          refine ⟨h0u.1, ?_⟩
          cases hu : s.unheld_since with
          | Never => simp [hu] at h0u
          | At u => rw [hu] at h0u; exact ⟨u, rfl, of_decide_eq_true h0u.2⟩
        obtain ⟨u, hu, hlive⟩ := hul
        obtain ⟨unh, hunh, hunhv⟩ := when_ready_at_spec s.unheld_since s.keep_ms
        rw [hunh, Std.bind_ok]
        have hmax := u64_max_val; have hnat := u64_max_nat
        obtain ⟨unh1, hunh1, hunh1v⟩ : ∃ unh1 : U64,
            (if unh = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unh) = ok unh1 ∧
            unh1.val = activeAt unh.val := by
          by_cases hm : unh = core.num.U64.MAX
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
            obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
              (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
            exact ⟨r, hr, by unfold activeAt; rw [hm, hmax]; scalar_tac⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
            have hne : unh.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
            have hlt' : unh.val < U64.max := by have := unh.hBounds; simp [UScalarTy.numBits] at *; omega
            exact ⟨unh, rfl, by unfold activeAt; omega⟩
        rw [hunh1, Std.bind_ok]
        have hdue_max : due.val = U64.max := hdue0 (by rw [h0]; rfl)
        have hunh1_lt : unh1 < due := by
          have : unh1.val < U64.max := by unfold activeAt at hunh1v; omega
          scalar_tac
        rw [ite_eq_left_of_eq_true _ _ (eq_true hunh1_lt)]
        refine ⟨unh1, rfl, fun hp => by rw [h0] at hp; simp at hp, fun hhalf => ?_, fun hmx => ?_⟩
        · rw [hu] at hunhv; dsimp only at hunhv
          have hkm : s.keep_ms.val = 60000 := by rw [inv.keep_ms_eq]; simp [KEEP_MS]
          have hule := inv.unheld_le.1 u hu
          left; rw [hunh1v]; unfold activeAt; omega
        · unfold activeAt at hunh1v; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0u)]
        refine ⟨due, rfl, fun hp n hn hku hwy => ((hduepos hp).1 n hn hku hwy).trans (active_arpRetryAt_le s n), hnow_gt_due, fun hmax => ?_⟩
        by_cases h0 : s.addresses_len.val = 0
        · left; refine ⟨h0, ?_⟩
          have h0u' : s.addresses_len = 0#usize := UScalar.eq_of_val_eq h0
          cases hu : s.unheld_since with
          | Never => trivial
          | At u =>
            simp only [h0u', hu, decide_true, Bool.true_and, decide_eq_true_eq] at h0u
            omega
        · right; refine ⟨by omega, fun n hn ⟨hku, hwy⟩ => ?_⟩
          have hb := (hduepos (by omega)).1 n hn hku hwy
          unfold activeAt at hb; have := u64_max_nat; omega
    obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val; have := u64_max_nat; scalar_tac))
    obtain ⟨fp, free_post⟩ := free_place_spec s s.now
    have hfp := free_post.run
    by_cases hcond : ((due1 = core.num.U64.MAX) && (s.now >= m1)) && (fp = 8#usize)
    · have hm1_nat : m1.val = U64.max - 1 := by
        have := u64_max_val; have := u64_max_nat; scalar_tac
      have hdue_max : due1.val = U64.max := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rw [hcond.1.1, u64_max_val]
      refine ⟨none, { s with arp_due := m1 }, { run := ?_, frame := rfl, inv := ?_,
                                                header_some := (fun _ h => by cases h),
                                                header_none := fun _ => ⟨?_, ?_⟩ }⟩
      · unfold requestHeaderAfterScan
        rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true h8),
          hdue, Std.bind_ok, unheld_live_spec, Std.bind_ok, hdue1_eq, Std.bind_ok, hm1, Std.bind_ok,
          hfp, Std.bind_ok]
        simp only [Std.bind_ok]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      · exact
          (LinkStateFrame.inv_frame inv [.arpDue] []
            (by frame_same)
            (by frame_same)
            (by
              state_frame_rest
              case arpDueBound =>
                exact fun hpos n hn hku hwy => by
                    have hb := hdue1_bound hpos n hn hku hwy
                    unfold activeAt at hb; have := u64_max_nat; omega))
      · intro hhalf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hge : s.now.val ≥ m1.val := by scalar_tac
        rw [hm1_nat] at hge
        have := u64_max_nat; omega
      · intro hne; simp only [hm1_nat] at hne; have := u64_max_nat; omega
    · refine ⟨none, { s with arp_due := due1 }, { run := ?_, frame := rfl, inv := ?_,
                                                  header_some := (fun _ h => by cases h),
                                                  header_none := fun _ => ⟨hdue1_gt, fun hm => ?_⟩ }⟩
      · unfold requestHeaderAfterScan
        rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true h8),
          hdue, Std.bind_ok, unheld_live_spec, Std.bind_ok, hdue1_eq, Std.bind_ok, hm1, Std.bind_ok,
          hfp, Std.bind_ok]
        simp only [Std.bind_ok]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      · exact LinkStateFrame.inv_frame inv [.arpDue] [] (by frame_same) (by frame_same) (by
          state_frame_rest
          case arpDueBound => exact hdue1_bound)
      · rcases hdue1_max hm with ⟨h0, -⟩ | ⟨-, hall⟩
        · exact Or.inl h0
        · exact Or.inr hall
  · have hlt8 : idx.val < 8 := by
      have : idx.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq e)
      omega
    refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s, { run := ?_, frame := rfl, inv := inv,
                                                header_some := (fun hd heq => ⟨Option.some.inj heq.symm, rfl, idx, hidx, hlt8⟩),
                                                header_none := (fun h => by cases h) }⟩
    unfold requestHeaderAfterScan
    rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h8)]

theorem learn_yes_spec (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (ordinary : fictionet_layer_link.Link.arp_group4 Mem s addr = ok false)
    (hnot_held : ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) :
    ∃ s', fictionet_layer_link.Link.learn Mem s addr link s.now .Yes = ok (false, s') ∧
      s' = { s with neighbours := s'.neighbours, unheld_since := s'.unheld_since } ∧
      ((s'.neighbours = s.neighbours ∧ s'.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now ∧
        (∀ n ∈ s.neighbours.val, n.kept ≠ .Empty → n.address ≠ addr)) ∨
        (∃ idx < 8, ∃ old asked,
          s.neighbours.val[idx]? = some old ∧
          (old.kept = .Empty ∨ old.address = addr ∨
            (¬ (old.kept = .Resolved ∧ s.now.val < old.until.val) ∧
              (match old.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val))) ∧
          (old.kept = .Empty → old.until.val ≤ s.now.val) ∧
          (old.kept ≠ .Empty ∧ old.address = addr → asked = old.asked) ∧
          (¬ (old.kept ≠ .Empty ∧ old.address = addr) → asked = .Never ∧
            ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr) ∧
          s'.neighbours.val = s.neighbours.val.set idx
            ⟨.Resolved, addr, link, core.num.U64.saturating_add s.now s.keep_ms, 0#u8, .No, asked⟩ ∧
          (s.now.val + s.keep_ms.val > U64.max → s'.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now) ∧
          (s.now.val + s.keep_ms.val ≤ U64.max → s'.unheld_since = s.unheld_since))) := by
  unfold fictionet_layer_link.Link.learn
  simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
  obtain ⟨idx, place_of_post⟩ := place_of_spec s addr
  have hidx := place_of_post.run
  have hidx_le := place_of_post.idx_le
  have hidx_ok := place_of_post.found
  have hidx_prev := place_of_post.none_before
  rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  have hb_false : (match s.neighbours.val[idx.val]? with
      | some n => decide (n.kept = .Resolved ∧ s.now.val < n.until.val)
      | none => false) = false := by
    cases hget : s.neighbours.val[idx.val]? with
    | none => rfl
    | some n =>
      have hlt8 : idx.val < 8 := by
        by_contra hge
        have := List.getElem?_eq_none (l := s.neighbours.val) (i := idx.val) (by rw [hnb8]; omega)
        rw [this] at hget; cases hget
      obtain ⟨n', hn', -, haddr⟩ := hidx_ok hlt8
      rw [hget] at hn'; cases hn'
      simp [hnot_held n (List.mem_of_getElem? hget) haddr]
  rw [hb_false]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  -- Helper for writing the new entry at `at1 < 8`
  have hwrite : ∀ (at1 : Usize) (asked : When), at1.val < 8 →
      ∃ s', (do
        let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
        let (_, index_mut_back) ← Slice.index_mut_usize s1 at1
        let i ← core.num.U64.MAX - s.keep_ms
        if s.now > i then
          let s2 := index_mut_back ⟨.Resolved, addr, link, core.num.U64.saturating_add s.now s.keep_ms, 0#u8, .No, asked⟩
          let t := as_mut_back s2
          let self1 ← fictionet_layer_link.Link.unheld Mem { s with neighbours := t } s.now
          ok (false, self1)
        else
          let s2 := index_mut_back ⟨.Resolved, addr, link, core.num.U64.saturating_add s.now s.keep_ms, 0#u8, .No, asked⟩
          let t := as_mut_back s2
          ok (false, { s with neighbours := t })) = ok (false, s') ∧
      s' = { s with neighbours := s'.neighbours, unheld_since := s'.unheld_since } ∧
      s'.neighbours.val = s.neighbours.val.set at1.val
        ⟨.Resolved, addr, link, core.num.U64.saturating_add s.now s.keep_ms, 0#u8, .No, asked⟩ ∧
      (s.now.val + s.keep_ms.val > U64.max → s'.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now) ∧
      (s.now.val + s.keep_ms.val ≤ U64.max → s'.unheld_since = s.unheld_since) := by
    intro at1 asked hat1_lt
    simp only [mem_nb_mut, array_as_mut_eq, Std.bind_ok]
    obtain ⟨⟨_, back_nb⟩, hmut, -, hback_nb⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec s.neighbours.to_slice at1 (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hat1_lt))
    obtain ⟨lim, hlim, hlimv⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := s.keep_ms) (by
        have := u64_max_val; have := u64_max_nat; have := s.keep_ms.hBounds; simp [UScalarTy.numBits] at *; omega))
    have hlim_nat : lim.val = U64.max - s.keep_ms.val := by rw [u64_max_val] at hlimv; omega
    let n_new : Neighbour := ⟨.Resolved, addr, link, core.num.U64.saturating_add s.now s.keep_ms, 0#u8, .No, asked⟩
    let t_nb := arrayMutBack s.neighbours (back_nb n_new)
    have ht_val : t_nb.val = s.neighbours.val.set at1.val n_new := by
      have hbn : (back_nb n_new).val = s.neighbours.val.set at1.val n_new := by
        rw [hback_nb, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
    by_cases hovf : s.now > lim
    · have hgt : s.now.val + s.keep_ms.val > U64.max := by
        have : s.now.val > lim.val := by scalar_tac
        have := s.keep_ms.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
      let s' : ArrayLink := { s with neighbours := t_nb, unheld_since := unheldFrom s.unheld_since s.keep_ms s.now }
      refine ⟨s', ?_, rfl, ht_val, fun _ => rfl, fun hle => by omega⟩
      change (do
        let (_, index_mut_back) ← s.neighbours.to_slice.index_mut_usize at1
        let i ← core.num.U64.MAX - s.keep_ms
        if s.now > i then
          let s2 := index_mut_back n_new
          let t := arrayMutBack s.neighbours s2
          let self1 ← fictionet_layer_link.Link.unheld Mem { s with neighbours := t } s.now
          ok (false, self1)
        else
          let s2 := index_mut_back n_new
          let t := arrayMutBack s.neighbours s2
          ok (false, { s with neighbours := t })) = ok (false, s')
      rw [hmut, Std.bind_ok]
      change (do
        let i ← core.num.U64.MAX - s.keep_ms
        if s.now > i then
          let self1 ← fictionet_layer_link.Link.unheld Mem { s with neighbours := t_nb } s.now
          ok (false, self1)
        else ok (false, { s with neighbours := t_nb })) = ok (false, s')
      rw [hlim, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hovf), unheld_spec, Std.bind_ok]
    · have hle : s.now.val + s.keep_ms.val ≤ U64.max := by
        have : ¬ (s.now.val > lim.val) := fun hc => hovf (by scalar_tac)
        have := s.keep_ms.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
      let s' : ArrayLink := { s with neighbours := t_nb }
      refine ⟨s', ?_, rfl, ht_val, fun hgt => by omega, fun _ => rfl⟩
      change (do
        let (_, index_mut_back) ← s.neighbours.to_slice.index_mut_usize at1
        let i ← core.num.U64.MAX - s.keep_ms
        if s.now > i then
          let s2 := index_mut_back n_new
          let t := arrayMutBack s.neighbours s2
          let self1 ← fictionet_layer_link.Link.unheld Mem { s with neighbours := t } s.now
          ok (false, self1)
        else
          let s2 := index_mut_back n_new
          let t := arrayMutBack s.neighbours s2
          ok (false, { s with neighbours := t })) = ok (false, s')
      rw [hmut, Std.bind_ok]
      change (do
        let i ← core.num.U64.MAX - s.keep_ms
        if s.now > i then
          let self1 ← fictionet_layer_link.Link.unheld Mem { s with neighbours := t_nb } s.now
          ok (false, self1)
        else ok (false, { s with neighbours := t_nb })) = ok (false, s')
      rw [hlim, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hovf)]
  by_cases hlt8 : idx.val < 8
  · have hlt_u : idx < 8#usize := by scalar_tac
    have hne_u : idx ≠ 8#usize := fun e => by rw [e] at hlt8; simp at hlt8
    obtain ⟨old, hold_get, hold_ne, hold_addr⟩ := hidx_ok hlt8
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_u)]
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
    have hn0_eq : n0 = old := by
      simp only [Array.val_to_slice] at hn0v
      rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hold_get
      exact hn0v.trans (Option.some.inj hold_get)
    subst hn0_eq
    rw [hn0, Std.bind_ok, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hne_u), Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hne_u)]
    obtain ⟨s', hrun, hfields, hnb_val, hgt, hle⟩ := hwrite idx n0.asked hlt8
    refine ⟨s', hrun, hfields, Or.inr ⟨idx.val, hlt8, n0, n0.asked, hold_get, Or.inr (Or.inl hold_addr),
      fun empty => False.elim (hold_ne empty), fun _ => rfl, fun hc => absurd ⟨hold_ne, hold_addr⟩ hc, hnb_val, hgt, hle⟩⟩
  · have hidx8 : idx = 8#usize := UScalar.eq_of_val_eq (by change idx.val = 8; omega)
    have hnot_lt : ¬ (idx < 8#usize) := by rw [hidx8]; scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), Std.bind_ok,
        ite_eq_left_of_eq_true _ _ (eq_true hidx8)]
    obtain ⟨fp, free_place_spec_post⟩ := free_place_spec s s.now
    have hfp := free_place_spec_post.run
    have hfp_le := free_place_spec_post.le
    have hfp_ok := free_place_spec_post.found
    rw [hfp, Std.bind_ok]
    have hall_ne : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
      intro m hm hmk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      exact hidx_prev j (by rw [hidx8]; exact hj8) _ (List.getElem?_eq_getElem hj) hmk
    by_cases hfp8 : fp = 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfp8), unheld_spec, Std.bind_ok]
      exact ⟨{ s with unheld_since := unheldFrom s.unheld_since s.keep_ms s.now }, rfl, rfl, Or.inl ⟨rfl, rfl, hall_ne⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfp8)]
      have hfp_lt : fp.val < 8 := by
        have : fp.val ≠ 8 := fun e => hfp8 (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨old, hold_get, hold_free⟩ := hfp_ok hfp_lt
      obtain ⟨s', hrun, hfields, hnb_val, hgt, hle⟩ := hwrite fp .Never hfp_lt
      refine ⟨s', hrun, hfields, Or.inr ⟨fp.val, hfp_lt, old, .Never, hold_get, ?_, ?_, ?_, ?_, hnb_val, hgt, hle⟩⟩
      · rcases hold_free with ⟨hk, -⟩ | ⟨-, expired, spaced⟩
        · exact Or.inl hk
        · right; right
          refine ⟨fun held => by omega, ?_⟩
          cases asked : old.asked with
          | Never => trivial
          | At t => simpa [asked, RETRY_MS] using spaced
      · intro _
        rcases hold_free with ⟨-, fresh⟩ | ⟨-, expired, -⟩
        · rw [fresh]
          exact Nat.zero_le _
        · exact expired
      · rintro ⟨hne, heq⟩; exact absurd heq (hall_ne old (List.mem_of_getElem? hold_get) hne)
      · intro _; exact ⟨rfl, hall_ne⟩

theorem destination_v4_none_group_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    fictionet_layer_link.Link.arp_group4 Mem s (core.num.U32.from_be_bytes a) = ok false ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  have ha4 : a.val.length = 4 := a.property
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3 : U8, a.val = [b0, b1, b2, b3] := by
    match h : a.val, ha4 with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  -- Unfold `destination` on `V4 a`
  have hdest_eq : ∃ b_bc b_mc : Bool,
      (b_bc = true ↔ b0 = 255#u8 ∧ b1 = 255#u8 ∧ b2 = 255#u8 ∧ b3 = 255#u8) ∧
      (b_mc = true ↔ b0.val / 16 = 14) ∧
      fictionet_layer_link.Link.destination Mem s (.V4 a) =
        if b_bc then ok (some BROADCAST)
        else if b_mc then ok (some (Std.Array.make 6#usize [1#u8, 0#u8, 94#u8, b1 &&& 127#u8, b2, b3]))
        else (do
          let dst ← fictionet_layer_link.Link.lookup Mem s (core.num.U32.from_be_bytes a) s.now
          if core.option.Option.is_none dst then
            if b3 &&& 3#u8 = 3#u8 then
              let directed ← fictionet_layer_link.Link.broadcast4 Mem s (core.num.U32.from_be_bytes a)
              if directed then ok (some BROADCAST) else ok dst
            else ok dst
          else ok dst) := by
    unfold fictionet_layer_link.Link.destination
    have hidx0 : Std.Array.index_usize a 0#usize = ok b0 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 0#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx1 : Std.Array.index_usize a 1#usize = ok b1 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 1#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx2 : Std.Array.index_usize a 2#usize = ok b2 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 2#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hidx3 : Std.Array.index_usize a 3#usize = ok b3 := by
      obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 3#usize (by scalar_tac))
      rw [hx]; congr 1; simpa [hb] using hxv
    have hsh4_sp : (b0 >>> 4#i32) ⦃ sh4 => sh4.val = b0.val / 16 ⦄ := by
      step as ⟨sh4, hsh4v⟩
      rw [hsh4v, Nat.shiftRight_eq_div_pow]
    obtain ⟨sh4, hsh4, hsh4_val⟩ := LinkStationSend.ok_of_spec hsh4_sp
    refine ⟨(((b0 = 255#u8) && (b1 = 255#u8)) && (b2 = 255#u8)) && (b3 = 255#u8),
      decide (sh4 = 14#u8), by simp, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun h => by rw [← hsh4_val, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hsh4_val, h]; rfl)⟩
    · simp only [hidx0, hidx1, hidx2, hidx3, Std.bind_ok]
      by_cases hbc : (((b0 = 255#u8) && (b1 = 255#u8)) && (b2 = 255#u8)) && (b3 = 255#u8)
      · simp [hbc]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte, hsh4, Std.bind_ok]
        by_cases hmc : sh4 = 14#u8
        · simp [hmc, hidx1, hidx2, hidx3, Std.bind_ok, lift]
        · simp [hmc, lift, Std.bind_ok]
  obtain ⟨b_bc, b_mc, hbc_iff, hmc_iff, hdest_f⟩ := hdest_eq
  rw [hdest_f] at hnone
  have hbc_f : b_bc = false := by
    cases hb' : b_bc
    · rfl
    · rw [hb'] at hnone; simp at hnone
  rw [hbc_f] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  have hmc_f : b_mc = false := by
    cases hm' : b_mc
    · rfl
    · rw [hm'] at hnone; simp at hnone
  rw [hmc_f] at hnone; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
  obtain ⟨dst, dstRead, -⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.lookup_spec Mem s s.neighbours.to_slice
      (by simp [mem_nb_ref, array_as_ref_eq]) (core.num.U32.from_be_bytes a) s.now)
  rw [dstRead, Std.bind_ok] at hnone
  cases dst with
  | some mac =>
    simp [core.option.Option.is_none] at hnone
  | none =>
  have notLimited : a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] := by
    intro heq
    have hb255 : b0 = 255#u8 ∧ b1 = 255#u8 ∧ b2 = 255#u8 ∧ b3 = 255#u8 := by
      rw [hb] at heq; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      exact ⟨UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.2.1),
        UScalar.eq_of_val_eq (congrArg UInt8.toNat heq.2.2.2)⟩
    have := hbc_iff.mpr hb255; rw [hbc_f] at this; cases this
  have notMulticast : _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 := by
    intro h14
    have h0 : b0.val / 16 = 14 := by
      simp only [hb, List.map_cons, _root_.Link.byteAt, List.getD_cons_zero] at h14
      exact h14
    have := hmc_iff.mpr h0; rw [hmc_f] at this; cases this
  refine ⟨notLimited, notMulticast, ?_, ?_⟩
  · let address := core.num.U32.from_be_bytes a
    have asBytes : bytes4 address = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
    have bounded : address.val < 2 ^ 32 := by
      have bound := address.hBounds
      simpa [UScalarTy.numBits] using bound
    have high : _root_.Link.byteAt (bytes4 address) 0 / 16 = address.val / 2 ^ 28 := by
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, LinkStationSend.ofWire_toNat, Wire.byte_val,
        Nat.mod_eq_of_lt (by omega : address.val / 256 ^ 3 < 256)]
      omega
    have lowByte : b3.val = address.val % 256 := by
      have h := congrArg (fun xs : _root_.Link.Bytes => (_root_.Link.byteAt xs 3)) asBytes
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, LinkStationSend.ofWire_toNat,
        Wire.byte_val, hb] at h
      exact h.symm
    have low : (address &&& 3#u32) = 3#u32 → b3 &&& 3#u8 = 3#u8 := by
      intro mask
      have valMask := congrArg UScalar.val mask
      rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at valMask
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, lowByte]
      omega
    obtain ⟨group, read, groupOf⟩ := LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s address)
    change fictionet_layer_link.Link.arp_group4 Mem s address = ok false
    rw [read]
    cases group with
    | false => rfl
    | true =>
      rcases groupOf.mp rfl with multi | limited | ⟨mask, listed⟩
      · exact False.elim (notMulticast (by rw [← asBytes, high, multi]))
      · exact False.elim (notLimited (by rw [← asBytes, limited]; decide))
      · have test : b3 &&& 3#u8 = 3#u8 := low mask
        obtain ⟨directed, broadcastRead, broadcastOf⟩ :=
          LinkStationSend.ok_of_spec (LinkStationSend.broadcast4_spec Mem s address)
        have directedTrue : directed = true := broadcastOf.mpr (.inr ⟨mask, listed⟩)
        subst directed
        change fictionet_layer_link.Link.broadcast4 Mem s address = ok true at broadcastRead
        simp [core.option.Option.is_none, test, address, broadcastRead, Std.bind_ok] at hnone
  · unfold fictionet_layer_link.Link.lookup at dstRead
    obtain ⟨idx, place_of_post⟩ := place_of_spec s (core.num.U32.from_be_bytes a)
    have hidx := place_of_post.run
    have hidx_le := place_of_post.idx_le
    have hidx_ok := place_of_post.found
    have hidx_prev := place_of_post.none_before
    rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok] at dstRead
    intro n hn haddr ⟨hmr, hmu⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    by_cases hlt8 : idx.val < 8
    · obtain ⟨n0, hn0_get, hn0_ne, hn0_addr⟩ := hidx_ok hlt8
      rw [hn0_get] at dstRead
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn0_get; exact Option.some.inj hn0_get
        rw [hmj] at hmr hmu
        simp only [hmr, hmu, and_self, decide_true, ↓reduceIte, mem_nb_ref, array_as_ref_eq, Std.bind_ok] at dstRead
        obtain ⟨x, hx, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
        rw [hx, Std.bind_ok, ok.injEq] at dstRead; cases dstRead
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn0_get
          (by rw [hmr]; decide) hn0_ne (haddr.trans hn0_addr.symm)
    · exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmr]; decide) haddr

theorem destination_v4_none_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  obtain ⟨limited, multicast, -, held⟩ := destination_v4_none_group_spec s a hnodup hnone
  exact ⟨limited, multicast, held⟩

/-- What `header_v4_spec` gives about `o`. -/
structure HeaderV4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize) (o : fictionet_core.layer.Sending fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal) : Prop where
  run : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok o
  now_case : (∀ hd, o = .Now hd → hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
      ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
        ∃ out' q_step,
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s, out') ∧
          out'.length = out.length ∧
          out'.val.drop 14 = out.val.drop 14 ∧
          _root_.Link.Calls.Step c q
            (.station (.send ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
              ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))) q_step ∧
          q_step = q)
  later_case : (o = .Later →
      (s.addresses_len.val > 0 ∨ ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val) ∧
      core.num.U32.from_be_bytes a ≠ core.num.U32.MAX ∧
      (core.num.U32.from_be_bytes a).val / 2 ^ 28 ≠ 14 ∧
      ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
        ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
  never_case : (∀ f, o = .Never f →
      ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).above) = [.sendRequest (a.val.map _root_.Link.ofWire) rq.bytes.val] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).up) = [.sendRefused (readSendRefusal f)] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
        (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        StateInv c s q')

theorem header_v4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hhop : rq.next_hop = .V4 a) :
    ∃ o, HeaderV4SpecPost c s q rq a o := by
  have heth := LinkStationSend.header_eth Mem s rq a inv.medium hhop
  have ha4 : a.val.length = 4 := a.property
  obtain ⟨r, er, hr⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.destination_v4_spec Mem s s.neighbours.to_slice (by simp [mem_nb_ref, array_as_ref_eq]) a)
  by_cases hbig : rq.bytes > MTU
  · refine ⟨.Never .TooLarge, { run := ?_, now_case := (fun _ h => by cases h),
                                later_case := (fun h => by cases h), never_case := fun f hf => ?_ }⟩
    · rw [heth, ite_eq_left_of_eq_true _ _ (eq_true hbig)]
    cases hf
    have hgt : _root_.Link.Eth.maxClientData < rq.bytes.val := by
      have : rq.bytes.val > MTU.val := by scalar_tac
      simp [MTU, _root_.Link.Eth.maxClientData] at this ⊢; exact this
    have href : _root_.Link.Calls.SendRefusable c.station.timeout q (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge :=
      Or.inl ⟨rfl, Or.inl ⟨by simp [ha4], hgt⟩⟩
    have hstep : _root_.Link.Calls.Step c q (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge) q :=
      ⟨href, rfl⟩
    exact ⟨[.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge], q,
      show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep,
      rfl, rfl, rfl, rfl, fun e he => by simp at he; subst he; exact Or.inl rfl, inv⟩
  · have hle_mtu : rq.bytes.val ≤ 1500 := by
      have : ¬ (rq.bytes.val > MTU.val) := fun hc => hbig (by scalar_tac)
      simp [MTU] at this; omega
    cases r with
    | some dst =>
      refine ⟨.Now ⟨HEADER, (), MIN_FRAME⟩, { run := ?_, now_case := (fun hd hhd => ?_),
                                              later_case := (fun h => by cases h),
                                              never_case := (fun _ h => by cases h) }⟩
      · rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]
        rfl
      cases hhd
      refine ⟨rfl, fun now out hroom hsz => ?_⟩
      have hfits : out.length ≤ 1514 := by simp [HEADER, Slice.length] at hroom hsz ⊢; omega
      have hind : (s.address.val.getD 0 0#u8).val % 2 = 0 := by
        have h1 : _root_.Link.Eth.isGroup (macOf s.address) = false := by
          rw [← inv.station_mac]; exact c.station.recog.station_individual
        have h0 : (macOf s.address)[0] = _root_.Link.ofWire (s.address.val.getD 0 0#u8) := by
          simp [macOf]
        unfold _root_.Link.Eth.isGroup at h1
        rw [h0] at h1
        change ((_root_.Link.ofWire (s.address.val.getD 0 0#u8)).toNat % 2 == 1) = false at h1
        rw [LinkStationSend.ofWire_toNat] at h1
        simp only [beq_eq_false_iff_ne] at h1
        omega
      have hcache : ∀ n ∈ s.neighbours.to_slice.val, n.kept = .Resolved → s.now.val < n.until.val →
          ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
            (⟨_root_.Link.Eth.etherTypeIPv4, b.val.map _root_.Link.ofWire, n.link.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Entry) ∈ q.arp.fresh c.station.timeout := by
        intro n hn hmr hmu b hb
        rw [Array.val_to_slice] at hn
        obtain ⟨t0, ht0_mem, hunt⟩ := inv.nb_resolved_in_table n hn hmr hmu
        rw [_root_.Link.Station.State.fresh, List.mem_map]
        refine ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0),
          List.mem_filter.mpr ⟨ht0_mem, ?_⟩, ?_⟩
        · have h1 : n.until.val ≤ t0 + s.keep_ms.val := hunt ▸ min_le_right _ _
          rw [inv.clock_eq, inv.station_timeout]
          exact decide_eq_true (by omega)
        · rw [← hb, bytes4_from_be_bytes]; rfl
      have hans : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq =
          ok (.Now ⟨HEADER, (), MIN_FRAME⟩) := by
        rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]; rfl
      obtain ⟨out', hwrap, -, -, hlen', hdrop', hsends⟩ :=
        LinkStationSend.wrap_sends Mem s s.neighbours.to_slice (by simp [mem_nb_ref, array_as_ref_eq])
          now rq a out (q.station c).st (q.arp.fresh c.station.timeout) ⟨HEADER, (), MIN_FRAME⟩
          inv.medium hhop hans hroom hfits inv.station_hrd inv.station_hw hind hcache
      have sends : _root_.Link.Eth.SendsIpv4 (q.station c).st (q.arp.fresh c.station.timeout)
          ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
          (.frame ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          (q.station c).isIpv4Broadcast := by
        obtain ⟨ethernet, dst, src, source, destination, encoded⟩ := hsends
        refine ⟨ethernet, dst, src, source, ?_, by simpa [MIN_FRAME] using encoded⟩
        rcases destination with resolved | ⟨broadcast, mac⟩ | multicast
        · exact Or.inl resolved
        · exact Or.inr (Or.inl ⟨stationBroadcast4 inv.station_broadcasts broadcast, mac⟩)
        · exact Or.inr (Or.inr multicast)
      refine ⟨out', q, hwrap, hlen', hdrop', ?_, rfl⟩
      refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨sends, rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
    | none =>
      have hbytes_a : bytes4 (core.num.U32.from_be_bytes a) = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
      obtain ⟨hne_bc_arr, hne_mc_arr, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup er
      obtain ⟨failed, failedRead, reflects⟩ := resolution_failed4_read s a
      cases failed with
      | true =>
        have live := reflects.mp rfl
        refine ⟨.Never .LocalNetwork, { run := ?_, now_case := (fun _ h => by cases h),
                                        later_case := (fun h => by cases h), never_case := fun f hf => ?_ }⟩
        · rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unheld_live_spec, Std.bind_ok]
          rw [failedRead, Std.bind_ok]
          try rfl
        cases hf
        obtain ⟨es, q', refusal⟩ :=
          header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inl live)
        exact ⟨es, q', refusal.runs, refusal.below_out, refusal.above_out, refusal.up_out,
          refusal.down_out, refusal.time_ok, refusal.inv⟩
      | false =>
      by_cases hcond : ((decide (s.addresses_len = 0#usize) &&
          decide (¬ (match s.unheld_since with | .Never => false | .At u => decide (s.now.val < u.val + s.keep_ms.val)) = true)) = true)
      · have ⟨h0, hnot_live⟩ : s.addresses_len = 0#usize ∧
            (∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨hcond.1, fun u hu => ?_⟩
          rw [hu] at hcond
          have := hcond.2
          simp only [decide_eq_true_eq, not_lt] at this
          exact this
        refine ⟨.Never .LocalNetwork, { run := ?_, now_case := (fun _ h => by cases h),
                                        later_case := (fun h => by cases h), never_case := fun f hf => ?_ }⟩
        · rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unheld_live_spec, Std.bind_ok]
          rw [failedRead, Std.bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        cases hf
        obtain ⟨es, q', refusal⟩ :=
          header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inr ⟨h0, hnot_live⟩)
        exact ⟨es, q', refusal.runs, refusal.below_out, refusal.above_out, refusal.up_out,
          refusal.down_out, refusal.time_ok, refusal.inv⟩
      · have hpos_or_live : s.addresses_len.val > 0 ∨
            ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val := by
          by_cases h0 : s.addresses_len = 0#usize
          · right
            cases hu : s.unheld_since with
            | Never => exfalso; apply hcond; simp [h0, hu]
            | At u =>
              by_cases hlive : s.now.val < u.val + s.keep_ms.val
              · exact ⟨u, rfl, hlive⟩
              · exfalso; apply hcond; simp [h0, hu, hlive]
          · left
            have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
            omega
        refine ⟨.Later, { run := ?_, now_case := (fun _ h => by cases h), later_case := fun _ => ?_,
                          never_case := (fun _ h => by cases h) }⟩
        · rw [heth, ite_eq_right_of_eq_false _ _ (eq_false hbig), er, Std.bind_ok]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unheld_live_spec, Std.bind_ok]
          rw [failedRead, Std.bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        refine ⟨hpos_or_live, ?_, ?_, hnot_held⟩
        · intro heq; apply hne_bc_arr; rw [← hbytes_a, heq]; decide
        · intro h14; apply hne_mc_arr
          rw [← hbytes_a]
          have ha_lt : (core.num.U32.from_be_bytes a).val < 2 ^ 32 := by
            have := (core.num.U32.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; exact this
          have hdiv : (core.num.U32.from_be_bytes a).val / 256 ^ 3 < 256 := by omega
          simp only [_root_.Link.byteAt, bytes4, Wire.beBytes, List.map_cons, List.getD_cons_zero]
          change (Wire.byte ((core.num.U32.from_be_bytes a).val / 256 ^ 3)).val / 16 = 14
          rw [Wire.byte_val, Nat.mod_eq_of_lt hdiv]; omega

end LinkLayerArp
