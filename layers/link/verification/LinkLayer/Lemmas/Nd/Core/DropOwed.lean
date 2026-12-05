import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `owedArps_filter_nd_only`, `owedNds_filter_nd_only`, `drop_owed_na_loop_spec`, `drop_owed_na_spec`, `drop_owed_na_to_loop_spec`, `drop_owed_na_to_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem owedArps_filter_nd_only (l : List Owed) (p : ndwire.NdOut → Bool) :
    owedArps (l.filter fun | .Arp _ => true | .Nd out => p out) = owedArps l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Arp a =>
      simp only [List.filter_cons, ↓reduceIte, owedArps, List.filterMap_cons]
      exact congrArg (List.cons a) ih
    | Nd out =>
      simp only [List.filter_cons]
      by_cases h : p out = true
      · simp only [h, ↓reduceIte, owedArps, List.filterMap_cons]; exact ih
      · simp only [h, ↓reduceIte, owedArps, List.filterMap_cons]; exact ih

theorem owedNds_filter_nd_only (l : List Owed) (p : ndwire.NdOut → Bool) :
    owedNds (l.filter fun | .Arp _ => true | .Nd out => p out) = (owedNds l).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Arp a =>
      simp only [List.filter_cons, ↓reduceIte, owedNds, List.filterMap_cons]
      exact ih
    | Nd out =>
      simp only [List.filter_cons, owedNds, List.filterMap_cons]
      by_cases h : p out = true
      · simp only [h, ↓reduceIte, List.filterMap_cons]; exact congrArg (List.cons out) ih
      · simp only [h, ↓reduceIte]; exact ih

theorem drop_owed_na_loop_spec (addr : U128) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      let keep : Owed → Bool := fun
        | .Arp _ => true
        | .Nd out => match out.header with
            | .NeighborAdvertisement _ _ _ target => target != addr
            | _ => true
      ∃ s' : ArrayLink,
        discovery.Link.drop_owed_na_loop Mem s addr 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
          ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val).filter keep := by
  intro m
  induction m with
  | zero =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    exact ⟨s, rfl, rfl, hs, le_refl _, by rw [hdrop, htake]; simp⟩
  | succ m ih =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), hitem_eq]
    have hdrop_match :
        (match item with
          | Owed.Arp _ => ok false
          | Owed.Nd out => match out.header with
              | .RouterSolicitation => ok false
              | .RouterAdvertisement _ _ _ _ _ _ => ok false
              | .NeighborSolicitation _ => ok false
              | .NeighborAdvertisement _ _ _ target => ok (decide (target = addr))
              | .Redirect _ _ => ok false) = ok (!keep item) := by
      cases item with
      | Arp a => rfl
      | Nd out =>
        cases hhdr : out.header with
        | NeighborAdvertisement _ _ _ target =>
          by_cases h : target = addr <;> simp [keep, hhdr, h]
        | RouterSolicitation | RouterAdvertisement _ _ _ _ _ _ | NeighborSolicitation _ | Redirect _ _ =>
          simp [keep, hhdr]
    have h1v : (1#usize).val = 1 := rfl
    by_cases hkeep : keep item = true
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ := ih s k1 hs hlen (by omega) (by omega)
      refine ⟨s', ?_, hs'_eq, hs'_st, hs'_le, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep, hk1, hs']
      · rw [hs'_ring, hk1e, List.take_succ_eq_append_getElem (by omega), hitem_eq, hdrop_cons, List.filter_cons, hkeep]
        simp [keep, List.append_assoc]
    · have hkeep_f : keep item = false := Bool.eq_false_iff.mpr hkeep
      obtain ⟨item', s1, pop_owed_post⟩ :=
        pop_owed_spec s k hs hlen (by omega)
      have hpop := pop_owed_post.run
      have hs1_st := pop_owed_post.owed_start_lt
      have hs1_len := pop_owed_post.owed_len_dec
      have hs1_eq := pop_owed_post.frame
      have hsplit := pop_owed_post.split
      have hs1_ring := pop_owed_post.ring
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
        ih s1 k hs1_st (by omega) (by omega) (by omega)
      refine ⟨s', ?_, ?_, hs'_st, by omega, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep_f, hpop, hs']
      · rw [hs'_eq, hs1_eq]
      · rw [hs'_ring, hs1_ring]
        have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
          rw [List.length_take, hrl]; omega
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
            List.drop_append, htl, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            hdrop_cons, List.filter_cons, hkeep_f]
        rfl

theorem drop_owed_na_spec (s : ArrayLink) (addr : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    let keep : Owed → Bool := fun
      | .Arp _ => true
      | .Nd out => match out.header with
          | .NeighborAdvertisement _ _ _ target => target != addr
          | _ => true
    ∃ s', discovery.Link.drop_owed_na Mem s addr = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter keep := by
  intro keep
  unfold discovery.Link.drop_owed_na
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
    drop_owed_na_loop_spec addr s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
  rw [hs', Std.bind_ok]
  exact ⟨s', rfl, hs'_eq, hs'_st, hs'_le, by simpa using hs'_ring⟩

theorem drop_owed_na_to_loop_spec (dst : U128) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      let keep : Owed → Bool := fun
        | .Arp _ => true
        | .Nd out => !((out.destination == dst) && (out.destination != nd.ALL_NODES))
      ∃ s' : ArrayLink,
        discovery.Link.drop_owed_na_to_loop Mem s dst 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
          ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val).filter keep := by
  intro m
  induction m with
  | zero =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_to_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    exact ⟨s, rfl, rfl, hs, le_refl _, by rw [hdrop, htake]; simp⟩
  | succ m ih =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_to_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), hitem_eq]
    have hdrop_match :
        (match item with
          | Owed.Arp _ => ok false
          | Owed.Nd out => ok ((decide (out.destination = dst)) && (out.destination != nd.ALL_NODES))) =
        ok (!keep item) := by
      cases item with
      | Arp a => rfl
      | Nd out =>
        simp only [keep, Bool.not_not, ok.injEq]
        congr 1
        by_cases h : out.destination = dst <;> simp [h]
    have h1v : (1#usize).val = 1 := rfl
    by_cases hkeep : keep item = true
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ := ih s k1 hs hlen (by omega) (by omega)
      refine ⟨s', ?_, hs'_eq, hs'_st, hs'_le, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep, hk1, hs']
      · rw [hs'_ring, hk1e, List.take_succ_eq_append_getElem (by omega), hitem_eq, hdrop_cons, List.filter_cons, hkeep]
        simp [keep, List.append_assoc]
    · have hkeep_f : keep item = false := Bool.eq_false_iff.mpr hkeep
      obtain ⟨item', s1, pop_owed_post⟩ :=
        pop_owed_spec s k hs hlen (by omega)
      have hpop := pop_owed_post.run
      have hs1_st := pop_owed_post.owed_start_lt
      have hs1_len := pop_owed_post.owed_len_dec
      have hs1_eq := pop_owed_post.frame
      have hsplit := pop_owed_post.split
      have hs1_ring := pop_owed_post.ring
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
        ih s1 k hs1_st (by omega) (by omega) (by omega)
      refine ⟨s', ?_, ?_, hs'_st, by omega, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep_f, hpop, hs']
      · rw [hs'_eq, hs1_eq]
      · rw [hs'_ring, hs1_ring]
        have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
          rw [List.length_take, hrl]; omega
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
            List.drop_append, htl, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            hdrop_cons, List.filter_cons, hkeep_f]
        rfl

theorem drop_owed_na_to_spec (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    let keep : Owed → Bool := fun
      | .Arp _ => true
      | .Nd out => !((out.destination == dst) && (out.destination != nd.ALL_NODES))
    ∃ s', discovery.Link.drop_owed_na_to Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter keep := by
  intro keep
  unfold discovery.Link.drop_owed_na_to
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
    drop_owed_na_to_loop_spec dst s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
  rw [hs', Std.bind_ok]
  exact ⟨s', rfl, hs'_eq, hs'_st, hs'_le, by simpa [keep] using hs'_ring⟩

/-- What `fail_resolution6_room` gives about `s'`, `dl`. -/
structure FailResolution6RoomPost (s : ArrayLink) (now : U64) (address : U128) (place : Usize) (n : nd.Neighbour6) (s' : ArrayLink) (dl : Aeneas.Std.U64) : Prop where
  run : discovery.Link.fail_resolution6 Mem s now address = ok s'
  deadline_val : dl.val = min (min U64.max (now.val + UNREACHABLE_MS.val)) (U64.max - 1)
  deadline_lt : dl.val < U64.max
  frame : s' = { s with
      nd := { s.nd with cache := s'.nd.cache }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  cache_val : s'.nd.cache.val = s.nd.cache.val.set place.val { n with deadline := dl, failed := true }
  due : s'.due = (if dl < s.due then dl else s.due)
  len_eq : s'.owed_up_len.val = s.owed_up_len.val + 1
  up_ring : ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [OwedUp.Unreachable address]
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  owed_ring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter (fun
        | .Arp _ => true
        | .Nd out => !((out.destination == address) && (out.destination != nd.ALL_NODES)))

/-- `fail_resolution6` with room in the upward queue: it queues the
unreachable notice, drops the advertisements waiting on the neighbour, marks
the neighbour's row failed with the cooldown deadline (`UNREACHABLE_MS`
from `now`) and schedules that deadline. -/
theorem fail_resolution6_room (s : ArrayLink) (now : U64) (address : U128)
    (hst : s.owed_up_start.val < 32) (hroom : s.owed_up_len.val < 32)
    (hos : s.owed_start.val < 8) (hol : s.owed_len.val ≤ 8)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (haddr : n.address = address) (hnz : address ≠ 0#u128)
    (hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address) :
    ∃ s' dl, FailResolution6RoomPost s now address place n s' dl := by
  have hrun : discovery.Link.fail_resolution6 Mem s now address = _ := discovery.Link.fail_resolution6.eq_1 ..
  rw [up_capacity_spec, Std.bind_ok] at hrun
  obtain ⟨s1, queue_up_post⟩ :=
    queue_up_spec s (OwedUp.Unreachable address) 32#usize hst (by decide) hroom
  have hs1_len := queue_up_post.len_eq
  have hs1_eq := queue_up_post.frame
  have hs1_ring := queue_up_post.ring
  simp only [queue_up_post.run, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at hrun
  have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧ s1.nd = s.nd := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s2, hs2, hs2_eq, hs2_st, hs2_len, hs2_ring⟩ :=
    drop_owed_na_to_spec s1 address (by rw [hs1_owed.2.1]; exact hos) (by rw [hs1_owed.2.2.1]; exact hol)
  rw [hs2, Std.bind_ok] at hrun
  have hnd2 : s2.nd = s.nd := by rw [hs2_eq]; exact hs1_owed.2.2.2
  obtain ⟨idx, place_post⟩ := place_spec s2.nd address
  have hle := place_post.idx_le
  have hlt := place_post.found
  have hne := place_post.no_dup
  have hidx_v : idx.val = place.val := by
    rw [hnd2] at hlt hne
    by_contra hneq
    rcases Nat.lt_or_gt_of_ne hneq with h | h
    · obtain ⟨_, nb, hnb, hnba⟩ := hlt (by omega)
      exact hfirst idx.val h nb hnb hnba
    · exact hne hnz place.val h n hn haddr
  have hidx_lt : idx < 8#usize := by
    have : idx.val < 8 := by omega
    exact this
  rw [place_post.run, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hidx_lt)] at hrun
  obtain ⟨dl, hdl, hdlv, hdl_lt⟩ := active_at_val (core.num.U64.saturating_add now UNREACHABLE_MS)
  simp only [lift, Std.bind_ok, hdl, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair] at hrun
  have hidx_len : idx.val < s2.nd.cache.val.length := by rw [cache_len_8]; omega
  obtain ⟨⟨n1, back⟩, hmut, hn1v, hback⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s2.nd.cache.to_slice idx (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
  have hn1 : n1 = n := by
    simp only [Array.val_to_slice] at hn1v
    have hget2 : s2.nd.cache.val[idx.val]? = some n := by rw [hnd2, hidx_v]; exact hn
    have h := List.getElem?_eq_getElem hidx_len
    rw [hget2] at h
    rw [hn1v]; exact (Option.some.inj h).symm
  simp only [hmut, Std.bind_ok, uncurry_apply_pair, schedule_spec] at hrun
  subst hn1
  let t : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache (back { n1 with deadline := dl, failed := true })
  have ht_val : t.val = s.nd.cache.val.set place.val { n1 with deadline := dl, failed := true } := by
    have hb : (back { n1 with deadline := dl, failed := true }).val =
        s2.nd.cache.val.set idx.val { n1 with deadline := dl, failed := true } := by
      rw [hback, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s2.nd.cache _ (by rw [hb, List.length_set, cache_len_8]; rfl), hb, hnd2, hidx_v]
  have hs2_f : s2.owed_up = s1.owed_up ∧ s2.owed_up_start = s1.owed_up_start ∧ s2.owed_up_len = s1.owed_up_len ∧
      s2.now = s.now ∧ s2.due = s.due := by
    rw [hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨_, dl, { run := hrun, deadline_val := ?_, deadline_lt := hdl_lt, frame := ?_, cache_val := ht_val,
                   due := ?_, len_eq := ?_, up_ring := ?_, owed_start_lt := ?_, owed_len_le := ?_,
                   owed_ring := ?_ }⟩
  · rw [hdlv, u64_saturating_add_val]
  · rw [hs2_eq, hs1_eq]
  · simp only [hs2_f.2.2.2.2]
  · simp only [hs2_f.2.2.1, hs1_len]
  · simp only [hs2_f.1, hs2_f.2.1, hs2_f.2.2.1]; exact hs1_ring
  · exact hs2_st
  · rw [← hs1_owed.2.2.1]; exact hs2_len
  · rw [hs2_ring, hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]

/-- `apply6` for an exhausted INCOMPLETE entry (RFC 4861 section 7.3.3: address
resolution failed). With room in the upward queue the link queues the
unreachable notice, drops the advertisements waiting on the neighbour and
keeps the row hidden while its cooldown runs; the model deletes the entry,
which the hidden row stands for. With the queue full nothing changes. -/
theorem apply6_unreach_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) (hrc : n.entry.reach = .Incomplete) (hwn : n.want_ns = .Nothing)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let acts : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
    ∃ s', discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      ((s.owed_up_len.val < 32 ∧
          StateInv c s' (apply6FailureQBase s q n.address m)) ∨
        (¬ s.owed_up_len.val < 32 ∧ s' = s)) := by
  intro acts
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj nb hnb heq
    exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (heq ▸ hnz) hnz heq
  have hother : ∀ j < 8, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn (heq ▸ hnz) hnz heq
  have hexec_of : ∀ s', discovery.Link.fail_resolution6 Mem s s.now n.address = ok s' →
      discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s' := by
    intro s' h
    unfold discovery.Link.apply6
    simp only [acts, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact h
  by_cases hroom : s.owed_up_len.val < 32
  swap
  · exact ⟨s, hexec_of s (fail_resolution6_full s s.now n.address hroom), rfl, le_refl _, Or.inr ⟨hroom, rfl⟩⟩
  obtain ⟨s', dl, fail_resolution6_room_post⟩ :=
    fail_resolution6_room s s.now n.address inv.owed_up_start_lt hroom inv.owed_start_lt inv.owed_len_le
      place hpl n hn rfl hnz hfirst
  have hfr := fail_resolution6_room_post.run
  have hdl := fail_resolution6_room_post.deadline_val
  have hdl_lt := fail_resolution6_room_post.deadline_lt
  have hs'_eq := fail_resolution6_room_post.frame
  have hcache' := fail_resolution6_room_post.cache_val
  have hdue' := fail_resolution6_room_post.due
  have hulen' := fail_resolution6_room_post.len_eq
  have hupring' := fail_resolution6_room_post.up_ring
  have hos' := fail_resolution6_room_post.owed_start_lt
  have hol' := fail_resolution6_room_post.owed_len_le
  have hring' := fail_resolution6_room_post.owed_ring
  have hdue_le : s'.due.val ≤ s.due.val := by
    rw [hdue']; split_ifs with h
    · have : dl.val < s.due.val := h; omega
    · exact le_refl _
  refine ⟨s', hexec_of s' hfr, by rw [hs'_eq], hdue_le, Or.inl ⟨hroom, ?_⟩⟩
  -- The model after the failure.
  let q_base := apply6FailureQBase s q n.address m
  let x : nd.Neighbour6 := { n with deadline := dl, failed := true }
  have hq_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
    rw [cache_of_mem inv hn_mem hnz, hlive]; rfl
  have hu_t : (readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).contains
      .addressUnreachable = true := by rw [readActions_contains_unreach]; rfl
  have hsol_nil : ((readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).filter
      fun x => x == .multicastNs || x == .unicastNs) = [] := by rw [readActions_filter_solicit]; rfl
  have haddr_ne_all : n.address ≠ nd.ALL_NODES := by
    intro heq; apply hn_nm; rw [heq]; simp [nd.ALL_NODES, fictionet_proto_link.ndp.ALL_NODES]
  have hqb_cache : ∀ a, q_base.nd.cache a = if a = ip6Of n.address then none else q.nd.cache a := by
    intro a; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hqb_since : ∀ a, a ≠ ip6Of n.address → q_base.nd.since a = q.nd.since a := by
    intro a ha; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have hqb_sent : ∀ a, a ≠ ip6Of n.address → q_base.nd.sent a = q.nd.sent a := by
    intro a ha; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    by_cases hjp : j = place.val
    · subst hjp
      have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
    · exact absurd ha (hother j hj8 hjp _ (List.getElem?_eq_getElem hj))
  have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of n.address := by
    intro p hp heq
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp hp)
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn' : nb.want_ns <;> simp only [readSolicit, hwn', Option.map_none, Option.map_some] at hfp
      · cases hfp
      all_goals
        cases hfp
        have ha : nb.address = n.address := ip6Of_inj heq
        rw [huniq nb hnb ha, hwn] at hwn'; cases hwn'
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
    simp only [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hsol_nil, List.map_nil, List.append_nil]
    rw [List.filter_eq_self]
    intro p hp; simp [hq_not_ns p hp]
  -- The owed rings.
  obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
  have hdrop0_m : ∀ x ∈ dropped0, m = true :=
    fun x hx => missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx
  have harps' : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring', owedArps_filter_nd_only]
  have hnds' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter
        (fun out => !(decide (out.destination = n.address) && decide (out.destination ≠ nd.ALL_NODES))) := by
    rw [hring', owedNds_filter_nd_only]
    congr 1; funext out
    by_cases h1 : out.destination = n.address
    · rw [h1]; simp [haddr_ne_all]
    · simp [h1]
  let p_sol : _root_.Link.Calls.Solicited → Bool :=
    fun sol => !(sol.ip.src == ip6Of n.address && !_root_.Link.Nd.isUnspecified sol.ip.src)
  have hlive' : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (live0.filter p_sol) := by
    rw [hnds']
    refine list_forall2_filter hlive0 fun out sol hrel => ?_
    dsimp only [p_sol]
    by_cases hdst : out.destination = n.address
    · have hne : out.destination ≠ nd.ALL_NODES := hdst ▸ haddr_ne_all
      obtain ⟨hnu, hsrc⟩ := ndNaRel_non_allNodes_src hrel hne
      rw [hdst] at hsrc
      simp only [hdst, decide_true, haddr_ne_all, ne_eq, not_false_eq_true, Bool.and_self,
        Bool.not_true, ← hsrc, beq_self_eq_true]
      rw [hsrc, hnu]; rfl
    · simp only [hdst, decide_false, Bool.false_and, Bool.not_false]
      symm; rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hu : _root_.Link.Nd.isUnspecified sol.ip.src = true
      · exact Or.inr (by simp [hu])
      · left; intro heq
        have h3 := hrel.destination_eq
        dsimp only [ndNaReplyOf, _root_.Link.Nd.Host.naReply] at h3
        have hnu : ¬ sol.ip.src = _root_.Link.Nd.unspecified := by
          intro h; apply hu; rw [h]; decide
        simp only [hnu, ↓reduceIte] at h3
        exact hdst (ip6Of_inj (h3.trans heq))
  have hperm' : q_base.nd.owedNa.Perm (dropped0.filter p_sol ++ live0.filter p_sol) := by
    have hna : q_base.nd.owedNa = q.nd.owedNa.filter p_sol := by
      simp only [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        hu_t, ↓reduceIte, p_sol]
    rw [hna, ← List.filter_append]
    exact List.Perm.filter p_sol hperm0
  have hup_eq : q_base.nd.owedUp =
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp := by
    have hst' : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
    rw [hupring', List.map_append, ← inv.owed_up_eq]
    have hlen : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq]; simp [ringElems]
    simp only [q_base, apply6FailureQBase, apply6QBase, acts, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hu_t, ↓reduceIte, _root_.Link.Calls.pushOwedUp, readOwedUp, ip6Of_toList, List.map_cons, List.map_nil]
    simp [hlen] <;> omega
  -- The new cache.
  have hx_addr : x.address = n.address := rfl
  have hcache_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
      s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
    intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    rw [hcache'] at hn1 hn2
    by_cases hi0 : i = place.val
    · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hn1; cases hn1
      rw [List.getElem?_set_ne hij] at hn2
      exact Ne.symm (hother j hj (Ne.symm hij) n2 hn2)
    · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
      by_cases hj0 : j = place.val
      · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hn2; cases hn2
        exact hother i hi hi0 n1 hn1
      · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
        exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
  have hn_el : s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl) = n := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : place.val < s.nd.cache.val.length)
    rw [hn] at h; exact Option.some.inj h.symm
  have hact' : activeCount s'.nd.cache.val < 8 := by
    rw [hcache']
    have h := activeCount_set s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
    have hinv_a := inv.active_count_lt
    dsimp only at h
    simp only [x, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at h ⊢
    split_ifs at h <;> omega
  have hcache_eq' : ∀ a, q_base.nd.cache a =
      (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) := by
    intro a
    rw [hcache', cache_find?_set_other s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
      (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi)
        (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
      (fun _ j hj hne nb hnb => hother j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a, hn_el, hqb_cache]
    by_cases ha : a = ip6Of n.address
    · simp [ha, x, hnz]
    · have ha' : ¬ (a = ip6Of x.address) := ha
      simp only [ha, ↓reduceIte, ha', and_false]
      exact inv.cache_eq a
  have hmem_set : ∀ nb ∈ s'.nd.cache.val, nb = x ∨ (nb ∈ s.nd.cache.val ∧ nb.address ≠ n.address ∨ nb.address = 0#u128) := by
    intro nb hnb
    rw [hcache'] at hnb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
    by_cases hjp : j = place.val
    · subst hjp; left; exact List.getElem_set_self _
    · right
      rw [List.getElem_set_ne (Ne.symm hjp)]
      by_cases hz : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address = 0#u128
      · exact Or.inr hz
      · exact Or.inl ⟨List.getElem_mem _, hother j hj8 hjp _ (List.getElem?_eq_getElem _)⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  rw [hs'_eq]
  exact
    { hinv_m with
      owed_start_lt := hos'
      owed_len_le := Nat.le_trans hol' inv.owed_len_le
      owed_arp_rel := by dsimp only; rw [harps']; exact inv.owed_arp_rel
      owed_nd_rel := by
        refine ⟨dropped0.filter p_sol, live0.filter p_sol, hperm',
          fun x hx => Or.inl (hdrop0_m x (List.mem_of_mem_filter hx)), ?_⟩
        have hcongr : ∀ out sol, NdNaRel c q s.address out sol →
            NdNaRel c (apply6FailureQBase s q n.address m) s.address out sol :=
          fun out sol hrel => ndNaRel_congr hrel rfl rfl (fun a => by
            have h := hqb_cache a
            split_ifs at h
            · exact Or.inl h
            · exact Or.inr h)
        exact hlive'.imp (fun a b hab => hcongr a b hab)
      owed_up_len_le := by show s'.owed_up_len.val ≤ 32; omega
      owed_up_eq := by
        have hst : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
        show q_base.nd.owedUp = (ringElems s'.owed_up.val s.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp
        rw [← hst]; exact hup_eq
      active_count_lt := hact'
      cache_nodup := hcache_nodup'
      cache_nonmcast := by
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · exact hn_nm
        · exact inv.cache_nonmcast nb hm' hnbz
        · exact absurd hz hnbz
      cache_eq := hcache_eq'
      cache_fields := by
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', hne⟩ | hz
        · obtain ⟨-, c2, -, c4, c5, c6, c7, c8, -, c10⟩ := hn_cf
          exact ⟨fun h => by simp [x] at h, c2, fun h => by simp [x] at h, c4, c5, c6, c7, c8,
            fun h => by simp [x] at h, c10⟩
        · have hne_ip : ip6Of nb.address ≠ ip6Of n.address := fun e => hne (ip6Of_inj e)
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := inv.cache_fields nb hm' hnbz
          exact ⟨fun h => (c1 h).trans (hqb_since _ hne_ip).symm, c2,
            fun h => (c3 h).trans (hqb_sent _ hne_ip).symm, c4, c5, c6, c7, c8, c9, c10⟩
        · exact absurd hz hnbz
      cache_failed := by
        intro nb hnb
        have hnb' : nb ∈ s.nd.cache.val.set place.val x := by rw [← hcache']; exact hnb
        exact cacheFailed_set _ _ x inv.cache_failed (fun _ _ => ⟨hrc, hwn, hdl_lt⟩) nb hnb'
      nd_cooldown := by
        change NdCooldownInv s'.nd.cache.val s.now.val q_base.nd
        rw [hcache']
        refine NdCooldownInv.update (key := n.address)
          (expiry := some (min (2 ^ 64 - 2) (s.now.val + 3000))) inv.nd_cooldown hn ?_ ?_ ?_ ?_ ?_
        · intro i row hrow same
          obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
          by_contra different
          exact hother i (by simpa [cache_len_8] using hi) different row hrow same
        · intro _ different
          exact (different rfl).elim
        · intro _ different
          exact (different rfl).elim
        · exact apply6FailureQBase_failedUntil s q n.address m
        · intro d _
          have hdl' : dl.val = min (2 ^ 64 - 2) (s.now.val + 3000) := by
            have hunreachable : UNREACHABLE_MS.val = 3000 := by simp [UNREACHABLE_MS]
            rw [hdl, hunreachable, u64_max_nat]
            omega
          simp [x, hdl']
      owedNs_perm := by
        show q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap _)
        rw [hqb_ns, hcache']
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
        have hfx : f x = f n := rfl
        rw [hn_el] at hfm
        change q.nd.owedNs.Perm ((s.nd.cache.val.set place.val x).filterMap f)
        rw [hfm.1, hfx, ← hfm.2]
        exact inv.owedNs_perm
      nsTimes_bound := by
        dsimp only
        intro a t ht
        rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
        · by_cases hna : nb.address = n.address
          · have := huniq nb hnb hna; subst this
            refine Or.inl ⟨x, ?_, hnbz, hnba, l, hnl, htl⟩
            rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [cache_len_8]; exact hpl))
          · refine Or.inl ⟨nb, ?_, hnbz, hnba, l, hnl, htl⟩
            rw [hcache']
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hjp : j ≠ place.val := fun e => by subst e; rw [hn_el] at hna; exact hna rfl
            have hms : (s.nd.cache.val.set place.val x)[j]'(by rw [List.length_set]; exact hj) =
                s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
            exact hms ▸ List.getElem_mem _
        · refine Or.inr ⟨fun nb hnb hnbz => ?_, u, hu, htu⟩
          rw [hcache'] at hnb
          exact uncached_set (n' := x) hnc (fun h => hnc n hn_mem h) nb hnb hnbz
      cache_spaced_le_since := by
        intro nb hnb hnbz l hl
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · exact inv.cache_spaced_le_since n hn_mem hnz l hl
        · exact inv.cache_spaced_le_since nb hm' hnbz l hl
        · exact absurd hz hnbz
      due_bound := by
        dsimp only [dueBound]
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨Nat.le_trans hdue_le d1,
          fun i hi o ho ht => Nat.le_trans hdue_le (d2 i hi o ho ht), ?_,
          fun r hr hnz' => Nat.le_trans hdue_le (d4 r hr hnz')⟩
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · refine ⟨?_, fun h => absurd hwn h⟩
          rw [hdue']; split_ifs with h
          · exact le_refl _
          · exact Nat.le_of_not_lt h
        · obtain ⟨da, db⟩ := d3 nb hm' hnbz
          exact ⟨Nat.le_trans hdue_le da, fun h => Nat.le_trans hdue_le (db h)⟩
        · exact absurd hz hnbz }

/-- Pure + `StateInv`-preserving core lemma for `discovery.Link.withdraw`: drops owed NAs for
`address`, removes `address` from `own` via `withdraw_own_pure`, and preserves `StateInv`. -/
theorem withdraw_core {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let own' := _root_.Link.Nd.Host.without q.nd.own (ip6Of address)
    let q_w : _root_.Link.Calls.State :=
      { q with
        dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
        nd := { q.nd with
          own := own'
          owedNa := _root_.Link.Calls.filterAssignedNa own' q.nd.owedNa
          missedDeadline := m } }
    ∃ s',
      discovery.Link.withdraw Mem s address = ok s' ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } ∧
      s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
        then s.nd.own_len.val - 1 else s.nd.own_len.val) ∧
      s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) ∧
      owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) ∧
      StateInv c s' q_w := by
  intro own' q_w
  obtain ⟨s1, hs1_exec, hs1_eq, hs1_ost, hs1_olen_le, hs1_ring⟩ :=
    drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
  have hs1_olen : s1.owed_len.val ≤ 8 := by have := inv.owed_len_le; omega
  let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
    | .NeighborAdvertisement _ _ _ target => target != address
    | _ => true
  have hs1_arps : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hs1_ring]; exact owedArps_filter_nd_only _ keep_na_nd
  have hs1_nds : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
    rw [hs1_ring, owedNds_filter_nd_only _ keep_na_nd]
    obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
    have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
        List.Forall₂ (NdNaRel c q s.address) xs ys →
        xs.filter keep_na_nd =
        xs.filter (fun out => out.source != address) := by
      intro xs ys hxy
      induction hxy with
      | nil => rfl
      | @cons out sol _ _ hrel _ ih =>
        obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
        simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
    exact hcongr _ _ hl
  have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨s', withdraw_own_pure_post⟩ :=
    withdraw_own_pure s1 address (by rw [hs1_nd]; exact inv.own_len_le) (by rw [hs1_nd]; exact inv.own_nodup)
  have hs'_wo := withdraw_own_pure_post.run
  have hs'_wo_eq := withdraw_own_pure_post.frame
  have hs'_len := withdraw_own_pure_post.own_len
  have hs'_take := withdraw_own_pure_post.take_eq
  have hs'_due := withdraw_own_pure_post.due_bound
  have hw_exec : discovery.Link.withdraw Mem s address = ok s' := by
    unfold discovery.Link.withdraw; rw [hs1_exec, Std.bind_ok]; exact hs'_wo
  have hs'_eq_s : s' = { s with
      nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } := by
    rw [hs'_wo_eq, hs1_eq]
  have hs'_nd : s'.nd = { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation } := by
    rw [hs'_wo_eq, hs1_nd]
  have hs'_keep_fields : LinkFieldsKept s s' ∧
      s'.owed = s1.owed ∧ s'.owed_start = s1.owed_start ∧ s'.owed_len = s1.owed_len := by
    rw [hs'_wo_eq, hs1_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨hs'_keep, hs'_keep_owed, hs'_keep_owed_start, hs'_keep_owed_len⟩ := hs'_keep_fields
  rw [hs1_nd] at hs'_len hs'_take
  have hown_filter_eq : own' =
      ((s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address)).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    dsimp only [own', _root_.Link.Nd.Host.without]
    rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have howed_nd_w : ∃ dropped live, q_w.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q_w.nd.missedDeadline = true ∨
        ((q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
    let p_na : _root_.Link.Calls.Solicited → Bool := fun sol =>
      own'.any fun o => o.address == sol.target && match o.status with
        | .assigned _ => true | .tentative _ => false
    have hperm_f : q_w.nd.owedNa.Perm (dr.filter p_na ++ lv.filter p_na) := by
      dsimp only [q_w, _root_.Link.Calls.filterAssignedNa]
      rw [← List.filter_append]
      exact hp.filter p_na
    have hdrop_f : ∀ x ∈ dr.filter p_na, q_w.nd.missedDeadline = true ∨
        ((q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val) := by
      intro x hx
      obtain ⟨hx_dr, hx_p⟩ := List.mem_filter.mp hx
      rcases hd x hx_dr with hmd | ⟨hany, hsrc, hexp⟩
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · right; refine ⟨?_, hsrc, hexp⟩
        obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
        have ho_a : o.address = x.target := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hop; exact hop.1
        have hne_addr : x.target ≠ ip6Of address := by
          dsimp only [own', _root_.Link.Nd.Host.without] at ho
          obtain ⟨_, ho_ne⟩ := List.mem_filter.mp ho
          rw [← ho_a]; simpa using ho_ne
        obtain ⟨o2, ho2, ho2p⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at ho2p
        refine List.any_eq_true.mpr ⟨o2, ?_, by simp [ho2p]⟩
        dsimp only [q_w, own', _root_.Link.Nd.Host.without]
        exact List.mem_filter.mpr ⟨ho2, by simp [ho2p.1, hne_addr]⟩
    have hl_f : List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) (lv.filter p_na) := by
      rw [hs1_nds]
      have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
          List.Forall₂ (NdNaRel c q s.address) xs ys →
          List.Forall₂ (NdNaRel c q_w s.address) (xs.filter (fun out => out.source != address)) (ys.filter p_na) := by
        intro xs ys hxy
        induction hxy with
        | nil => exact .nil
        | @cons out sol xs' ys' hrel _ ih =>
          simp only [List.filter_cons]
          obtain ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩ := hrel.header_source
          have hass := hrel.target_assigned
          by_cases heq : out.source = address
          · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
            have hfalse : p_na sol = false := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              rw [List.any_eq_false]; intro o ho
              obtain ⟨_, hne⟩ := List.mem_filter.mp ho
              have hne' : o.address ≠ ip6Of address := by simpa using hne
              simp [htarget, hne']
            simp [heq, hfalse]; exact ih
          · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
            have htrue : p_na sol = true := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              refine List.any_eq_true.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]; exact hop
            have hany_eq : ndNaAnycastOf q_w.nd.own sol = ndNaAnycastOf q.nd.own sol := by
              simp only [ndNaAnycastOf]
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨o, ho, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without] at ho
                exact ⟨o, (List.mem_filter.mp ho).1, h1, h2⟩
              · rintro ⟨o, ho, h1, h2⟩
                refine ⟨o, ?_, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without]
                exact List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩
            have hrep_eq : ndNaReplyOf q_w.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
              simp only [ndNaReplyOf, hany_eq]
            have hba : (out.source != address) = true := by simp [heq]
            rw [hba, htrue]; simp only [↓reduceIte]
            refine .cons ?_ ih
            exact {
              received_le := hrel.received_le
              header_source := by rw [hrep_eq]; exact hrel.header_source
              destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
              option_eq := by rw [hrep_eq]; exact hrel.option_eq
              target_link_ok := by
                have htl := hrel.target_link_ok
                change match out.target_link with
                  | .Known =>
                      if _root_.Link.Nd.isMulticast (ndNaReplyOf q_w.nd.own s.address sol).destination then
                        macOf out.to = _root_.Link.Nd.multicastMac (ndNaReplyOf q_w.nd.own s.address sol).destination
                      else
                        ∀ en, q.nd.cache (ndNaReplyOf q_w.nd.own s.address sol).destination = some en → en.reach ≠ .incomplete →
                          en.linkAddr = some (macOf out.to)
                  | .Resolve =>
                      _root_.Link.Nd.isMulticast (ndNaReplyOf q_w.nd.own s.address sol).destination = false ∧
                      (q.nd.cache (ndNaReplyOf q_w.nd.own s.address sol).destination).all (·.reach == .incomplete) = true
                rw [hrep_eq]; exact htl
              anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
              target_assigned := htrue
              target_nonmcast := hrel.target_nonmcast
              target_nonzero := hrel.target_nonzero
              src_nonloopback := hrel.src_nonloopback
              src_nonmcast := hrel.src_nonmcast
              icmp_type := hrel.icmp_type
              icmp_valid := hrel.icmp_valid
              icmp_target := hrel.icmp_target }
      exact hgen _ _ hl
    exact ⟨dr.filter p_na, lv.filter p_na, hperm_f, hdrop_f, hl_f⟩
  have hdups_w : ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q_w.dups) ↔
      ∃ o ∈ s'.nd.own.val.take s'.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a := by
    intro a; dsimp only [q_w]; rw [hs'_take]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
      refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, hst, hip⟩
      have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
      have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
      simp [hne_u]
    · rintro ⟨o, ho, hst, hip⟩
      obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
      refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
      have hne_u : o.address ≠ address := by simpa using ho_ne
      have hne_list : a.toList ≠ bytes16 address := fun e => by
        have ha_eq : a = ip6Of address := by
          apply Vector.ext; intro j hj
          have h1 := congrArg (·[j]?) (e.trans (ip6Of_toList address).symm)
          have h2 : a.toList[j]? = some a[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          rw [h2, h3] at h1; exact Option.some.inj h1
        exact hne_u (ip6Of_inj (hip.trans ha_eq))
      simp [hne_list]
  have hmem_s' : ∀ j < s'.nd.own_len.val, ∀ o, s'.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s'.nd.own.val.take s'.nd.own_len.val := by
      have h : (s'.nd.own.val.take s'.nd.own_len.val)[j]? = some o := by rw [List.getElem?_take_of_lt hj]; exact hget
      exact List.mem_of_getElem? h
    rw [hs'_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hs1_due_b : dueBound s1 := by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1_nd]
    have hs1_d : s1.due = s.due := by rw [hs1_eq]
    rw [hs1_d]; exact hd
  refine ⟨s', hw_exec, hs'_eq_s, hs'_len, hs'_take,
    by rw [hs'_keep_owed, hs'_keep_owed_start, hs'_keep_owed_len]; exact hs1_nds, ?_⟩
  exact
    { hinv_m with
      medium := by rw [hs'_keep.medium]; exact inv.medium
      station_hw := by rw [hs'_keep.address]; exact inv.station_hw
      station_mac := by rw [hs'_keep.address]; exact inv.station_mac
      station_timeout := by rw [hs'_keep.keep_ms]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_wo_eq, hs1_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hs'_keep.keep_ms]; exact inv.keep_ms_eq
      transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
      dad_one := by rw [hs'_nd]; exact inv.dad_one
      loopback_s := by rw [hs'_nd]; exact inv.loopback_s
      clock_eq := by rw [hs'_keep.now]; exact inv.clock_eq
      addrs4_len := by rw [hs'_keep.addresses_len]; exact inv.addrs4_len
      addrs4_nodup := by rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_eq
      nb_nodup := by rw [hs'_keep.neighbours]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now, hs'_keep.unheld_since]; exact inv.table_in_nb
      table_pro := by rw [hs'_keep.now]; exact inv.table_pro
      asked_bound := by rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
      nb_asked_le := by rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
      unheld_le := by rw [hs'_keep.now, hs'_keep.unheld_since]; exact inv.unheld_le
      arp_due_bound := by rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.unheld_since, hs'_keep.arp_due]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
      owed_start_lt := by rw [hs'_keep_owed_start]; exact hs1_ost
      owed_len_le := by rw [hs'_keep_owed_len]; exact hs1_olen
      owed_arp_rel := by rw [hs'_keep.address, hs'_keep_owed, hs'_keep_owed_start, hs'_keep_owed_len, hs1_arps]; exact inv.owed_arp_rel
      owed_nd_rel := by rw [hs'_keep.address, hs'_keep_owed, hs'_keep_owed_start, hs'_keep_owed_len, hs'_keep.now]; exact howed_nd_w
      owed_up_start_lt := by rw [hs'_keep.owed_up_start]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hs'_keep.owed_up_len]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hs'_keep.owed_up, hs'_keep.owed_up_start, hs'_keep.owed_up_len]; exact inv.owed_up_eq
      own_len_le := by rw [hs'_len]; have := inv.own_len_le; split_ifs <;> omega
      own_nonzero := fun j hj o hget => let ⟨j', hj', hget'⟩ := hmem_s' j hj o hget; inv.own_nonzero j' hj' o hget'
      own_nodup := by rw [hs'_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
      own_eq := by dsimp only [q_w]; rw [hs'_take]; exact hown_filter_eq
      dups_mem := hdups_w
      dups_false := fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
      own_dad_inv := fun j hj o hget hst => by
        rw [hs'_keep.now]
        have hret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hret]
        obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
        exact inv.own_dad_inv j' hj' o hget' hst
      own_refused_inv := fun j hj o hget hst => by
        rw [hs'_keep.now]
        obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
        exact inv.own_refused_inv j' hj' o hget' hst
      active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
      cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
      cache_eq := by rw [hs'_nd]; exact inv.cache_eq
      cache_fields := by
        intro n hn hnz; rw [hs'_nd] at hn
        have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
        rw [hdl, hs'_keep.now]; exact inv.cache_fields n hn hnz
      cache_failed := by rw [hs'_nd]; exact inv.cache_failed
      nd_cooldown := by rw [hs'_nd, hs'_keep.now]; exact inv.nd_cooldown
      owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hs'_nd, hs'_keep.now]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hs'_keep.now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
      routers_eq := by rw [hs'_nd]; exact inv.routers_eq
      routers_fields := by rw [hs'_nd, hs'_keep.now]; exact inv.routers_fields
      dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hs'_nd]; exact inv.dests_eq
      vars_eq := by rw [hs'_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
      enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
      enabled_inv := by rw [hs'_nd, hs'_keep.now]; exact inv.enabled_inv
      rs_len := by rw [hs'_nd, hs'_keep.now]; exact inv.rs_len
      rs_last := by rw [hs'_nd, hs'_keep.now]; exact inv.rs_last
      rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
      due_bound := hs'_due hs1_due_b }

/-- Spec for `discovery.Link.install` on a valid IPv6 address when either
already present or below the 4-slot table capacity. -/
private structure InstallKeepFields (s s1_a s3 s' : ArrayLink) : Prop where
  medium : s'.medium = s.medium
  address : s'.address = s.address
  addresses : s'.addresses = s.addresses
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  owed : s'.owed = s1_a.owed
  owed_start : s'.owed_start = s1_a.owed_start
  owed_len : s'.owed_len = s1_a.owed_len
  now : s'.now = s.now
  due : s'.due = s3.due
  unheld_since : s'.unheld_since = s.unheld_since
  arp_due : s'.arp_due = s.arp_due

/-- What `install_spec` gives about `s'`, `own'`, `reports`, `q'`. -/
structure InstallSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (anycast : Bool) (s' : ArrayLink) (own' : List _root_.Link.Nd.Host.OwnAddress) (reports : List StackBoundary.AddressReport) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.install Mem s s.now address anycast = ok s'
  step : _root_.Link.Calls.Step c q
      (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q'
  rs_fields : (RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)))
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

theorem install_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (anycast : Bool)
    (hvalid : address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 0xff ∧
      ((∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address) ∨
        s.nd.own_len.val < 4)) :
    ∃ s' own' reports q', InstallSpecPost c s q address anycast s' own' reports q' := by
  obtain ⟨haddr_nz, haddr_ne1, haddr_nm, hcap⟩ := hvalid
  obtain ⟨hmc_exec, hmc_eq⟩ := is_multicast_spec address
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  -- Step 1a: compute `prev` and `keep_na`
  obtain ⟨prev, own_place_post⟩ := own_place_spec s.nd address inv.own_len_le
  have hprev := own_place_post.run
  have hprev_le := own_place_post.le
  have hprev_ne := own_place_post.before
  have hprev_lt := own_place_post.found
  have hkeep_step : ∃ keep_na : Bool,
      (∀ {α : Type} (K : Bool → Result α),
        (do
          let keep_na' ←
            if prev < s.nd.own_len then do
              let sl ← Mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref s.nd.own
              let old ← Slice.index_usize sl prev
              let b1 ← match old.state with | .Tentative => ok false | .Assigned => ok true | .Duplicate => ok false
              ok ((b1 && old.anycast) && anycast)
            else ok false
          K keep_na') = K keep_na) ∧
      (keep_na = true ↔ anycast = true ∧
        ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address ∧ o.state = .Assigned ∧ o.anycast = true) := by
    by_cases hlt : prev < s.nd.own_len
    · have hlt_nat : prev.val < s.nd.own_len.val := hlt
      have hprev4 : prev.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨old, hold, holdv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.own.to_slice prev (by simp [Slice.length, Array.val_to_slice, hown_len4]; exact hprev4))
      obtain ⟨old0, hold0_get, hold0_addr⟩ := hprev_lt hlt_nat
      have hold_eq : old = old0 := by
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [Array.val_to_slice] at holdv; rw [holdv]; exact Option.some.inj h.symm
      rw [hold_eq] at hold
      have hold0_mem : old0 ∈ s.nd.own.val.take s.nd.own_len.val :=
        List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hlt_nat]; exact hold0_get)
      have hold0_uniq : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address → o = old0 := by
        intro o ho hoa
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hj_eq : j = prev.val := by
          by_contra hne
          have hnd := inv.own_nodup
          have hmap : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[j]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) =
              ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[prev.val]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) := by
            simp only [List.getElem_map, List.getElem_take]
            have hp : s.nd.own.val[prev.val]'(by rw [hown_len4]; exact hprev4) = old0 := by
              have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
              rw [hold0_get] at h; exact Option.some.inj h.symm
            rw [hp, hold0_addr]; simpa [List.getElem_take] using hoa
          exact hne ((List.Nodup.getElem_inj_iff hnd).mp hmap)
        subst hj_eq
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [List.getElem_take]; exact Option.some.inj h.symm
      let b1 : Bool := match old0.state with | .Assigned => true | _ => false
      refine ⟨(b1 && old0.anycast) && anycast, fun K => ?_, ?_⟩
      · rw [ite_eq_left hlt, mem_own_ref, Std.bind_ok, hold, Std.bind_ok]
        cases hst : old0.state <;> simp [b1, hst, Std.bind_ok]
      · constructor
        · intro hk
          simp only [Bool.and_eq_true] at hk
          have hst : old0.state = .Assigned := by cases h : old0.state <;> simp [b1, h] at hk; rfl
          exact ⟨hk.2, old0, hold0_mem, hold0_addr, hst, hk.1.2⟩
        · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
          rw [hold0_uniq o ho hoa] at hst ho_any
          simp [b1, hst, ho_any, hany]
    · have hnot : ¬ ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address := by
        rintro ⟨o, ho, hoa⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hp_eq : prev.val = s.nd.own_len.val := by have : ¬ (prev.val < s.nd.own_len.val) := hlt; omega
        have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
          rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
        exact hprev_ne j (by omega) (by rw [hget, Option.map_some, hoa])
      refine ⟨false, fun K => by rw [ite_eq_right hlt, Std.bind_ok],
        ⟨(fun h => by cases h), (fun ⟨_, o, ho, hoa, _⟩ => False.elim (hnot ⟨o, ho, hoa⟩))⟩⟩
  obtain ⟨keep_na, hkeep_exec, hkeep_iff⟩ := hkeep_step
  -- Equivalence between `keep_na` and `q.nd.own` having an assigned entry for `ip6Of address` with `anycast = true`
  have hkeep_q_iff : keep_na = true ↔ anycast = true ∧
      (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false) = true := by
    rw [hkeep_iff]
    constructor
    · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
      refine ⟨hany, List.any_eq_true.mpr ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, by simp [hoa, ho_any, hany]⟩⟩
      rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rintro ⟨hany, hq_any⟩
      obtain ⟨oq, hoq, hoqp⟩ := List.any_eq_true.mp hq_any
      rw [inv.own_eq] at hoq
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoq
      simp only [Bool.and_eq_true, beq_iff_eq] at hoqp
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hoqp
      · subst hfm; dsimp only at hoqp
        exact ⟨hany, o, ho, ip6Of_inj hoqp.1.1, hst, hoqp.1.2.trans hany⟩
  -- Step 1b: conditional `drop_owed_na` -> `s1_a`, then `withdraw_own` -> `s1`
  have hdrop_step : ∃ s1_a : ArrayLink,
      (if keep_na = true then ok s else discovery.Link.drop_owed_na Mem s address) = ok s1_a ∧
      s1_a = { s with owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len } ∧
      s1_a.owed_start.val < 8 ∧ s1_a.owed_len.val ≤ 8 ∧
      owedArps (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        (if keep_na = true then owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
         else (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address)) := by
    cases hk : keep_na with
    | true =>
      exact ⟨s, by simp, rfl, inv.owed_start_lt, inv.owed_len_le, rfl, by simp⟩
    | false =>
      obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen_le, hs1a_ring⟩ :=
        drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
      let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
        | .NeighborAdvertisement _ _ _ target => target != address
        | _ => true
      have hs1a_nds : owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
        rw [hs1a_ring, owedNds_filter_nd_only _ keep_na_nd]
        obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
        have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
            List.Forall₂ (NdNaRel c q s.address) xs ys →
            xs.filter keep_na_nd = xs.filter (fun out => out.source != address) := by
          intro xs ys hxy
          induction hxy with
          | nil => rfl
          | @cons out sol _ _ hrel _ ih =>
            obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
            simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
        exact hcongr _ _ hl
      refine ⟨s1_a, by simp [hs1a_exec], hs1a_eq, hs1a_ost, by have := inv.owed_len_le; omega,
        by rw [hs1a_ring]; exact owedArps_filter_nd_only _ keep_na_nd, by simp [hs1a_nds]⟩
  obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen, hs1a_arps, hs1a_nds⟩ := hdrop_step
  have hs1a_nd : s1_a.nd = s.nd := by rw [hs1a_eq]
  obtain ⟨s1, withdraw_own_pure_post⟩ :=
    withdraw_own_pure s1_a address (by rw [hs1a_nd]; exact inv.own_len_le) (by rw [hs1a_nd]; exact inv.own_nodup)
  have hs1_wo := withdraw_own_pure_post.run
  have hs1_wo_eq := withdraw_own_pure_post.frame
  have hs1_len := withdraw_own_pure_post.own_len
  have hs1_take := withdraw_own_pure_post.take_eq
  have hs1_due := withdraw_own_pure_post.due_bound
  rw [hs1a_nd] at hs1_len hs1_take
  have hs1_eq : s1 = { s with
      nd := { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation }
      owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len, due := s1.due } := by
    rw [hs1_wo_eq, hs1a_eq]
  have hs1_nd_eq : s1.nd = { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation } := by
    rw [hs1_wo_eq, hs1a_nd]
  have hs1_due_b : dueBound s1 := hs1_due (by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1a_nd]
    have hsd : s1_a.due = s.due := by rw [hs1a_eq]
    rw [hsd]; exact hd)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_med : s1.medium = .Ethernet := by rw [hs1_eq]; exact inv.medium
  have hs1_len_lt4 : s1.nd.own_len.val < 4 := by
    rw [hs1_len]
    split_ifs with hex
    · have := inv.own_len_le; omega
    · exact hcap.resolve_left hex
  have hs1_cap : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
    unfold nd.Nd.own_capacity; rw [mem_own_ref, Std.bind_ok]
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, h4]))
  have hs1_len_ne4 : s1.nd.own_len ≠ 4#usize := fun e => by
    have : s1.nd.own_len.val = 4 := by rw [e]; rfl
    omega
  have hmem_s1 : ∀ j < s1.nd.own_len.val, ∀ o, s1.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hget)
    rw [hs1_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  -- Step 2: optional IPv6 enablement (`enabled = .No` -> `.Yes`, with `1 ≤ rs_delay ≤ 1000`)
  have henable_step : ∃ s2 : ArrayLink,
      (∀ {α : Type} (K : ArrayLink → Result α),
        (do
          let (m_, ethernet) ← match s1.medium with | .Ethernet => ok (Medium.Ethernet, true) | .Ip => ok (Medium.Ip, false)
          let (e_, b1) ← match s1.nd.enabled with | .No => ok (nd.Enabled.No, true) | .Yes => ok (nd.Enabled.Yes, false)
          let self2 ← if ethernet && b1 then do
              let i1 ← nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64
              let (i2, n) ← nd.Nd.draw Mem { s1.nd with enabled := .Yes, enabled_at := s.now } i1
              let delay ← 1#u64 + i2
              let i3 ← lift (core.num.U64.saturating_add s.now delay)
              let i4 ← discovery.active_at i3
              Link.schedule Mem { s1 with medium := m_, nd := { n with solicitations := 0#u8, solicit_at := i4, rs_delay := delay, last_rs := When.Never } } i4
            else ok { s1 with medium := m_, nd := { s1.nd with enabled := e_ } }
          K self2) = K s2) ∧
      s2 = { s1 with
        nd := { s1.nd with
          enabled := .Yes, enabled_at := s2.nd.enabled_at, seed := s2.nd.seed,
          solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
          rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs }
        due := s2.due } ∧
      (match s1.nd.enabled with
       | .No => s2.nd.enabled_at = s.now ∧ s2.nd.solicitations = 0#u8 ∧
                1 ≤ s2.nd.rs_delay.val ∧ s2.nd.rs_delay.val ≤ 1000 ∧ s2.nd.last_rs = .Never
       | .Yes => s2.nd.enabled_at = s1.nd.enabled_at ∧ s2.nd.solicitations = s1.nd.solicitations ∧
                 s2.nd.solicit_at = s1.nd.solicit_at ∧ s2.nd.rs_delay = s1.nd.rs_delay ∧ s2.nd.last_rs = s1.nd.last_rs) ∧
      s2.due.val ≤ s1.due.val ∧ s2.due.val ≤ s2.nd.solicit_at.val ∧
      (s1.nd.enabled = .No → s2.nd.solicit_at.val = activeAt (s2.nd.enabled_at.val + s2.nd.rs_delay.val)) := by
    cases hen : s1.nd.enabled with
    | No =>
      have h999 : nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64 = ok 999#u64 := by
        simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; rfl
      obtain ⟨i2, seed', hdraw, hi2le⟩ := draw_from_spec s1.nd.seed 999#u64
      have hdraw_nd : nd.Nd.draw Mem { s1.nd with enabled := .Yes, enabled_at := s.now } 999#u64 =
          ok (i2, { s1.nd with enabled := .Yes, enabled_at := s.now, seed := seed' }) := by
        unfold nd.Nd.draw; rw [hdraw, Std.bind_ok]; simp [uncurry_apply_pair]
      have hi2_le999 : i2.val ≤ 999 := by simpa using hi2le
      obtain ⟨delay, hdelay, hdelayv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := 1#u64) (y := i2) (by have := u64_max_nat; have h1 : (1#u64).val = 1 := rfl; omega))
      have hdelay_val : delay.val = 1 + i2.val := by simpa using hdelayv
      obtain ⟨sol_at, hsol_at, hsol_atv, _⟩ := active_at_val (core.num.U64.saturating_add s.now delay)
      have hsol_act : sol_at.val = activeAt (s.now.val + delay.val) := by
        rw [hsol_atv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
      let nd2 : ArrayNd := { s1.nd with
        enabled := .Yes, enabled_at := s.now, seed := seed',
        solicitations := 0#u8, solicit_at := sol_at, rs_delay := delay, last_rs := When.Never }
      let s2_pre : ArrayLink := { s1 with medium := .Ethernet, nd := nd2 }
      have hsch := schedule_spec s2_pre sol_at
      let s2 : ArrayLink := { s2_pre with due := if sol_at < s2_pre.due then sol_at else s2_pre.due }
      have hs2_due : s2.due.val = min s1.due.val sol_at.val := by
        change (if sol_at < s1.due then sol_at else s1.due).val = _
        by_cases h : sol_at < s1.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : sol_at.val < s1.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s1.due.val ≤ sol_at.val := Nat.not_lt.mp h; omega
      refine ⟨s2, fun K => ?_, ?_, ⟨rfl, rfl, by dsimp only [s2, s2_pre, nd2]; omega, by dsimp only [s2, s2_pre, nd2]; omega, rfl⟩,
        by omega, by change s2.due.val ≤ sol_at.val; omega, fun _ => hsol_act⟩
      · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, ↓reduceIte, h999, hdraw_nd, hdelay, lift, hsol_at]
        exact (congrArg (fun r => r >>= K) hsch).trans (by simp [Std.bind_ok, s2, s2_pre, nd2])
      · dsimp only [s2, s2_pre]; cases s1; simp at hs1_med; subst hs1_med; rfl
    | Yes =>
      have hs1_self : { s1 with medium := Medium.Ethernet, nd := { s1.nd with enabled := nd.Enabled.Yes } } = s1 := by
        rcases s1 with ⟨med, a, addrs, al, bc, nb, km, nds, ow, os, ol, ou, ous, oul, nw, du, uh, ad⟩
        simp only at hs1_med hen; subst hs1_med
        cases nds; simp only at hen; subst hen; rfl
      refine ⟨s1, fun K => ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, le_refl _, hs1_due_b.1, fun h => by cases h⟩
      · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hs1_self]
      · rw [← hen]
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_en, hs2_due_le, hs2_due_sol, hs2_sol_act⟩ := henable_step
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hs2_med : s2.medium = .Ethernet := by rw [hs2_eq]; exact hs1_med
  have hs2_nd_keep : s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
      s2.nd.cache = s.nd.cache ∧ s2.nd.routers = s.nd.routers ∧ s2.nd.dests = s.nd.dests ∧
      s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧ s2.nd.ns_unheld = s.nd.ns_unheld := by
    rw [hs2_eq]; dsimp only
    exact ⟨rfl, rfl, by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq]⟩
  -- Step 3: `new_own`
  obtain ⟨own_new, s3, hnew_exec, hnew_spec⟩ := new_own_spec s2 hs2_med address anycast
  rw [hs2_now] at hnew_exec hnew_spec
  have hnd_eq : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast =
      _root_.Link.Nd.Host.NeedsDad c.transmits anycast := by
    rw [hs2_nd_keep.2.2.1, inv.transmits_eq]
  have hs3_eq_due : s3 = { s2 with due := s3.due } ∧ s3.due.val ≤ s2.due.val ∧
      (own_new.state = .Tentative → s3.due.val ≤ own_new.deadline.val) := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, _, hown_eq, hs3_eq⟩ := hnew_spec
      have hdue_le : s3.due.val ≤ s2.due.val ∧ s3.due.val ≤ dl.val := by
        rw [hs3_eq]; dsimp only
        by_cases h : dl < s2.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : dl.val < s2.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s2.due.val ≤ dl.val := Nat.not_lt.mp h; omega
      exact ⟨by rw [hs3_eq, hs2_now], hdue_le.1, fun _ => by rw [hown_eq]; exact hdue_le.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, hs3_eq⟩ := hnew_spec
      exact ⟨by subst hs3_eq; rfl, by rw [hs3_eq], fun hst => by rw [hown_eq] at hst; cases hst⟩
  have hs3_own_len : s3.nd.own_len = s1.nd.own_len := by rw [hs3_eq_due.1, hs2_nd_keep.2.1]
  have hs3_own : s3.nd.own = s1.nd.own := by rw [hs3_eq_due.1, hs2_nd_keep.1]
  have hs3_own_len4 : s3.nd.own.val.length = 4 := s3.nd.own.property
  obtain ⟨⟨o_old, ho_back⟩, ho_mut, _, ho_back_val⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s3.nd.own.to_slice s3.nd.own_len
      (by simp [Slice.length, Array.val_to_slice, hs3_own_len4, hs3_own_len]; exact hs1_len_lt4))
  obtain ⟨len2, hlen2, hlen2v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s3.nd.own_len) (y := 1#usize)
      (usize_add1_bound (by rw [hs3_own_len]; omega)))
  have hlen2v' : len2.val = s1.nd.own_len.val + 1 := by
    have : len2.val = s3.nd.own_len.val + 1 := by simpa using hlen2v
    rw [this, hs3_own_len]
  let gen2 := core.num.U64.wrapping_add s3.nd.generation 1#u64
  let sl_own : Slice nd.Own := ho_back own_new
  let t_own : Std.Array nd.Own 4#usize := arrayMutBack s3.nd.own sl_own
  have ht_own_val : t_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
    have hb : sl_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
      rw [show sl_own = s3.nd.own.to_slice.set s3.nd.own_len own_new from congrFun ho_back_val own_new,
          slice_set_val, Array.val_to_slice, hs3_own, hs3_own_len]
    exact (arrayMutBack_val s3.nd.own sl_own (by rw [hb, List.length_set, s1.nd.own.property])).trans hb
  have ht_own_take : t_own.val.take len2.val = s1.nd.own.val.take s1.nd.own_len.val ++ [own_new] := by
    rw [ht_own_val, hlen2v']
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlt : s1.nd.own_len.val < s1.nd.own.val.length := by omega
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hlt),
        List.take_set_of_le (le_refl _), List.getElem_set_self]
  let s4_pre : ArrayLink := { s3 with nd := { s3.nd with own := t_own, own_len := len2, generation := gen2 } }
  -- Step 4: optional `owe_up` if `assigned_now`
  have hown_props : own_new.address = address ∧ own_new.anycast = anycast ∧
      (own_new.state = .Tentative ∨ own_new.state = .Assigned) ∧
      (own_new.state = .Tentative ↔ _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true) ∧
      (own_new.state = .Assigned ↔ _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false) ∧
      (own_new.state = .Tentative → own_new.dad = ⟨0#u32, 0#u32⟩ ∧ own_new.deadline.val = activeAt s.now.val ∧
        own_new.refused = .Never) := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, hdlv, hown_eq, _⟩ := hnew_spec
      rw [hown_eq]; simp [nd.NO_OWN, hnd_eq ▸ hnd, hdlv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, _⟩ := hnew_spec
      have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
        rw [← hnd_eq]
        cases h : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast
        · rfl
        · exact absurd h hnd
      rw [hown_eq]; simp [nd.NO_OWN, hnd_f]
  let entry_q : _root_.Link.Nd.Host.OwnStatus → _root_.Link.Nd.Host.OwnAddress := fun st =>
    ⟨ip6Of address, anycast, st, none, none⟩
  let own' : List _root_.Link.Nd.Host.OwnAddress :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.tentative ⟨0, 0⟩)]
    else
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.assigned false)]
  let reports : List StackBoundary.AddressReport :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then [] else [.assigned (bytes16 address)]
  have howe_step : ∃ s' : ArrayLink,
      (do
        let (os, assigned_now) ← match own_new.state with
          | .Tentative => ok (nd.OwnState.Tentative, false)
          | .Assigned => ok (nd.OwnState.Assigned, true)
          | .Duplicate => ok (nd.OwnState.Duplicate, false)
        let (s_, as_mut_back) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut s3.nd.own
        let (_, index_mut_back) ← Slice.index_mut_usize s_ s3.nd.own_len
        let i1 ← s3.nd.own_len + 1#usize
        let i2 ← lift (core.num.U64.wrapping_add s3.nd.generation 1#u64)
        if assigned_now then do
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          let (_, self4) ← Link.owe_up Mem { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 } }
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          ok self4
        else
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          ok { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 } }) = ok s' ∧
      s' = { s4_pre with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      s'.owed_up_start.val < 32 ∧ s'.owed_up_len.val ≤ 32 ∧
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
        if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
        else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report := by
    have hs4_ust : s4_pre.owed_up_start = s.owed_up_start := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_ulen : s4_pre.owed_up_len = s.owed_up_len := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_up : s4_pre.owed_up = s.owed_up := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hqup_len : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq, List.length_map]; simp [ringElems]
    rcases hown_props.2.2.1 with hst | hst
    · have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := hown_props.2.2.2.1.mp hst
      have hrec : { own_new with state := nd.OwnState.Tentative } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust]; exact inv.owed_up_start_lt, by rw [hs4_ulen]; exact inv.owed_up_len_le, ?_⟩
      · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
          Bool.false_eq_true, ↓reduceIte, hrec]
        rfl
      · simp only [reports, hnd_t, ↓reduceIte, List.map_nil, List.append_nil, ite_self]
        rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
    · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := hown_props.2.2.2.2.1.mp hst
      have hrec : { own_new with state := nd.OwnState.Assigned } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      by_cases hulen_lt16 : s4_pre.owed_up_len.val < 16
      · obtain ⟨s', owe_up_post⟩ := owe_up_spec s4_pre
          (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          (by rw [hs4_ust]; exact inv.owed_up_start_lt) hulen_lt16
        have howe_exec := owe_up_post.run
        have hs'_ust' := owe_up_post.start_eq
        have hs'_len := owe_up_post.len_eq
        have hs'_eq := owe_up_post.frame
        have hs'_ring := owe_up_post.ring
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen] at hulen_lt16; simp; omega
        refine ⟨s', ?_, hs'_eq, by rw [hs'_ust', hs4_ust]; exact inv.owed_up_start_lt, by omega, ?_⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          change (do let (_, self4) ← Link.owe_up Mem s4_pre _; ok self4) = ok s'
          rw [howe_exec, Std.bind_ok]; simp only [uncurry_apply_pair]
        · simp only [hcap_up, Bool.false_eq_true, ↓reduceIte, reports, hnd_f, List.map_cons, List.map_nil]
          rw [hs'_ring, List.map_append, List.map_singleton, hs4_up, hs4_ust, hs4_ulen, ← inv.owed_up_eq]
          rfl
      · have hnot_lt : ¬ (s4_pre.owed_up_len < OWED_UP) := by
          have h16 : (OWED_UP : Usize).val = 16 := by simp [OWED_UP]
          intro h
          have hlt : s4_pre.owed_up_len.val < OWED_UP.val := h
          omega
        have howe_noop : Link.owe_up Mem s4_pre
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address)) = ok (false, s4_pre) := by
          unfold Link.owe_up Link.queue_up
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt)]
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen] at hulen_lt16; simp; omega
        refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust]; exact inv.owed_up_start_lt, by rw [hs4_ulen]; exact inv.owed_up_len_le, ?_⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          change (do let (_, self4) ← Link.owe_up Mem s4_pre _; ok self4) = ok s4_pre
          rw [howe_noop, Std.bind_ok]; simp only [uncurry_apply_pair]
        · simp only [hcap_up, ↓reduceIte]
          rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
  obtain ⟨s', hs'_step4, hs'_eq4, hs'_ust, hs'_ulen, hs'_upeq⟩ := howe_step
  -- Full execution of `install`
  have hcond_f : ¬ (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true) := by
    rw [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm]; decide
  have hinst_exec : discovery.Link.install Mem s s.now address anycast = ok s' := by
    unfold discovery.Link.install
    rw [hmc_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hcond_f), hprev, Std.bind_ok]
    refine (hkeep_exec _).trans ?_
    rw [hs1a_exec, Std.bind_ok, hs1_wo, Std.bind_ok, hs1_cap, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hs1_len_ne4)]
    refine (hs2_exec _).trans ?_
    rw [hnew_exec, Std.bind_ok]; simp only [uncurry_apply_pair]; exact hs'_step4
  -- Construct RFC post-state `q'` for `Step.request`
  let p_inner : _root_.Link.Calls.Solicited → Bool := fun sol =>
    if sol.target.toList == bytes16 address then
      q.nd.own.any fun o => o.address == sol.target && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false
    else true
  let q' : _root_.Link.Calls.State :=
    { q with
      dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
      nd := { q.nd with
        own := own'
        owedNa := _root_.Link.Calls.filterAssignedNa own' (q.nd.owedNa.filter p_inner)
        owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
          else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report
        started := fun x => if x.toList = bytes16 address then s.now.val else q.nd.started x
        dadTimes := fun x => if x.toList = bytes16 address then [] else q.nd.dadTimes x
        dadRefused := fun x => if x.toList = bytes16 address then none else q.nd.dadRefused x
        enabled := match q.nd.enabled with | none => some s.now.val | some e => some e
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q' := by
    have hu_f : _root_.Link.Nd.isUnspecified (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isUnspecified (ip6Of address)
      · rfl
      · exact absurd ((isUnspecified_ip6Of_iff address).mp h) haddr_nz
    have hlb_f : _root_.Link.Nd.isLoopback (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isLoopback (ip6Of address)
      · rfl
      · exact absurd ((isLoopback_ip6Of_iff address).mp h) haddr_ne1
    have hmc_f : _root_.Link.Nd.isMulticast (ip6Of address) = false := isMulticast_ip6Of_false address haddr_nm
    have hall : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (.install (bytes16 address) anycast none none) own' reports := by
      left
      refine ⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f, ?_⟩
      dsimp only [own', reports, entry_q]
      cases _root_.Link.Nd.Host.NeedsDad c.transmits anycast <;>
        simp [_root_.Link.Nd.Host.lifetimeOf, _root_.Link.Nd.expiration, _root_.Link.Nd.Host.AddressRequestAllowed]
    have hguard : (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
        (q.nd.own.any fun o => o.address.toList == bytes16 address) = true ∨
        (q.dups.any fun d => d.1.toList == bytes16 address) = true) := by
      rcases hcap with ⟨i, hi, hget⟩ | hlt4
      · right
        cases hgi : s.nd.own.val[i]? with
        | none => rw [hgi] at hget; cases hget
        | some o =>
          rw [hgi] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact hgi)
          cases hst : o.state with
          | Duplicate =>
            right
            obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_mem, hst, rfl⟩
            exact List.any_eq_true.mpr ⟨(ip6Of o.address, d), hd, by rw [hget, ip6Of_toList]; simp⟩
          | Tentative =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
          | Assigned =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
      · left
        rw [own_dups_count_eq inv, inv.maxAddrs6_eq]; simp; omega
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inr ⟨hall,
      ⟨⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f⟩, Or.inr ⟨rfl, rfl⟩, hguard⟩, ?_⟩⟩
    dsimp only [q', p_inner]
    rw [state_at_self q s.now.val inv.clock_eq, inv.bareIp_false]
    cases q.nd.enabled <;> rfl
  -- Prove `StateInv c s' q'` from `inv`!
  have hs'_nd : s'.nd = { s.nd with
      own := t_own, own_len := len2, generation := gen2,
      enabled := .Yes, enabled_at := s2.nd.enabled_at, seed := s2.nd.seed,
      solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
      rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs } := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
  have hs'_keep : InstallKeepFields s s1_a s3 s' := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    exact { medium := rfl, address := rfl, addresses := rfl, addresses_len := rfl, neighbours := rfl, keep_ms := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, now := rfl, due := rfl, unheld_since := rfl, arp_due := rfl }
  have hnot_in_s1 : ∀ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.address ≠ address := by
    intro o ho; rw [hs1_take] at ho
    have := (List.mem_filter.mp ho).2; simpa using this
  have hown_filter_eq : _root_.Link.Nd.Host.without q.nd.own (ip6Of address) =
      (s1.nd.own.val.take s1.nd.own_len.val).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    rw [hs1_take]; dsimp only [_root_.Link.Nd.Host.without]; rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have hown_eq' : q'.nd.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap (fun o =>
      match o.state with
      | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
      | .Duplicate => none) := by
    rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    dsimp only [own', entry_q]
    rcases hown_props.2.2.1 with hst | hst
    · have hnd_t := hown_props.2.2.2.1.mp hst
      obtain ⟨hdad, -, -⟩ := hown_props.2.2.2.2.2 hst
      simp only [hnd_t, ↓reduceIte, hst, hown_props.1, hown_props.2.1, hdad]
      rw [← hown_filter_eq]; rfl
    · have hnd_f := hown_props.2.2.2.2.1.mp hst
      simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, hst, hown_props.1, hown_props.2.1]
      rw [← hown_filter_eq]
  have hbytes_eq_iff : ∀ a : _root_.Link.Nd.Ip6, a.toList = bytes16 address ↔ a = ip6Of address := by
    intro a; constructor
    · intro he
      apply Vector.ext; intro j hj
      have h1 := congrArg (·[j]?) (he.trans (ip6Of_toList address).symm)
      have h2 : a.toList[j]? = some a[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      rw [h2, h3] at h1; exact Option.some.inj h1
    · intro h; rw [h]; exact ip6Of_toList address
  -- `owed_nd_rel`: exact match between `keep_na` and `Step.request`'s two-stage NA filter!
  have howed_nd' : ∃ dropped live, q'.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val)) ∧
      List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
    let p_new : _root_.Link.Calls.Solicited → Bool := fun sol =>
      own'.any fun o => o.address == sol.target && match o.status with
        | .assigned _ => true | .tentative _ => false
    let p_comb : _root_.Link.Calls.Solicited → Bool := fun sol => p_inner sol && p_new sol
    have hperm_f : q'.nd.owedNa.Perm (dr.filter p_comb ++ lv.filter p_comb) := by
      dsimp only [q', _root_.Link.Calls.filterAssignedNa]
      rw [← List.filter_append, List.filter_filter]
      have h1 := (hp.filter p_inner).filter p_new
      rw [List.filter_filter, List.filter_filter] at h1
      have hcomm : (fun a => p_new a && p_inner a) = p_comb := by
        funext a; exact Bool.and_comm _ _
      rw [← hcomm]
      exact h1
    have hdrop_f : ∀ x ∈ dr.filter p_comb, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val) := by
      intro x hx
      obtain ⟨hx_dr, hx_pc⟩ := List.mem_filter.mp hx
      have hx_p : p_new x = true := (Bool.and_eq_true _ _).mp hx_pc |>.2
      rcases hd x hx_dr with hmd | ⟨hany, hsrc, hexp⟩
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · right; refine ⟨?_, hsrc, by rw [hs'_keep.now]; exact hexp⟩
        by_cases hxa : x.target = ip6Of address
        · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
            by_contra hnd_t
            have ht : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
              cases h : _root_.Link.Nd.Host.NeedsDad c.transmits anycast
              · exact absurd h hnd_t
              · rfl
            obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
            dsimp only [own'] at ho; simp only [ht, ↓reduceIte, List.mem_append, List.mem_singleton] at ho
            rcases ho with ho_w | rfl
            · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              rw [hop.1, hxa] at hne; simp only [bne_self_eq_false, Bool.false_eq_true] at hne
            · simp only [entry_q, Bool.and_false, Bool.false_eq_true] at hop
          have hany_t : anycast = true := by
            unfold _root_.Link.Nd.Host.NeedsDad at hnd_f
            have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
            rw [ht1] at hnd_f; cases anycast <;> simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              decide_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_false, Bool.and_true] at hnd_f ⊢
            cases hnd_f
          refine List.any_eq_true.mpr ⟨entry_q (.assigned false), ?_, by simp only [entry_q, hxa, hany_t, beq_self_eq_true, Bool.and_self]⟩
          dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
        · obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hop
          refine List.any_eq_true.mpr ⟨o, ?_, by simp [hop]⟩
          dsimp only [q', own']
          split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hxa]⟩)
    have hl_f : List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (lv.filter p_comb) := by
      rw [hs'_keep.address, hs'_keep.owed, hs'_keep.owed_start, hs'_keep.owed_len, hs1a_nds]
      have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
          List.Forall₂ (NdNaRel c q s.address) xs ys →
          List.Forall₂ (NdNaRel c q' s.address)
            (if keep_na = true then xs else xs.filter (fun out => out.source != address)) (ys.filter p_comb) := by
        intro xs ys hxy
        induction hxy with
        | nil => simp
        | @cons out sol xs' ys' hrel _ ih =>
          obtain ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩ := hrel.header_source
          have hass := hrel.target_assigned
          by_cases heq : out.source = address
          · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
            have hblist : (sol.target.toList == bytes16 address) = true := by
              simp [htarget, ip6Of_toList]
            cases hk : keep_na with
            | true =>
              obtain ⟨hany_t, hq_any⟩ := hkeep_q_iff.mp hk
              have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
                simp [_root_.Link.Nd.Host.NeedsDad, hany_t]
              have hp_in : p_inner sol = true := by
                dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any
              have hp_nw : p_new sol = true := by
                dsimp only [p_new, own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
                exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget]⟩
              have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
              have hany_q' : (q'.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
                dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
                exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget, hany_t]⟩
              have hany_q : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
                obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hq_any
                simp only [Bool.and_eq_true, beq_iff_eq] at hop
                exact List.any_eq_true.mpr ⟨o, ho, by simp [htarget, hop.1.1, hop.1.2, hany_t]⟩
              have hany_eq : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := by
                simp only [ndNaAnycastOf]; rw [hany_q', hany_q]
              have hrep_eq : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
                simp only [ndNaReplyOf, hany_eq]
              simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
              refine .cons ?_ ih
              exact {
                received_le := hrel.received_le
                header_source := by rw [hrep_eq]; exact hrel.header_source
                destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
                option_eq := by rw [hrep_eq]; exact hrel.option_eq
                target_link_ok := by
                  have htl := hrel.target_link_ok
                  change match out.target_link with
                    | .Known =>
                        if _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination then
                          macOf out.to = _root_.Link.Nd.multicastMac (ndNaReplyOf q'.nd.own s.address sol).destination
                        else
                          ∀ en, q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination = some en → en.reach ≠ .incomplete →
                            en.linkAddr = some (macOf out.to)
                    | .Resolve =>
                        _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination = false ∧
                        (q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination).all (·.reach == .incomplete) = true
                  rw [hrep_eq]; exact htl
                anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
                target_assigned := hp_nw
                target_nonmcast := hrel.target_nonmcast
                target_nonzero := hrel.target_nonzero
                src_nonloopback := hrel.src_nonloopback
                src_nonmcast := hrel.src_nonmcast
                icmp_type := hrel.icmp_type
                icmp_valid := hrel.icmp_valid
                icmp_target := hrel.icmp_target }
            | false =>
              have hp_cb : p_comb sol = false := by
                by_cases hany_t : anycast = true
                · have hq_any_f : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                      match o.status with | .assigned _ => true | .tentative _ => false) = false := by
                    cases h : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                        match o.status with | .assigned _ => true | .tentative _ => false)
                    · rfl
                    · have hk_t := hkeep_q_iff.mpr ⟨hany_t, h⟩; rw [hk] at hk_t; cases hk_t
                  have hp_in : p_inner sol = false := by
                    dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any_f
                  simp [p_comb, hp_in]
                · have hany_f : anycast = false := Bool.eq_false_iff.mpr hany_t
                  have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
                    unfold _root_.Link.Nd.Host.NeedsDad
                    have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
                    rw [ht1, hany_f]; rfl
                  have hp_nw : p_new sol = false := by
                    dsimp only [p_new, own']
                    simp only [hnd_t, ↓reduceIte, List.any_eq_false, List.mem_append, List.mem_singleton]
                    intro o ho
                    rcases ho with ho_w | rfl
                    · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
                      have hne' : o.address ≠ ip6Of address := by simpa using hne
                      simp [htarget, hne']
                    · simp [entry_q]
                  simp [p_comb, hp_nw]
              simp only [hk, List.filter_cons, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hp_cb] at ih ⊢
              exact ih
          · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
            have hblist : (sol.target.toList == bytes16 address) = false := by
              rw [beq_eq_false_iff_ne]; intro e; exact hne_ip ((hbytes_eq_iff sol.target).mp e)
            have hp_in : p_inner sol = true := by dsimp only [p_inner]; rw [hblist]; rfl
            have hp_nw : p_new sol = true := by
              dsimp only [p_new, own']
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              refine List.any_eq_true.mpr ⟨o, ?_, by simp only [Bool.and_eq_true, beq_iff_eq]; exact hop⟩
              split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩)
            have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
            have hany_eq : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := by
              simp only [ndNaAnycastOf]
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨o, ho, h1, h2⟩
                dsimp only [q', own'] at ho
                split_ifs at ho
                all_goals
                  rcases List.mem_append.mp ho with ho_w | ho_s
                  · exact ⟨o, (List.mem_filter.mp ho_w).1, h1, h2⟩
                  · simp only [List.mem_singleton] at ho_s; subst ho_s; exact absurd h1.symm hne_ip
              · rintro ⟨o, ho, h1, h2⟩
                refine ⟨o, ?_, h1, h2⟩
                dsimp only [q', own']
                split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩)
            have hrep_eq : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
              simp only [ndNaReplyOf, hany_eq]
            have hba : (out.source != address) = true := by simp [heq]
            have hrel' : NdNaRel c q' s.address out sol := {
              received_le := hrel.received_le
              header_source := by rw [hrep_eq]; exact hrel.header_source
              destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
              option_eq := by rw [hrep_eq]; exact hrel.option_eq
              target_link_ok := by
                have htl := hrel.target_link_ok
                change match out.target_link with
                  | .Known =>
                      if _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination then
                        macOf out.to = _root_.Link.Nd.multicastMac (ndNaReplyOf q'.nd.own s.address sol).destination
                      else
                        ∀ en, q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination = some en → en.reach ≠ .incomplete →
                          en.linkAddr = some (macOf out.to)
                  | .Resolve =>
                      _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s.address sol).destination = false ∧
                      (q.nd.cache (ndNaReplyOf q'.nd.own s.address sol).destination).all (·.reach == .incomplete) = true
                rw [hrep_eq]; exact htl
              anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
              target_assigned := hp_nw
              target_nonmcast := hrel.target_nonmcast
              target_nonzero := hrel.target_nonzero
              src_nonloopback := hrel.src_nonloopback
              src_nonmcast := hrel.src_nonmcast
              icmp_type := hrel.icmp_type
              icmp_valid := hrel.icmp_valid
              icmp_target := hrel.icmp_target }
            cases hk : keep_na with
            | true =>
              simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
              exact .cons hrel' ih
            | false =>
              simp only [hk, List.filter_cons, hba, hp_cb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
              exact .cons hrel' ih
      exact hgen _ _ hl
    exact ⟨dr.filter p_comb, lv.filter p_comb, hperm_f, hdrop_f, hl_f⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hrs_post : RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)) := by
    cases he : s1.nd.enabled with
    | No =>
      rw [he] at hs2_en
      right; rw [hs'_nd]
      exact ⟨hs2_en.2.1, hs2_sol_act he⟩
    | Yes =>
      rw [he] at hs2_en
      left
      exact {
        solicitations := by rw [hs'_nd]; exact hs2_en.2.1.trans (by rw [hs1_nd_eq])
        enabled_at := by rw [hs'_nd]; exact hs2_en.1.trans (by rw [hs1_nd_eq])
        rs_delay := by rw [hs'_nd]; exact hs2_en.2.2.2.1.trans (by rw [hs1_nd_eq])
        last_rs := by rw [hs'_nd]; exact hs2_en.2.2.2.2.trans (by rw [hs1_nd_eq])
        solicit_at := by rw [hs'_nd]; exact Or.inl (hs2_en.2.2.1.trans (by rw [hs1_nd_eq])) }
  have keepsCapacity (cap : ResolutionCapacity s) : ResolutionCapacity s' := by
    have oldLength : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq]
      simp [ringElems]
    have length := congrArg List.length hs'_upeq
    by_cases ordinary : s.owed_up_len.val < 16
    · have room : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
        simp [inv.maxOwedUp_eq, oldLength, Nat.not_le.mpr ordinary]
      have single : reports.length ≤ 1 := by
        dsimp only [reports]
        split <;> simp
      rw [room] at length
      simp [ringElems, oldLength] at length
      exact resolution_capacity_of_ordinary_length s' (by omega)
    · have full : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
        simp [inv.maxOwedUp_eq, oldLength, Nat.le_of_not_gt ordinary]
      rw [full] at length
      simp [ringElems, oldLength] at length
      exact cap.frame hs'_keep.neighbours (by rw [hs'_nd]) (by omega)
  refine ⟨s', own', reports, q', hinst_exec, hstep, hrs_post, ?_, keepsCapacity⟩
  exact
    { hinv_m with
      medium := by rw [hs'_keep.medium]; exact inv.medium
      station_hw := by rw [hs'_keep.address]; exact inv.station_hw
      station_mac := by rw [hs'_keep.address]; exact inv.station_mac
      station_timeout := by rw [hs'_keep.keep_ms]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hs'_keep.keep_ms]; exact inv.keep_ms_eq
      transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
      dad_one := by rw [hs'_nd]; exact inv.dad_one
      loopback_s := by rw [hs'_nd]; exact inv.loopback_s
      clock_eq := by rw [hs'_keep.now]; exact inv.clock_eq
      addrs4_len := by rw [hs'_keep.addresses_len]; exact inv.addrs4_len
      addrs4_nodup := by rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_eq
      nb_nodup := by rw [hs'_keep.neighbours]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now, hs'_keep.unheld_since]; exact inv.table_in_nb
      table_pro := by rw [hs'_keep.now]; exact inv.table_pro
      asked_bound := by rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
      nb_asked_le := by rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
      unheld_le := by rw [hs'_keep.now, hs'_keep.unheld_since]; exact inv.unheld_le
      arp_due_bound := by rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.unheld_since, hs'_keep.arp_due]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
      owed_start_lt := by rw [hs'_keep.owed_start]; exact hs1a_ost
      owed_len_le := by rw [hs'_keep.owed_len]; exact hs1a_olen
      owed_arp_rel := by
        rw [hs'_keep.address, hs'_keep.owed, hs'_keep.owed_start, hs'_keep.owed_len, hs1a_arps]
        exact inv.owed_arp_rel
      owed_nd_rel := howed_nd'
      owed_up_start_lt := hs'_ust
      owed_up_len_le := hs'_ulen
      owed_up_eq := hs'_upeq.symm
      own_len_le := by rw [hs'_nd]; dsimp only; omega
      own_nonzero := by
        intro j hj o hget; rw [hs'_nd] at hj hget; dsimp only at hj hget
        rw [ht_own_val] at hget
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget; rw [hown_props.1]; exact ⟨haddr_nz, haddr_ne1, haddr_nm⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j (by omega) o hget
          exact inv.own_nonzero j' hj' o hget'
      own_nodup := by
        rw [hs'_nd]; dsimp only; rw [ht_own_take, List.map_append, List.map_singleton, List.nodup_append]
        have hs1_nodup : ((s1.nd.own.val.take s1.nd.own_len.val).map nd.Own.address).Nodup := by
          rw [hs1_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
        refine ⟨hs1_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
        rw [hown_props.1]; exact hnot_in_s1 o ho
      own_eq := hown_eq'
      dups_mem := by
        intro a; rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, hs1_take]
        constructor
        · rintro ⟨d, hd⟩
          obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
          obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
          refine ⟨o, List.mem_append_left _ (List.mem_filter.mpr ⟨ho, ?_⟩), hst, hip⟩
          have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
          have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
          simp [hne_u]
        · rintro ⟨o, ho, hst, hip⟩
          rcases List.mem_append.mp ho with ho1 | hos
          · obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho1
            obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
            refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
            have hne_u : o.address ≠ address := by simpa using ho_ne
            have hne_list : a.toList ≠ bytes16 address := fun e => hne_u (ip6Of_inj (hip.trans ((hbytes_eq_iff a).mp e)))
            simp [hne_list]
          · simp only [List.mem_singleton] at hos; subst hos
            rcases hown_props.2.2.1 with h | h <;> rw [h] at hst <;> cases hst
      dups_false := fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
      own_dad_inv := by
        intro j hj o hget hst; rw [hs'_nd] at hj hget ⊢; dsimp only at hj hget ⊢
        rw [ht_own_val] at hget; rw [hs'_keep.now]
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget
          obtain ⟨hdad, hdlv, hnv⟩ := hown_props.2.2.2.2.2 hst
          have hip_list : (ip6Of own_new.address).toList = bytes16 address := by rw [hown_props.1]; exact ip6Of_toList address
          refine ⟨by rw [hdad]; decide, by rw [hdad], by dsimp only [q']; simp [hip_list],
            fun _ => ⟨by dsimp only [q']; simp [hip_list], by dsimp only [q']; simp [hip_list, hdlv, ownRetryAt, hnv]⟩,
            fun h1 => by rw [hdad] at h1; cases h1⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          have hj_lt1 : j < s1.nd.own_len.val := by omega
          have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
          have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
          have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
            hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
          simpa [q', hne_list] using inv.own_dad_inv j' hj' o hget' hst
      own_refused_inv := by
        intro j hj o hget hst; rw [hs'_nd] at hj hget; dsimp only at hj hget ⊢
        rw [ht_own_val] at hget; rw [hs'_keep.now]
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget
          obtain ⟨-, -, hnv⟩ := hown_props.2.2.2.2.2 hst
          have hip_list : (ip6Of own_new.address).toList = bytes16 address := by
            rw [hown_props.1]; exact ip6Of_toList address
          refine ⟨by dsimp only [q']; simp [hip_list, hnv], fun t ht => by rw [hnv] at ht; cases ht⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          have hj_lt1 : j < s1.nd.own_len.val := by omega
          have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
          have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
          have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
            hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
          simpa [q', hne_list] using inv.own_refused_inv j' hj' o hget' hst
      active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
      cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
      cache_eq := by rw [hs'_nd]; exact inv.cache_eq
      cache_fields := by
        intro n hn hnz; rw [hs'_nd] at hn
        have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
        rw [hdl, hs'_keep.now]; exact inv.cache_fields n hn hnz
      cache_failed := by rw [hs'_nd]; exact inv.cache_failed
      nd_cooldown := by rw [hs'_nd, hs'_keep.now]; exact inv.nd_cooldown
      owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hs'_nd, hs'_keep.now]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hs'_keep.now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
      routers_eq := by rw [hs'_nd]; exact inv.routers_eq
      routers_fields := by rw [hs'_nd, hs'_keep.now]; exact inv.routers_fields
      dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hs'_nd]; exact inv.dests_eq
      vars_eq := by rw [hs'_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
      enabled_eq := by
        rw [hs'_nd]; dsimp only [q']
        have hen_s1 : s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at := by
          rw [hs1_nd_eq]; exact ⟨rfl, rfl⟩
        have hqen := inv.enabled_eq
        cases he : s.nd.enabled with
        | No =>
          rw [he] at hqen; rw [hqen]
          have h1 : s1.nd.enabled = .No := hen_s1.1.trans he
          rw [h1] at hs2_en; rw [hs2_en.1]
        | Yes =>
          rw [he] at hqen; rw [hqen]
          have h1 : s1.nd.enabled = .Yes := hen_s1.1.trans he
          rw [h1] at hs2_en; rw [hs2_en.1, hen_s1.2]
      enabled_inv := by
        rw [hs'_nd, hs'_keep.now]; dsimp only
        refine ⟨fun h => (nomatch h), fun _ => ?_⟩
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No => rw [he] at hs2_en; exact ⟨by rw [hs2_en.1], hs2_en.2.2.1, hs2_en.2.2.2.1⟩
        | Yes =>
          rw [he] at hs2_en
          have h1 := inv.enabled_inv.2 (hen_s1.symm.trans he)
          have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
          have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
          exact ⟨by rw [hs2_en.1, hea]; exact h1.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.2⟩
      rs_len := by
        rw [hs'_nd, hs'_keep.now]; dsimp only [q']
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
          rw [hs2_en.2.1, ← h0]; exact inv.rs_len
        | Yes =>
          rw [he] at hs2_en
          have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
          rw [hs2_en.2.1, hsol]; exact inv.rs_len
      rs_last := by
        rw [hs'_nd, hs'_keep.now]; dsimp only [q']
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          exact ⟨fun _ => hs2_en.2.2.2.2, fun h => absurd hs2_en.2.1 h⟩
        | Yes =>
          rw [he] at hs2_en
          have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
          have hlrs : s1.nd.last_rs = s.nd.last_rs := by rw [hs1_nd_eq]
          rw [hs2_en.2.1, hsol, hs2_en.2.2.2.2, hlrs]; exact inv.rs_last
      rs_solicit_at := by
        rw [hs'_nd]; dsimp only [q']; intro hne
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
          have hrs_nil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by have := inv.rs_len.1; rw [h0] at this; exact this)
          rw [hrs_nil, hs2_en.1]
          refine ⟨rfl, ⟨by simp, by simp, .nil, by simp⟩, fun a ha => ?_, by simp⟩
          have hle := inv.rs_len.2.2 a ha
          have h1 := hs2_en.2.2.1
          omega
        | Yes =>
          rw [he] at hs2_en
          have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
          have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
          have hsa : s1.nd.solicit_at = s.nd.solicit_at := by rw [hs1_nd_eq]
          rw [hs2_en.1, hea, hs2_en.2.2.2.1, hrd]
          exact ⟨rfl, (inv.rs_solicit_at (by rw [← hsa, ← hs2_en.2.2.1]; exact hne)).2⟩
      due_bound := by
        unfold dueBound; rw [hs'_nd, hs'_keep.due]; dsimp only
        have hdb1 := hs1_due_b
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro j hj o hget hst
          rw [ht_own_val] at hget
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget; exact hs3_eq_due.2.2 hst
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            have := hdb1.2.1 j (by omega) o hget hst; omega
        · intro n hn hnz
          have h1 := hdb1.2.2.1 n (by rw [hs1_nd_eq]; exact hn) hnz
          have hns_eq : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_nd_eq]
          rw [hns_eq] at h1
          exact ⟨by omega, fun hwn => by have := h1.2 hwn; omega⟩
        · intro r hr hnz
          have := hdb1.2.2.2 r (by rw [hs1_nd_eq]; exact hr) hnz; omega }

end LinkLayerNdCore
