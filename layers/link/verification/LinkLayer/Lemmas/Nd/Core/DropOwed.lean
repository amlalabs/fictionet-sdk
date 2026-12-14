import LinkLayer.Inv.State.FrameTactic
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
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Inv.State.DeferredNowFresh

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `owedArps_filter_nd_only`, `owedNds_filter_nd_only`, `drop_owed_na_loop_spec`, `drop_owed_na_spec`, `drop_owed_na_to_loop_spec`, `drop_owed_na_to_spec`, `FailResolution6RoomPost`, `fail_resolution6_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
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
      · simp only [h, owedArps, List.filterMap_cons]; exact ih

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
      · simp only [h]; exact ih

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
          ok (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
            s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.upward_notices,
            s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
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
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice]; omega))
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
  simp only [array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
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
          ok (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
            s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.upward_notices,
            s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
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
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice]; omega))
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
  simp only [array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  rw [hlen8]
  obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
    drop_owed_na_to_loop_spec dst s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
  rw [hs', Std.bind_ok]
  exact ⟨s', rfl, hs'_eq, hs'_st, hs'_le, by simpa [keep] using hs'_ring⟩

/-- What `fail_resolution6_room` gives about `s'`, the state before the
failed router is passed over (`pass_router`), and `dl`. -/
structure FailResolution6RoomPost (s : ArrayLink) (now : U64) (address : U128) (place : Usize) (n : nd.Neighbour6) (s' : ArrayLink) (dl : Aeneas.Std.U64) : Prop where
  run : discovery.Link.fail_resolution6 Mem s now address = discovery.Link.pass_router Mem s' address
  deadline_val : dl.val = min (min U64.max (now.val + s.unreachable_ms.val)) (U64.max - 1)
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
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [OwedUp.Unreachable address n.resolution]
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  owed_ring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter (fun
        | .Arp _ => true
        | .Nd out => !((out.destination == address) && (out.destination != nd.ALL_NODES)))

/-- `fail_resolution6` with room in the upward queue: it queues the
unreachable notice, drops the advertisements waiting on the neighbour, marks
the neighbour's row failed with the cooldown deadline (`unreachable_ms`
from `now`) and schedules that deadline, giving `s'`; then it passes over
the neighbour when it is a listed router (`pass_router`). -/
theorem fail_resolution6_room (s : ArrayLink) (now : U64) (address : U128)
    (hst : s.owed_up_start.val < 32) (hroom : s.owed_up_len.val < 32)
    (hos : s.owed_start.val < 8) (hol : s.owed_len.val ≤ 8)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (haddr : n.address = address) (hnz : address ≠ 0#u128)
    (hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address) :
    ∃ s' dl, FailResolution6RoomPost s now address place n s' dl := by
  obtain ⟨idx, place_post⟩ := place_spec s.nd address
  have hidx_v : idx.val = place.val := by
    by_contra hneq
    rcases Nat.lt_or_gt_of_ne hneq with h | h
    · obtain ⟨_, nb, hnb, hnba⟩ := place_post.found (by omega)
      exact hfirst idx.val h nb hnb hnba
    · exact place_post.no_dup hnz place.val h n hn haddr
  have hidx_lt : idx < 8#usize := by
    have : idx.val < 8 := by omega
    exact this
  have hidx_len : idx.val < s.nd.cache.val.length := by rw [cache_len_8]; omega
  have hread : Slice.index_usize s.nd.cache.to_slice idx = ok n := by
    obtain ⟨item, read, item_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice idx (by
        simpa only [Slice.length, Array.val_to_slice] using hidx_len))
    have value := List.getElem?_eq_getElem hidx_len
    conv_lhs at value => rw [hidx_v, hn]
    simp only [Array.val_to_slice] at item_eq
    rw [item_eq] at read
    rw [← Option.some.inj value] at read
    exact read
  have hrun : discovery.Link.fail_resolution6 Mem s now address = _ := discovery.Link.fail_resolution6.eq_1 ..
  rw [place_post.run, Std.bind_ok, cache_len_eq, Std.bind_ok,
    ite_eq_left_of_eq_true _ _ (eq_true hidx_lt)] at hrun
  simp only [array_as_ref_eq, hread, Std.bind_ok, uncurry_apply_pair] at hrun
  rw [up_capacity_spec, Std.bind_ok] at hrun
  obtain ⟨s1, queue_up_post⟩ :=
    queue_up_spec s (OwedUp.Unreachable address n.resolution) 32#usize hst (by decide) hroom
  have hs1_len := queue_up_post.len_eq
  have hs1_eq := queue_up_post.frame
  have hs1_ring := queue_up_post.ring
  simp only [queue_up_post.run, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at hrun
  have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧ s1.nd = s.nd := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s2, hs2, hs2_eq, hs2_st, hs2_len, hs2_ring⟩ :=
    drop_owed_na_to_spec s1 address (by rw [hs1_owed.2.1]; exact hos) (by rw [hs1_owed.2.2.1]; exact hol)
  rw [hs2, Std.bind_ok, cache_len_eq, Std.bind_ok,
    ite_eq_left_of_eq_true _ _ (eq_true hidx_lt)] at hrun
  have hnd2 : s2.nd = s.nd := by rw [hs2_eq]; exact hs1_owed.2.2.2
  have hs2_hold : s2.unreachable_ms = s.unreachable_ms := by rw [hs2_eq, hs1_eq]
  obtain ⟨dl, hdl, hdlv, hdl_lt⟩ := active_at_val (core.num.U64.saturating_add now s2.unreachable_ms)
  simp only [lift, Std.bind_ok, hdl, array_as_mut_eq, uncurry_apply_pair] at hrun
  have hs2_idx_len : idx.val < s2.nd.cache.val.length := by rw [cache_len_8]; omega
  obtain ⟨⟨n1, back⟩, hmut, hn1v, hback⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s2.nd.cache.to_slice idx (by simp [Slice.length, Array.val_to_slice]; omega))
  have hn1 : n1 = n := by
    simp only [Array.val_to_slice] at hn1v
    have hget2 : s2.nd.cache.val[idx.val]? = some n := by rw [hnd2, hidx_v]; exact hn
    have h := List.getElem?_eq_getElem hs2_idx_len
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
  · rw [hdlv, Library.u64_saturating_add_val, hs2_hold]
  · rw [hs2_eq, hs1_eq]
  · simp only [hs2_f.2.2.2.2]
  · simp only [hs2_f.2.2.1, hs1_len]
  · simp only [hs2_f.1, hs2_f.2.1, hs2_f.2.2.1]; exact hs1_ring
  · exact hs2_st
  · rw [← hs1_owed.2.2.1]; exact hs2_len
  · rw [hs2_ring, hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]

end LinkLayerNdCore
