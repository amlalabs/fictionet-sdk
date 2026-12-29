import LinkLayer.Lemmas.NoHangs.RankParts
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.Deps.Now

/-! # The ND frames `emit` writes and a refused DAD probe keep `nhRank`

`emit_dad`, `emit_ns`, `emit_rs` and `dad_refused` each change one part of
Neighbor Discovery's state and store `next_due` of the result, so the ND
flag is down after them (`due_after_nd`). `emit_dad` and `dad_refused`
change one own address but not its state, so the core stays
(`emit_dad_rank`, `dad_refused_rank`); `emit_ns` lowers the core (the
progress burst falls and nothing else of it moves, `emit_ns_rank`);
`emit_rs` keeps or lowers it (`emit_rs_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerArp

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A link that stored `next_due` of a link with its ND state has the ND
flag down. -/
theorem due_after_nd {s' t : lm.State} {d : U64} (hd : discovery.Link.next_due lm.mem t = ok d)
    (own : t.nd.own_len.val ≤ 4) (nd : s'.nd = t.nd) (due : s'.due = d) :
    dueFlag s' = 0 := by
  apply dueFlag_zero
  rw [due, next_due_eq_pureNextDue t own hd, pureNextDue_of_nd nd]

/-- The tentative count reads the own addresses' states only. -/
theorem tentative_congr {s s' : lm.State}
    (states : s'.nd.own.val.map (·.state) = s.nd.own.val.map (·.state))
    (len : s'.nd.own_len = s.nd.own_len) :
    (s'.nd.own.val.take s'.nd.own_len.val).countP isTentative =
      (s.nd.own.val.take s.nd.own_len.val).countP isTentative := by
  have key : ∀ l : List nd.Own, l.countP isTentative =
      (l.map (·.state)).countP (fun st => match st with | .Tentative => true | _ => false) := by
    intro l; rw [List.countP_map]; rfl
  rw [key, key, List.map_take, List.map_take, states, len]

/-- Setting an own address to one of the same state keeps the states. -/
theorem own_states_set {l : List nd.Own} {i : Nat} {u : nd.Own} (hi : i < l.length)
    (same : u.state = (l[i]'hi).state) :
    (l.set i u).map (·.state) = l.map (·.state) := by
  rw [List.map_set, same]
  have : (l.map (·.state))[i]'(by simpa using hi) = (l[i]'hi).state := List.getElem_map ..
  rw [← this, List.set_getElem_self]

/-- What `index_mut_usize` on an array's slice writes back. -/
theorem array_index_mut_set {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize)
    {x : α} {back : α → Slice α} (hi : i.val < a.val.length)
    (h : Slice.index_mut_usize a.to_slice i = ok (x, back)) (v : α) :
    (arrayMutBack a (back v)).val = a.val.set i.val v ∧ a.val[i.val]? = some x := by
  obtain ⟨⟨entry, back'⟩, run, value, writeback⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec a.to_slice i (by simpa [Slice.length, Array.val_to_slice] using hi))
  obtain ⟨sameEntry, sameBack⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans h))
  subst sameEntry sameBack
  have hb : (back' v).val = a.val.set i.val v := by
    rw [show back' v = a.to_slice.set i v from congrFun writeback v, slice_set_val, Array.val_to_slice]
  refine ⟨(arrayMutBack_val a _ (by rw [hb, List.length_set]; exact a.property)).trans hb, ?_⟩
  rw [List.getElem?_eq_getElem hi]
  simp only [Array.val_to_slice] at value
  rw [value]

/-- The core when only the own addresses changed, keeping their states. -/
theorem core_own_states {s s' : lm.State}
    (frame : s'.nd = { s.nd with own := s'.nd.own }) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (states : s'.nd.own.val.map (·.state) = s.nd.own.val.map (·.state)) :
    coreWakeRank s' = coreWakeRank s := by
  have own_len : s'.nd.own_len = s.nd.own_len := by rw [frame]
  have tent := tentative_congr states own_len
  unfold coreWakeRank knownNdCount
  rw [tent, owed, start, len]
  rw [frame]

/-- Writing back one own address of the same state, then storing
`next_due`, keeps the core and puts the ND flag down. -/
theorem own_update_rank {s s' : lm.State}
    (hnd : s'.nd = { s.nd with own := s'.nd.own }) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (nb : s'.neighbours = s.neighbours) (arp : s'.arp_due = s.arp_due)
    (addr : s'.addresses_len = s.addresses_len)
    (states : s'.nd.own.val.map (·.state) = s.nd.own.val.map (·.state)) (zero : dueFlag s' = 0) :
    nhRank s' ≤ nhRank s :=
  nhRank_le (le_of_eq (core_own_states hnd owed start len states))
    (le_of_eq (arpAsksLeft_congr nb)) (le_of_eq (arpFlag_congr arp addr nb))
    (by rw [zero]; exact Nat.zero_le _)

/-- **`emit_dad` keeps the rank's core and puts the ND flag down.** -/
theorem emit_dad_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64} {idx : Usize}
    {out out' : Slice U8} (hidx : idx.val < s.nd.own_len.val)
    (run : discovery.Link.emit_dad lm.mem s now idx out = ok (s', out')) :
    nhRank s' ≤ nhRank s := by
  unfold discovery.Link.emit_dad at run
  iterate 5 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  simp only [lift, Std.bind_ok] at run
  obtain ⟨deadline, -, run⟩ := Library.bind_ok_inv run
  simp only [link_places, Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨tested, back⟩, selected, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨sent, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, hdue, run⟩ := Library.bind_ok_inv run
  obtain ⟨hs', -⟩ := Prod.mk.inj (Result.ok_injective run)
  have own4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hi : idx.val < s.nd.own.val.length := by have := inv.own_len_le; omega
  have hget : s.nd.own.val[idx.val]'hi = tested := by
    have entry := (array_index_mut_set s.nd.own idx hi selected tested).2
    rw [List.getElem?_eq_getElem hi] at entry; exact Option.some.inj entry
  have states : s'.nd.own.val.map (·.state) = s.nd.own.val.map (·.state) := by
    rw [← hs']; dsimp only
    rw [(array_index_mut_set s.nd.own idx hi selected _).1]
    exact own_states_set hi (by rw [hget])
  exact own_update_rank (by rw [← hs']) (by rw [← hs']) (by rw [← hs']) (by rw [← hs'])
    (by rw [← hs']) (by rw [← hs']) (by rw [← hs']) states
    (due_after_nd hdue inv.own_len_le (by rw [← hs']) (by rw [← hs']))

/-- **`dad_refused` keeps the rank's core and puts the ND flag down.** -/
theorem dad_refused_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64} {idx : Usize}
    (hidx : idx.val < s.nd.own_len.val)
    (run : discovery.Link.dad_refused lm.mem s now idx = ok s') :
    nhRank s' ≤ nhRank s := by
  unfold discovery.Link.dad_refused at run
  simp only [lift, Std.bind_ok] at run
  obtain ⟨deadline, -, run⟩ := Library.bind_ok_inv run
  simp only [link_places, Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨tested, back⟩, selected, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨due, hdue, run⟩ := Library.bind_ok_inv run
  have hs' := Result.ok_injective run
  have own4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hi : idx.val < s.nd.own.val.length := by have := inv.own_len_le; omega
  have hget : s.nd.own.val[idx.val]'hi = tested := by
    have entry := (array_index_mut_set s.nd.own idx hi selected tested).2
    rw [List.getElem?_eq_getElem hi] at entry; exact Option.some.inj entry
  have states : s'.nd.own.val.map (·.state) = s.nd.own.val.map (·.state) := by
    rw [← hs']; dsimp only
    rw [(array_index_mut_set s.nd.own idx hi selected _).1]
    exact own_states_set hi (by rw [hget])
  exact own_update_rank (by rw [← hs']) (by rw [← hs']) (by rw [← hs']) (by rw [← hs'])
    (by rw [← hs']) (by rw [← hs']) (by rw [← hs']) states
    (due_after_nd hdue inv.own_len_le (by rw [← hs']) (by rw [← hs']))

/-- **`emit_rs` keeps or lowers the core and puts the ND flag down.** -/
theorem emit_rs_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {now : U64} {out out' : Slice U8}
    (timed : s.nd.solicit_at ≠ core.num.U64.MAX)
    (run : discovery.Link.emit_rs lm.mem s now out = ok (s', out')) :
    nhRank s' ≤ nhRank s := by
  unfold discovery.Link.emit_rs at run
  iterate 4 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨i, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, i1⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨due, hdue, run⟩ := Library.bind_ok_inv run
  obtain ⟨hs', -⟩ := Prod.mk.inj (Result.ok_injective run)
  have zero := due_after_nd hdue inv.own_len_le (s' := s') (by rw [← hs']) (by rw [← hs'])
  have core : coreWakeRank s' ≤ coreWakeRank s := by
    rw [← hs']
    unfold coreWakeRank knownNdCount
    dsimp only
    have hb : (s.nd.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne timed
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  exact nhRank_le core (le_of_eq (arpAsksLeft_congr (by rw [← hs'])))
    (le_of_eq (arpFlag_congr (by rw [← hs']) (by rw [← hs']) (by rw [← hs'])))
    (by rw [zero]; exact Nat.zero_le _)

/-- **`emit_ns` lowers the core and puts the ND flag down.** -/
theorem emit_ns_rank {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {place : Usize} {out out' : Slice U8}
    (hplace : place.val < s.nd.cache.val.length) {n : nd.Neighbour6}
    (hn : s.nd.cache.val[place.val]? = some n) (ready : LinkLayerNdWire.nsReadyPred s s.now n)
    (run : discovery.Link.emit_ns lm.mem s s.now place out = ok (s', out')) :
    nhRank s' ≤ nhRank s := by
  have lt := LinkLayerTop.emit_ns_burst_lt inv place out out' hplace n hn ready run
  unfold discovery.Link.emit_ns at run
  iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, back⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, hdue, run⟩ := Library.bind_ok_inv run
  obtain ⟨hs', -⟩ := Prod.mk.inj (Result.ok_injective run)
  have zero := due_after_nd hdue inv.own_len_le (s' := s') (by rw [← hs']) (by rw [← hs'])
  have e1 : dadUnsentCount s' = dadUnsentCount s := by rw [← hs']; rfl
  have e2 : rsBurst s' = rsBurst s := by rw [← hs']; rfl
  have e3 : arpBurst s' = arpBurst s := by rw [← hs']; rfl
  have e4 : s'.owed_len = s.owed_len := by rw [← hs']
  have core : coreWakeRank s' < coreWakeRank s := by
    unfold linkBurst at lt
    rw [e1, e2, e3, e4] at lt
    omega
  exact nhRank_le (le_of_lt core) (le_of_eq (by rw [← hs']; rfl)) (le_of_eq (by rw [← hs']; rfl))
    (by rw [zero]; exact Nat.zero_le _)

end LinkNoHangs
