import Library
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Constants
import LinkLayer.Effect.FreePlace
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.FreedAt
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.U64
import LinkLayer.Record.Clause.Calls

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `place_of_spec`, `free_place_spec`, `address4_step`, `address4_spec_at`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 3: ARP cache queries & timer helpers -/

/-- What `place_of_spec` gives about `idx`. -/
structure PlaceOfSpecPost (s : lm.State) (addr : U32) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.place_of lm.mem s addr = ok idx
  idx_le : idx.val ≤ s.neighbours.val.length
  found : (idx.val < s.neighbours.val.length → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr)
  none_before : (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr)

theorem place_of_spec (s : lm.State) (addr : U32)
    (hnodup : ∀ i j, i < s.neighbours.val.length → j < s.neighbours.val.length → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hused : s.neighbours_used.val ≤ s.neighbours.val.length ∧
      ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.failed.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    ∃ idx, PlaceOfSpecPost s addr idx := by
  have hl : s.neighbours.to_slice.length = s.neighbours.val.length := by simp [Slice.length, nb_slice_val]
  have hused_le : s.neighbours_used.val ≤ s.neighbours.to_slice.length := by rw [hl]; exact hused.1
  have of_loop : ∀ (idx : Usize),
      ((idx.val < s.neighbours_used.val ∧ LinkStationSend.addrAt s.neighbours.to_slice idx.val = some addr ∧
        ∀ j, j < idx.val → LinkStationSend.addrAt s.neighbours.to_slice j ≠ some addr) ∨
       (idx.val = s.neighbours.to_slice.length ∧
        ∀ j, j < s.neighbours_used.val → LinkStationSend.addrAt s.neighbours.to_slice j ≠ some addr)) →
      idx.val ≤ s.neighbours.val.length ∧
      (idx.val < s.neighbours.val.length → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    intro idx hpost
    rcases hpost with ⟨hlt_u, hfound, hbefore⟩ | ⟨heq_len, hbefore⟩
    · refine ⟨by omega, fun _ => ?_, fun j hj n hn hne heq => ?_⟩
      · unfold LinkStationSend.addrAt at hfound
        rw [nb_slice_val] at hfound
        cases hget : s.neighbours.val[idx.val]? with
        | none => simp [hget] at hfound
        | some n =>
          rw [hget] at hfound
          cases hk : n.kept with
          | Empty => simp [hk] at hfound
          | Wanted | Unresolved => simp [hk] at hfound; exact ⟨n, rfl, by simp [hk], hfound⟩
          | Resolved => simp [hk] at hfound; exact ⟨n, rfl, by simp [hk], hfound⟩
      · have hno := hbefore j hj
        unfold LinkStationSend.addrAt at hno
        rw [nb_slice_val, hn] at hno
        cases hk : n.kept with
        | Empty => exact hne hk
        | Wanted | Unresolved => simp [hk, heq] at hno
        | Resolved => simp [hk, heq] at hno
    · rw [hl] at heq_len
      refine ⟨by omega, fun hlt => absurd heq_len (by omega), fun j hj n hn hne heq => ?_⟩
      by_cases hju : j < s.neighbours_used.val
      · have hno := hbefore j hju
        unfold LinkStationSend.addrAt at hno
        rw [nb_slice_val, hn] at hno
        cases hk : n.kept with
        | Empty => exact hne hk
        | Wanted | Unresolved => simp [hk, heq] at hno
        | Resolved => simp [hk, heq] at hno
      · exact hne (hused.2 j (by omega) (by omega) n hn).1
  by_cases hnz : s.neighbour_hint.until ≠ 0#u64
  · have hne : (s.neighbour_hint.until != 0#u64) = true := by simp [hnz]
    by_cases ha : s.neighbour_hint.address = addr
    · obtain ⟨hat_lt, n, hget, hres, hna, -, -⟩ := hhint hnz
      have hat8 : s.neighbour_hint.at.val < s.neighbours.val.length := by omega
      refine ⟨s.neighbour_hint.at, {
        run := ?_
        idx_le := by omega
        found := fun _ => ⟨n, hget, by rw [hres]; decide, hna.trans ha⟩
        none_before := fun j hj m hm hne' heq => ?_ }⟩
      · unfold fictionet_layer_link.Link.place_of
        simp only [link_places, Std.bind_ok, hne, ↓reduceIte, ha]
      · exact hnodup j s.neighbour_hint.at.val (by omega) hat8 (by omega) m n hm hget hne'
          (by rw [hres]; decide) (heq.trans (hna.trans ha).symm)
    · obtain ⟨idx, hidx, hpost⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.place_of_loop0_spec s.neighbours_used s.neighbours.to_slice addr 0#usize hused_le (Nat.zero_le _) (by simp))
      obtain ⟨h1, h2, h3⟩ := of_loop idx hpost
      refine ⟨idx, { run := ?_, idx_le := h1, found := h2, none_before := h3 }⟩
      unfold fictionet_layer_link.Link.place_of
      simp only [link_places, Std.bind_ok, hne, ↓reduceIte, ha]
      exact hidx
  · have hzero : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
    have hne : (s.neighbour_hint.until != 0#u64) = false := by simp [hzero]
    obtain ⟨idx, hidx, hpost⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.place_of_loop1_spec s.neighbours_used s.neighbours.to_slice addr 0#usize hused_le (Nat.zero_le _) (by simp))
    obtain ⟨h1, h2, h3⟩ := of_loop idx hpost
    refine ⟨idx, { run := ?_, idx_le := h1, found := h2, none_before := h3 }⟩
    unfold fictionet_layer_link.Link.place_of
    simp only [link_places, Std.bind_ok, hne, Bool.false_eq_true, ↓reduceIte]
    exact hidx

theorem free_place_spec (s : lm.State) (now : U64) :
    type_of% (free_arp_place_read s now) :=
  free_arp_place_read s now

/-! ## Part 4: IPv4 address requests (`address4`) -/

/-- The replies the rule still owes after an address request. -/
def repliesAfter (owed : List _root_.Link.Station.Owed) :
    fictionet_interface_packets.Address4Request → List _root_.Link.Station.Owed
  | .Install _ => owed
  | .Withdraw a => owed.filter fun o => o.reply.packet.spa != bytes4 a

/-- The RFC step of an IPv4 address request: its addresses become those the link holds after it, and the replies
for a withdrawn address go. -/
theorem address4_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s s' : lm.State}
    {rq : fictionet_interface_packets.Address4Request} (maxAddrs : c.maxAddrs4 = some 4)
    (entries : q.addrs4.Perm ((held4 s).map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a)))
    (nodup : (held4 s).Nodup) (done : Address4Done s rq s') :
    ∃ addrs4, _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq))
        { q with addrs4 := addrs4, arp := { q.arp with owed := repliesAfter q.arp.owed rq } } ∧
      addrs4.Perm ((held4 s').map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a)) ∧ (held4 s').Nodup := by
  have member : ∀ a, (_root_.Link.Eth.etherTypeIPv4, bytes4 a) ∈ q.addrs4 ↔ a ∈ held4 s := fun a => by
    rw [entries.mem_iff, List.mem_map]
    exact ⟨fun ⟨b, holds, same⟩ => bytes4_inj (Prod.mk.inj same).2 ▸ holds, fun holds => ⟨a, holds, rfl⟩⟩
  have count : q.addrs4.length = (held4 s).length := by rw [entries.length_eq, List.length_map]
  rw [done.held]
  cases rq with
  | Install a =>
    by_cases holds : a ∈ held4 s
    · have moved : (heldAfter (held4 s) (.Install a)).Perm (held4 s) := by
        rw [heldAfter, ite_eq_left holds]
        exact (List.perm_append_singleton _ _).trans (List.perm_cons_erase holds).symm
      exact ⟨q.addrs4, (ite_eq_right fun adds => adds.2.1 ((member a).mpr holds)).symm,
        entries.trans (moved.map _).symm, moved.nodup_iff.mpr nodup⟩
    · by_cases full : (held4 s).length = 4
      · rw [heldAfter, ite_eq_right holds, ite_eq_left full]
        refine ⟨q.addrs4, (ite_eq_right fun adds => ?_).symm, entries, nodup⟩
        have room := adds.2.2
        rw [maxAddrs, count, full] at room
        exact absurd room (by decide)
      · have room : ¬ 4 ≤ (held4 s).length := fun most =>
          full (Nat.le_antisymm (by rw [List.length_take, addrs_len_4]; exact Nat.min_le_right ..) most)
        rw [heldAfter, ite_eq_right holds, ite_eq_right full, List.map_append]
        refine ⟨_, (ite_eq_left ⟨bytes4_length a, fun has => holds ((member a).mp has), ?_⟩).symm,
          entries.append_right _, ?_⟩
        · rw [List.nodup_append]
          exact ⟨nodup, List.nodup_singleton _, fun x has y one => by
            rw [List.mem_singleton] at one
            exact fun same => holds (one ▸ same ▸ has)⟩
        · rw [maxAddrs, count]
          simpa using room
  | Withdraw a =>
    refine ⟨_, rfl, (entries.filter _).trans (.of_eq ?_), nodup.erase a⟩
    rw [show heldAfter (held4 s) (.Withdraw a) = (held4 s).erase a from rfl, nodup.erase_eq_filter, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    by_cases same : x = a
    · simp [same]
    · have differ : bytes4 x ≠ bytes4 a := fun octets => same (bytes4_inj octets)
      simp [bne, same, differ]

/-- A step for an IPv4 address request leaves Neighbor Discovery and the ARP table. -/
theorem address4_step_keeps {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {rq : fictionet_interface_packets.Address4Request}
    (step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q') :
    q'.nd = q.nd ∧ q'.arp.table = q.arp.table ∧ q'.arp.clock = q.arp.clock := by
  cases rq with
  | Install a =>
    simp only [_root_.Link.Calls.Step, readAddress4Request] at step
    subst step
    split <;> exact ⟨rfl, rfl, rfl⟩
  | Withdraw a =>
    simp only [_root_.Link.Calls.Step, readAddress4Request] at step
    subst step
    exact ⟨rfl, rfl, rfl⟩

/-- A request puts no Neighbor Discovery message in the queue. -/
theorem address4_no_nd {s s' : lm.State} {rq : fictionet_interface_packets.Address4Request}
    (len : s.addresses_len.val ≤ 4) (start : s.owed_start.val < 8) (queued : s.owed_len.val ≤ 8)
    (run : Link.address4 lm.mem s rq = ok s') (none : ∀ out, Owed.Nd out ∉ owedRing s) :
    ∀ out, Owed.Nd out ∉ owedRing s' := by
  obtain ⟨_, done⟩ := address4_held s rq len start queued
  cases Library.ok_inj (run.symm.trans done.run)
  intro out
  rw [done.owed]
  cases rq with
  | Install _ => exact none out
  | Withdraw _ => exact fun item => none out (List.mem_of_mem_filter item)

/-- A request leaves the advertisements owed. -/
theorem owedNds_after (owed : List Owed) (rq : fictionet_interface_packets.Address4Request) :
    owedNds (owedAfter owed rq) = owedNds owed := by
  cases rq with
  | Install _ => rfl
  | Withdraw a =>
    unfold owedAfter owedNds
    rw [List.filterMap_filter]
    congr 1
    funext item
    cases item with
    | Arp out => by_cases same : out.sender = a <;> simp [claims, same]
    | Nd out => simp [claims]

/-- An IPv4 address request leaves the Neighbor Discovery messages in the queue as they were. -/
theorem address4_owedNds {s s' : lm.State} {rq : fictionet_interface_packets.Address4Request}
    (len : s.addresses_len.val ≤ 4) (start : s.owed_start.val < 8) (queued : s.owed_len.val ≤ 8)
    (run : Link.address4 lm.mem s rq = ok s') : owedNds (owedRing s') = owedNds (owedRing s) := by
  obtain ⟨_, done⟩ := address4_held s rq len start queued
  cases Library.ok_inj (run.symm.trans done.run)
  rw [done.owed]
  exact owedNds_after _ rq

/-- The native replies left are the rule's. -/
theorem owedArps_after {mac : _root_.Link.Bytes} {owed : List Owed} {replies : List _root_.Link.Station.Owed}
    (rel : List.Forall₂ (ArpOwedRel mac) (owedArps owed) replies)
    (rq : fictionet_interface_packets.Address4Request) :
    List.Forall₂ (ArpOwedRel mac) (owedArps (owedAfter owed rq)) (repliesAfter replies rq) := by
  cases rq with
  | Install _ => exact rel
  | Withdraw a =>
    have left : owedArps (owedAfter owed (.Withdraw a)) =
        (owedArps owed).filter fun out => !decide (out.sender = a) := by
      unfold owedAfter owedArps
      rw [List.filterMap_filter, List.filter_filterMap]
      congr 1
      funext item
      cases item with
      | Arp out => by_cases same : out.sender = a <;> simp [claims, Option.filter, same]
      | Nd out => simp [claims]
    rw [left]
    change List.Forall₂ _ _ (replies.filter fun o => o.reply.packet.spa != bytes4 a)
    generalize owedArps owed = outs at rel
    clear left
    induction rel with
    | nil => exact .nil
    | @cons out reply _ _ one _ ih =>
      have spa : reply.reply.packet.spa = bytes4 out.sender := by rw [one.reply_packet]
      by_cases same : out.sender = a
      · rw [List.filter_cons_of_neg (by simp [same]), List.filter_cons_of_neg (by simp [spa, same])]
        exact ih
      · have differ : bytes4 out.sender ≠ bytes4 a := fun octets => same (bytes4_inj octets)
        rw [List.filter_cons_of_pos (by simp [same]), List.filter_cons_of_pos (by simp [spa, differ])]
        exact .cons one ih

/-- What `address4_spec_with_frame` gives about `s'`, `q'`. -/
structure Address4SpecWithFramePost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Address4Request) (s' : lm.State) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.address4 lm.mem s rq = ok s'
  step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q'
  inv : StateInv c s' q'
  frame : s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due,
                         owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }

/-- Address commands change the local IPv4 addresses, the ARP deadline and the replies owed. Made while the
Link's own clock may still be at an earlier `clock`: a poll with nothing due leaves it there. -/
theorem address4_spec_at {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {clock : U64}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s0 q', fictionet_layer_link.Link.address4 lm.mem { s with now := clock } rq = ok s0 ∧
      _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q' ∧
      StateInv c { s0 with now := s.now } q' ∧
      { s0 with now := s.now } =
        { s with addresses := s0.addresses, addresses_len := s0.addresses_len, arp_due := s0.arp_due,
                 owed := s0.owed, owed_start := s0.owed_start, owed_len := s0.owed_len } := by
  obtain ⟨s0, done⟩ := address4_held { s with now := clock } rq inv.addrs4_len inv.owed_start_lt inv.owed_len_le
  obtain ⟨addrs4, step, same, nodup⟩ :=
    address4_step (s := { s with now := clock }) inv.maxAddrs4_eq inv.addrs4_perm inv.addrs4_nodup done
  have ran := address4_frame lm.mem done.run
  have keep : LinkRecord.Keeps [.addresses, .addressesLen, .arpDue, .owed, .owedStart, .owedLen]
      s { s0 with now := s.now } := by
    frame_same [ran]
  refine ⟨s0, _, done.run, step, ?_, congrArg (fun link : lm.State => { link with now := s.now }) ran⟩
  exact LinkStateFrame.inv_frame inv [.addresses, .addressesLen, .arpDue, .owed, .owedStart, .owedLen]
    [.addrs4, .arpOwed] keep
    (by frame_same)
    (by
      state_frame_rest
      case addrs4Len => exact done.len
      case addrs4Nodup => exact nodup
      case addrs4Perm => exact same
      case owedStartLt => exact done.owedStart inv.owed_start_lt
      case owedLenLe => exact Nat.le_trans done.owedLen inv.owed_len_le
      case deferredNowFresh =>
        refine deferredNowFresh_of_sublist inv.deferred_now_fresh keep.now keep.last_deferral keep.prior_deferral
          fun out queued => ?_
        change out ∈ owedNds (owedRing s0) at queued
        rwa [done.owed, owedNds_after] at queued
      case owedArpRel =>
        change List.Forall₂ (ArpOwedRel (s0.address.val.map _root_.Link.ofWire)) (owedArps (owedRing s0)) _
        rw [done.owed, show s0.address = s.address from keep.address]
        exact owedArps_after inv.owed_arp_rel rq
      case owedNdRel =>
        obtain ⟨dropped, live, queued, late, rel⟩ := inv.owed_nd_rel
        refine ⟨dropped, live, queued, late, ?_⟩
        change List.Forall₂ _ (owedNds (owedRing s0)) live
        rw [done.owed, owedNds_after, keep.address]
        exact rel
      case arpDueBound =>
        intro pos n member kept want
        rcases done.due inv.notice_places.room.neighbour with ⟨count, due⟩ | set
        · refine Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val due)) ?_
          exact inv.arp_due_bound (count ▸ pos) n (keep.neighbours ▸ member) kept want
        · exact set.retry pos n member kept want)

/-- The same at the Link's own clock. -/
theorem address4_spec_with_frame {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', Address4SpecWithFramePost c s q rq s' q' := by
  obtain ⟨s', q', run, step, valid, -⟩ := address4_spec_at (clock := s.now) inv rq
  have run : fictionet_layer_link.Link.address4 lm.mem s rq = ok s' := run
  have whole : ({ s' with now := s.now } : lm.State) = s' := by rw [← (address4_keeps_parts lm.mem run).now]
  exact ⟨s', q', run, step, whole ▸ valid, address4_frame lm.mem run⟩

/-- Receiving without a table change does not learn a pair. -/
theorem station_learns_self (q : _root_.Link.Station.State)
    (sender : _root_.Link.Bytes) (t : Nat) :
    q.learns sender t q.table = false := by
  cases learned : q.learns sender t q.table with
  | false => rfl
  | true =>
    unfold _root_.Link.Station.State.learns at learned
    obtain ⟨entry, member, changed⟩ := List.any_eq_true.mp learned
    simp [member] at changed

/-- A frame that learned no pair does not clear an unanswered request. -/
theorem station_unanswered_after_self (q : _root_.Link.Station.State)
    (sender : _root_.Link.Bytes) (t : Nat) :
    q.unansweredAfter sender t q.table = q.unanswered := by
  simp [_root_.Link.Station.State.unansweredAfter, station_learns_self]

end LinkLayerArp
