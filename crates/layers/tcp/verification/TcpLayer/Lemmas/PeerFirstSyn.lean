import TcpProtoSpec.SendStream
import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.PeerSyns

/-! # The peer's first SYN segment

`peerSyn` is the first SYN segment processed; `peerSyns` lists the peer's initial SYN before its SYN,ACK. In a
connection log both begin with the same segment (`peerSyns_head`): once a SYN of the peer is processed, no
segment without ACK is (`ack_of_processed`, RFC 9293 section 3.10.7.4, fifth check, "if the ACK bit is off,
drop the segment and return"), so no initial SYN comes after a SYN,ACK. -/

open TcpProtoSpec
open TcpLayerTopInv (peerSyn_append)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

set_option autoImplicit false

namespace TcpLayerPeerFirstSyn

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}

/-- The synchronized checks process no segment without ACK. -/
theorem ack_of_synced (ok : SyncedActionOk cfg a p x .process) : x.seg.header.flags.ack = true := by
  cases off : x.seg.header.flags.ack
  · exfalso
    dsimp only [SyncedActionOk] at ok
    split at ok
    · split at ok
      · split at ok
        · rcases ok with bad | ⟨-, -, bad⟩ <;> cases bad
        · cases ok
      · split at ok <;> cases ok
    split at ok
    · rcases ok with bad | ⟨-, -, bad⟩ <;> cases bad
    split at ok
    · split at ok <;> cases ok
    split at ok
    · split at ok <;> cases ok
    cases ok
  · rfl

/-- Once a SYN of the peer is processed, every segment processed has an ACK. -/
theorem ack_of_processed (known : (peerSyn p).isSome = true) (recv : RecvOk net cfg a p x)
    (taken : x.d.action = .process) : x.seg.header.flags.ack = true := by
  have action := recv.action
  split at action
  · rw [taken] at action; cases action
  unfold ActionOk at action
  rw [taken] at action
  dsimp only at action
  split at action
  · cases action
  have late : phase a p = .synReceived ∨ phase a p = .synchronized := by
    unfold phase; rw [known]; split
    · exact .inr rfl
    · exact .inl rfl
  have checked : SyncedActionOk cfg a p x .process := by
    rcases late with ph | ph <;>
    · rw [ph] at action
      dsimp only at action
      rcases action with ⟨-, -, -, ⟨-, -, -, bad⟩ | ⟨-, bad⟩⟩ | action
      · rw [twReopenOk, taken] at bad; cases bad
      · split at bad
        · rw [twReopenOk, taken] at bad; cases bad
        · cases bad
      split at action
      · split at action <;> cases action
      split at action
      · cases action
      split at action
      · exact action
      split at action
      · exact action
      split at action
      · exact action
      · rcases action with bad | ⟨-, -, -, -, bad⟩ | ⟨-, -, -, good, -⟩
        · split at bad
          · cases bad
          · split at bad <;> cases bad
        · rcases bad with bad | ⟨-, -, bad⟩ <;> cases bad
        · exact good
  exact ack_of_synced checked

/-- With the first SYN processed a SYN,ACK, no initial SYN of the peer is processed. -/
theorem no_initial_of_synAck (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) {r : Rx}
    (first : peerSyn p = some r) (synAck : r.seg.header.flags.ack = true) : peerInitialSyn p = none := by
  induction p using List.reverseRecOn with
  | nil => cases first
  | append_singleton q e ih =>
    rw [withPrefix_snoc] at valid
    have before := fun pe member => valid pe (List.mem_append_left _ member)
    have last := valid (q, e) (List.mem_append_right _ (List.mem_singleton_self _))
    cases e with
    | received y =>
      unfold peerSyn rxs at first
      unfold peerInitialSyn rxs
      rw [List.filterMap_append, List.find?_append] at first ⊢
      cases known : peerSyn q with
      | some r' =>
        rw [show List.find? _ (List.filterMap Event.rx? q) = some r' from known, Option.some_or] at first
        have old := ih before (known.trans first)
        rw [show List.find? _ (List.filterMap Event.rx? q) = none from Option.map_eq_none_iff.mp old,
          Option.none_or, Option.map_eq_none_iff, List.find?_eq_none]
        intro z member initial
        obtain rfl : z = y := by simpa [Event.rx?] using member
        simp only [Segment.isInitialSyn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at initial
        have := ack_of_processed (by rw [known]; rfl) last.recv_ok initial.2
        rw [initial.1.2] at this; cases this
      | none =>
        have none_ : List.find? (fun r : Rx => r.seg.isSyn && r.d.action == .process)
            (List.filterMap Event.rx? q) = none := known
        rw [none_, Option.none_or] at first
        obtain rfl : r = y := by simpa [Event.rx?] using List.mem_of_find?_eq_some first
        rw [Option.map_eq_none_iff, Option.or_eq_none_iff, List.find?_eq_none, List.find?_eq_none]
        constructor
        · intro z member initial
          refine List.find?_eq_none.mp none_ z member ?_
          simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
          simp [Segment.isSyn, initial.1.1, initial.2]
        · intro z member initial
          obtain rfl : z = r := by simpa [Event.rx?] using member
          simp [Segment.isInitialSyn, synAck] at initial
    | _ =>
      have same (f : Rx → Bool) (e : Event) (other : e.rx? = none) :
          (rxs (q ++ [e])).find? f = (rxs q).find? f := by
        simp [rxs, List.filterMap_append, other]
      unfold peerSyn at first
      unfold peerInitialSyn
      rw [same _ _ rfl] at first ⊢
      exact ih before first

/-- Before a SYN of the peer is processed no SYN,ACK counts. -/
theorem firstSynAck_none (unknown : peerSyn p = none) : TcpLayerOldSyn.firstSynAck p = none := by
  have noSyn := fun r member => List.find?_eq_none.mp (show List.find? _ (rxs p) = none from unknown) r member
  unfold TcpLayerOldSyn.firstSynAck
  rw [List.findSome?_eq_none_iff]
  rintro ⟨q, e⟩ member
  obtain ⟨rest, split_⟩ := TcpLayerOldSyn.split_of_withPrefix member
  have inside (z : Rx) (is : z ∈ rxs (q ++ [e])) : z ∈ rxs p := by
    rw [split_]; unfold rxs at is ⊢; rw [List.filterMap_append]; exact List.mem_append_left _ is
  cases e with
  | received y =>
    dsimp only
    split
    · rename_i counted
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at counted
      obtain ⟨isSynAck, taken | crossed⟩ := counted
      · refine absurd ?_ (noSyn y (inside y (by simp [rxs, List.filterMap_append, Event.rx?])))
        simp only [Segment.isSynAck, Bool.and_eq_true] at isSynAck
        simp [Segment.isSyn, isSynAck.1, taken]
      · have tests := crossingSynAckTests_of crossed
        unfold crossingSynAckTests at tests
        split at tests
        · rename_i t _ found
          have initial := List.find?_some found
          refine absurd ?_ (noSyn t (inside t ?_))
          · simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
            simp [Segment.isSyn, initial.1.1, initial.2]
          · have := List.mem_of_find?_eq_some found
            unfold rxs at this ⊢; rw [List.filterMap_append]; exact List.mem_append_left _ this
        · cases tests
    · rfl
  | _ => rfl

/-- Before a SYN of the peer is processed no initial SYN is. -/
theorem no_initial_of_none (unknown : peerSyn p = none) : peerInitialSyn p = none := by
  unfold peerInitialSyn
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro z member initial
  refine List.find?_eq_none.mp (show List.find? _ (rxs p) = none from unknown) z member ?_
  simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
  simp [Segment.isSyn, initial.1.1, initial.2]

/-- The first SYN processed, when it is a SYN,ACK, is the SYN,ACK that counts. -/
theorem firstSynAck_of_synAck {r : Rx} (first : peerSyn p = some r) (synAck : r.seg.header.flags.ack = true) :
    TcpLayerOldSyn.firstSynAck p = some r.seg := by
  induction p using List.reverseRecOn with
  | nil => cases first
  | append_singleton q e ih =>
    cases e with
    | received y =>
      rw [TcpLayerOldSyn.firstSynAck_snoc]
      cases known : peerSyn q with
      | some r' =>
        rw [peerSyn_append known] at first
        rw [ih (known.trans first)]; rfl
      | none =>
        rw [firstSynAck_none known]
        unfold peerSyn rxs at first
        rw [List.filterMap_append, List.find?_append,
          show List.find? _ (List.filterMap Event.rx? q) = none from known, Option.none_or] at first
        obtain rfl : r = y := by simpa [Event.rx?] using List.mem_of_find?_eq_some first
        have taken := List.find?_some first
        simp only [Segment.isSyn, Bool.and_eq_true, beq_iff_eq] at taken
        simp [Segment.isSynAck, taken.1, taken.2, synAck]
    | _ =>
      have same : ∀ e : Event, e.rx? = none → peerSyn (q ++ [e]) = peerSyn q := fun e other => by
        simp [peerSyn, rxs, List.filterMap_append, other]
      rw [same _ rfl] at first
      have earlier := ih first
      unfold TcpLayerOldSyn.firstSynAck at earlier ⊢
      rw [withPrefix_snoc, List.findSome?_append, earlier]; rfl

/-- The peer's SYN segments begin with the first SYN processed. -/
theorem peerSyns_head (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) {r : Rx}
    (first : peerSyn p = some r) : (peerSyns p).head? = some r.seg := by
  rw [TcpLayerOldSyn.peerSyns_eq]
  have taken := List.find?_some (p := fun r : Rx => r.seg.isSyn && r.d.action == .process) first
  simp only [Segment.isSyn, Bool.and_eq_true, beq_iff_eq] at taken
  cases ack : r.seg.header.flags.ack with
  | false =>
    have initial : peerInitialSyn p = some r.seg := by
      unfold peerInitialSyn
      obtain ⟨-, front, back, split_, none_⟩ := List.find?_eq_some_iff_append.mp first
      rw [Option.map_eq_some_iff]
      refine ⟨r, List.find?_eq_some_iff_append.mpr ⟨?_, front, back, split_, fun z member => ?_⟩, rfl⟩
      · simp [Segment.isInitialSyn, taken.1, taken.2, ack]
      · have := none_ z member
        cases h : z.seg.header.flags.syn <;> simp_all [Segment.isInitialSyn, Segment.isSyn]
    simp [initial]
  | true =>
    rw [no_initial_of_synAck valid first ack]
    simp [firstSynAck_of_synAck first ack]

end TcpLayerPeerFirstSyn
