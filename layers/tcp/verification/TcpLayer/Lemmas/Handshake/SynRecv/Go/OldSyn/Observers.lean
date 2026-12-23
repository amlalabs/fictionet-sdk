import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Log
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Sack.Newest

/-! # The handshake and the reports in the log after an old SYN

An old SYN,ACK leaves the peer's first processed SYN, our SYNs and the crossing of SYNs as they
were (`peerSyn_snoc`, `syns_snoc_ack`). It may become the peer's `<SYN,ACK>` in `peerSyns`; the
options stay those of the peer's initial SYN (`scaling_snoc_ack`). -/

open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopDataRfcRx (withPrefix_snoc rxs_snoc_received ourSyns_snoc_received)

set_option autoImplicit false

namespace TcpLayerOldSyn

variable {a : Agreed} {p : List Event} {x : Rx}

/-- A segment with an ACK opens no crossing and is no SYN of ours. -/
theorem syns_snoc_ack (hasAck : x.seg.header.flags.ack = true) :
    crossingSyns (p ++ [.received x]) = crossingSyns p ∧
      ourSyns (p ++ [.received x]) = ourSyns p ∧
      peerInitialSyn (p ++ [.received x]) = peerInitialSyn p := by
  have later : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hasAck]
  refine ⟨?_, ourSyns_snoc_received p x, ?_⟩
  · unfold crossingSyns
    rw [ourSyns_snoc_received, rxs_snoc_received, List.any_append]
    simp [later]
  · unfold peerInitialSyn
    rw [rxs_snoc_received, List.find?_append]
    simp [later]

/-- The SYN,ACK that `peerSyns` takes from the log: the first one processed or crossing ours. -/
def firstSynAck (p : List Event) : Option Segment :=
  (withPrefix p).findSome? fun pe =>
    match pe.2 with
    | .received r =>
      if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
      else none
    | _ => none

/-- `peerSyns` is the peer's initial SYN and its first SYN,ACK. -/
theorem peerSyns_eq (p : List Event) :
    peerSyns p = [peerInitialSyn p, firstSynAck p].filterMap id := rfl

/-- A received segment is the first SYN,ACK only when there was none. -/
theorem firstSynAck_snoc (p : List Event) (x : Rx) :
    firstSynAck (p ++ [.received x]) = (firstSynAck p).or
      (if x.seg.isSynAck && (x.d.action == .process || crossingSynAck p x) then some x.seg
        else none) := by
  unfold firstSynAck
  rw [withPrefix_snoc, List.findSome?_append]
  refine congrArg (Option.or _) ?_
  rw [List.findSome?_cons]
  dsimp only
  split <;> (rename_i read; exact read.symm)

/-- The peer's SYN segments stay in the list. -/
theorem peerSyns_snoc_mem {s : Segment} (hasAck : x.seg.header.flags.ack = true)
    (member : s ∈ peerSyns p) : s ∈ peerSyns (p ++ [.received x]) := by
  rw [peerSyns_eq] at member ⊢
  rw [(syns_snoc_ack hasAck).2.2, firstSynAck_snoc]
  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq] at member ⊢
  obtain ⟨which, rfl | rfl, found⟩ := member
  · exact ⟨_, Or.inl rfl, found⟩
  · exact ⟨_, Or.inr rfl, by rw [found]; rfl⟩

/-- Once a SYN of the peer is processed, a segment with an ACK leaves its SYN segments as they
are, or the peer's initial SYN is among them. -/
theorem peerSyns_snoc_ack (known : (peerSyn p).isSome = true)
    (hasAck : x.seg.header.flags.ack = true) :
    peerSyns (p ++ [.received x]) = peerSyns p ∨ (peerInitialSyn p).isSome = true := by
  cases first : peerInitialSyn p with
  | some _ => exact Or.inr rfl
  | none =>
    left
    have noInitial := Option.map_eq_none_iff.mp (show Option.map _ _ = none from first)
    have answered : (firstSynAck p).isSome = true := by
      obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp known
      unfold peerSyn at found
      have isSyn := List.find?_some found
      have member := List.mem_of_find?_eq_some found
      have notInitial := List.find?_eq_none.mp noInitial r member
      simp only [Segment.isSyn, Segment.isInitialSyn, Bool.and_eq_true] at isSyn notInitial
      have isSynAck : r.seg.isSynAck = true := by
        cases ack : r.seg.header.flags.ack
        · exact absurd ⟨⟨isSyn.1, by simp [ack]⟩, isSyn.2⟩ notInitial
        · simp [Segment.isSynAck, isSyn.1, ack]
      obtain ⟨e, inLog, read⟩ := List.mem_filterMap.mp member
      obtain ⟨before, listed⟩ := TcpLayerTopDataRfcRx.mem_withPrefix_of_mem inLog
      refine List.findSome?_isSome_iff.mpr ⟨_, listed, ?_⟩
      cases e with
      | received r' =>
        obtain rfl := Option.some.inj read
        simp [isSynAck, isSyn.2]
      | _ => cases read
    rw [peerSyns_eq, peerSyns_eq, (syns_snoc_ack hasAck).2.2, firstSynAck_snoc,
      Option.or_of_isSome answered]

/-- The options a row follows stay those of the peer's initial SYN (RFC 7323 section 2.2). -/
theorem scaling_snoc_ack {scaled stamped : Prop} {shift : Segment → Prop}
    (known : (peerSyn p).isSome = true) (hasAck : x.seg.header.flags.ack = true)
    (before : (scaled ↔ peerWsOffered (peerSyns p) = true) ∧
      (scaled → ∃ ps ∈ peerSyns p,
        (∀ s, (peerSyns p).find? (·.isInitialSyn) = some s → ps = s) ∧ shift ps) ∧
      (stamped → (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true)) :
    (scaled ↔ peerWsOffered (peerSyns (p ++ [.received x])) = true) ∧
      (scaled → ∃ ps ∈ peerSyns (p ++ [.received x]),
        (∀ s, (peerSyns (p ++ [.received x])).find? (·.isInitialSyn) = some s → ps = s) ∧
          shift ps) ∧
      (stamped → (peerSyns (p ++ [.received x])).any (fun s => !s.tsValues.isEmpty) = true) := by
  rcases peerSyns_snoc_ack known hasAck with same | first
  · rw [same]; exact before
  · obtain ⟨offer, taken, stamps⟩ := before
    have initial := (syns_snoc_ack (p := p) hasAck).2.2
    obtain ⟨ps, found⟩ := Option.isSome_iff_exists.mp first
    refine ⟨offer.trans ?_, fun on => ?_, fun on => ?_⟩
    · rw [TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn found,
        TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn (initial.trans found)]
    · obtain ⟨s, member, isFirst, read⟩ := taken on
      refine ⟨s, peerSyns_snoc_mem hasAck member, ?_, read⟩
      rw [← peerInitialSyn_eq_find, initial, peerInitialSyn_eq_find]
      exact isFirst
    · obtain ⟨s, member, read⟩ := List.any_eq_true.mp (stamps on)
      exact List.any_eq_true.mpr ⟨s, peerSyns_snoc_mem hasAck member, read⟩

/-- RCV.UP after an old SYN in SYN-RECEIVED, before any octet was taken. -/
theorem rcvUpOffset_text (o : OldRx a p x) (none : rcvdData a p = 0)
    (synced : phase a p ≠ .synSent)
    (after : phase a (p ++ [.received x]) = .synchronized)
    (afterText : phase a (p ++ [.received (textRx x)]) = .synchronized) :
    rcvUpOffset a (p ++ [.received (textRx x)]) = rcvUpOffset a (p ++ [.received x]) := by
  unfold rcvUpOffset
  rw [withPrefix_snoc, withPrefix_snoc, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, textRx_d, after, afterText,
    rxUrgentOffset_text o none synced]

open TcpLayerTopDataGeneralGoTextSpec (RxUrgentAt) in
/-- What a row says of urgent data after the segment past an old SYN holds after the old SYN. -/
theorem urgent_text {B E : Type} {row : fictionet_layer_tcp.conn.Conn B E} {delivered : Nat}
    (o : OldRx a p x)
    (waiting : phase a p = .synReceived) (opened : established a (p ++ [.received x]) = true)
    (read : RxUrgentAt row a (p ++ [.received (textRx x)]) delivered ∧
      row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
      (row.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset a (p ++ [.received (textRx x)]) = some v → v ≤ delivered)) :
    RxUrgentAt row a (p ++ [.received x]) delivered ∧
      row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
      (row.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset a (p ++ [.received x]) = some v → v ≤ delivered) := by
  unfold RxUrgentAt at read ⊢
  rw [rcvUpOffset_text o (TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_synReceived waiting)
    (by rw [waiting]; nofun) (phase_synchronized_of_established opened)
    (phase_synchronized_of_established ((established_text o.peerSyn).trans opened))] at read
  exact read

/-- The octets an ACK reports first are the same: they are positions of the text. -/
theorem newestOctet_text (o : OldRx a p x) (y : UInt32) :
    newestOctet a (p ++ [.received (textRx x)]) y = newestOctet a (p ++ [.received x]) y := by
  unfold newestOctet sackTrigger
  rw [withPrefix_snoc, withPrefix_snoc, List.filterMap_append, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, Event.rx?, Option.map_some,
    List.getLast?_append, List.getLast?_singleton, Option.some_or, textRx_taken, textRx_d,
    receivePositions_text o, textRx_seg, textSegment_data, textSegment_firstDataSeq]
  cases x.taken
  · -- A segment outside the window names no newest octet, with its SYN or without.
    have outside (b : Prop) [Decidable b] (t : AckTrigger) (advanced : t.advancedAck = true) :
        (match (if b then some t else none) with
          | some t => !t.advancedAck && inRange32 t.firstSeq t.len y
          | none => false) = false := by
      by_cases h : b <;> simp [h, advanced]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (outside _ _ rfl).trans (outside _ _ rfl).symm
  · simp only [↓reduceIte]

#print axioms scaling_snoc_ack
#print axioms rcvUpOffset_text
#print axioms newestOctet_text

end TcpLayerOldSyn
