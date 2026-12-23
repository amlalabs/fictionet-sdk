import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Defs

/-! # The log after an old SYN

`textRx x` is the arrival `x` with its segment past the SYN: SEG.SEQ one later, no SYN, the same
text and FIN. When the peer's SYN is processed already and SEG.SEQ is below RCV.NXT, what the
receiver took of `x` and of `textRx x` is the same: the position of the SYN is trimmed (RFC 9293
section 3.10.7.4, "including SYN and FIN"). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataRfcRx (withPrefix_snoc)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerOldSyn

/-- The segment past its SYN. A segment without SYN is unchanged. -/
def textSegment (s : Segment) : Segment :=
  if s.header.flags.syn then
    { s with header := { s.header with
        seq := s.header.seq + 1
        flags := { s.header.flags with syn := false }
        urgent := UInt16.ofNat (s.header.urgent.toNat - 1) } }
  else s

/-- The arrival with its segment past the SYN. -/
def textRx (x : Rx) : Rx := { x with arrival := { x.arrival with segment := textSegment x.seg } }

theorem textSegment_of_no_syn {s : Segment} (noSyn : s.header.flags.syn = false) :
    textSegment s = s := by
  simp only [textSegment, noSyn, Bool.false_eq_true, ↓reduceIte]

theorem textRx_of_no_syn {x : Rx} (noSyn : x.seg.header.flags.syn = false) : textRx x = x := by
  unfold textRx
  rw [textSegment_of_no_syn noSyn]

@[simp] theorem textRx_d (x : Rx) : (textRx x).d = x.d := rfl

@[simp] theorem textRx_taken (x : Rx) : (textRx x).taken = x.taken := rfl

@[simp] theorem textRx_seg (x : Rx) : (textRx x).seg = textSegment x.seg := rfl

theorem textSegment_syn (s : Segment) : (textSegment s).header.flags.syn = false := by
  unfold textSegment; split
  · rfl
  · rename_i h; simpa using h

theorem textSegment_fin (s : Segment) : (textSegment s).header.flags.fin = s.header.flags.fin := by
  unfold textSegment; split <;> rfl

theorem textSegment_ack_flag (s : Segment) :
    (textSegment s).header.flags.ack = s.header.flags.ack := by
  unfold textSegment; split <;> rfl

theorem textSegment_urg (s : Segment) : (textSegment s).header.flags.urg = s.header.flags.urg := by
  unfold textSegment; split <;> rfl

theorem textSegment_ack (s : Segment) : (textSegment s).header.ack = s.header.ack := by
  unfold textSegment; split <;> rfl

theorem textSegment_data (s : Segment) : (textSegment s).data = s.data := by
  unfold textSegment; split <;> rfl

theorem textSegment_firstDataSeq (s : Segment) : (textSegment s).firstDataSeq = s.firstDataSeq := by
  cases syn : s.header.flags.syn
  · rw [textSegment_of_no_syn syn]
  · simp [textSegment, Segment.firstDataSeq, syn]

/-- The native segment past its SYN reads the wire segment past its SYN. -/
theorem textSeg_rel {sg : arrive.Seg} {s : Segment} (rel : SegRel sg s) :
    SegRel (textSeg sg) (textSegment s) := by
  cases syn : s.header.flags.syn
  · rw [textSegment_of_no_syn syn, textSeg_of_no_syn (by rw [← rel.flags]; exact syn)]
    exact rel
  · have wire : (Flags.ofNat sg.flags.val).syn = true := by rw [← rel.flags]; exact syn
    have field : (textSeg sg).ack = sg.ack ∧ (textSeg sg).window = sg.window ∧
        (textSeg sg).stamps = sg.stamps := by
      unfold textSeg; split <;> exact ⟨rfl, rfl, rfl⟩
    have shape : textSegment s = { s with header := { s.header with
        seq := s.header.seq + 1
        flags := { s.header.flags with syn := false }
        urgent := UInt16.ofNat (s.header.urgent.toNat - 1) } } := by
      simp only [textSegment, syn, ↓reduceIte]
    rw [shape]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [textSeg_flags, ← rel.flags]
    · rw [textSeg_seq wire]
      apply UInt32.toNat.inj
      show (s.header.seq + 1).toNat = _
      rw [rel.seq, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      show (sg.seq.val % 4294967296 + 1) % 4294967296 = (sg.seq.val + 1) % 4294967296 % 4294967296
      omega
    · rw [field.1]; exact rel.ack
    · rw [field.2.1]; exact rel.window
    · rw [textSeg_text]; exact rel.text
    · rw [field.2.2]; exact rel.stamps
    · rw [textSeg_text]; exact rel.text_le
    · rw [textSeg_urgent wire, ← rel.urgent]
      show (UInt16.ofNat (s.header.urgent.toNat - 1)).toNat = _
      rw [UInt16.toNat_ofNat']
      have := s.header.urgent.toNat_lt
      exact Nat.mod_eq_of_lt (by omega)

/-- What the log says before an old SYN: the peer's SYN processed, a receive state, and SEG.SEQ
below RCV.NXT. -/
structure OldRx (a : Agreed) (p : List Event) (x : Rx) : Prop where
  peerSyn : (peerSyn p).isSome = true
  received : (receiveState a p).isSome = true
  old : x.seg.header.flags.syn = true → le32 x.d.rcvNxt x.seg.header.seq = false

variable {a : Agreed} {p : List Event} {x : Rx}

/-- The row's reading of an old SYN, in the log's numbers. -/
theorem OldRx.of_past {B E : Type} {c : conn.Conn B E} {sg : arrive.Seg}
    (past : PastSyn c sg x.seg) (rel : SegRel sg x.seg)
    (next : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (peerSyn : (TcpProtoSpec.peerSyn p).isSome = true)
    (received : (receiveState a p).isSome = true) : OldRx a p x where
  peerSyn := peerSyn
  received := received
  old := fun syn => by
    have below := (past syn).old
    have small : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    rw [TcpLayerArrive.le32_nat, next, UInt32.toNat_ofNat', rel.seq_toNat]
    simp only [decide_eq_false_iff_not]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at below
    split at below <;> omega

/-- The SYN's own position is trimmed; every other position stays. -/
theorem receivePositions_text (o : OldRx a p x) :
    receivePositions a p (textRx x) = receivePositions a p x := by
  cases syn : x.seg.header.flags.syn
  · rw [textRx_of_no_syn syn]
  · have known : (TcpProtoSpec.peerSyn p).isNone = false := by
      rw [← Option.not_isSome, o.peerSyn]; rfl
    have more : x.seg.segLen = (textSegment x.seg).segLen + 1 := by
      simp only [textSegment, Segment.segLen, syn, ↓reduceIte, Bool.false_eq_true]
      omega
    unfold receivePositions
    simp only [known, Bool.false_eq_true, ↓reduceIte, textRx_d, textRx_seg]
    rw [more, List.range_succ_eq_map, List.map_cons, List.filter_cons]
    have trimmed : le32 x.d.rcvNxt (x.seg.header.seq + UInt32.ofNat 0) = false := by
      rw [show x.seg.header.seq + UInt32.ofNat 0 = x.seg.header.seq by simp]
      exact o.old syn
    simp only [trimmed, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    show (textSegment x.seg).header.seq + UInt32.ofNat i =
      x.seg.header.seq + UInt32.ofNat (i + 1)
    simp only [textSegment, syn, ↓reduceIte, UInt32.ofNat_add, UInt32.ofNat_one]
    rw [UInt32.add_assoc, UInt32.add_comm 1]

/-- The FIN keeps its number. -/
theorem finPosition_text (s : Segment) (fin : s.header.flags.fin = true) :
    (textSegment s).header.seq + UInt32.ofNat ((textSegment s).segLen - 1) =
      s.header.seq + UInt32.ofNat (s.segLen - 1) := by
  cases syn : s.header.flags.syn
  · rw [textSegment_of_no_syn syn]
  · simp only [textSegment, Segment.segLen, syn, fin, ↓reduceIte, Bool.false_eq_true,
      Nat.add_zero, Nat.add_sub_cancel, UInt32.ofNat_add, UInt32.ofNat_one]
    rw [UInt32.add_assoc, UInt32.add_comm 1]

/-- The peer's first processed SYN stays the first. -/
theorem peerSyn_snoc (known : (peerSyn p).isSome = true) (y : Rx) :
    peerSyn (p ++ [.received y]) = peerSyn p := by
  unfold peerSyn rxs at known ⊢
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp known
  rw [List.filterMap_append, List.find?_append, found, Option.some_or]

/-- The ACK acknowledges our SYN the same way. -/
theorem established_text (known : (peerSyn p).isSome = true) :
    established a (p ++ [.received (textRx x)]) = established a (p ++ [.received x]) := by
  unfold established
  rw [peerSyn_snoc known, peerSyn_snoc known, ← ourSynAcked_eq, ← ourSynAcked_eq]
  unfold ourSynAcked
  rw [withPrefix_snoc, withPrefix_snoc, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, synAckStep, textRx_d, textRx_seg,
    textSegment_ack_flag, textSegment_ack]

theorem receiveArrival_text (o : OldRx a p x) (before : ReceiveState) :
    receiveArrival a p (some before) (textRx x) = receiveArrival a p (some before) x := by
  unfold receiveArrival
  simp only [textRx_taken, Option.getD_some, receivePositions_text o, established_text o.peerSyn,
    textRx_d, textRx_seg, textSegment_fin]
  cases fin : x.seg.header.flags.fin
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [finPosition_text _ fin]

/-- The queue the decision keeps is judged the same. -/
theorem receiveQueueOk_text (o : OldRx a p x) (ok : ReceiveQueueOk a p (textRx x)) :
    ReceiveQueueOk a p x := by
  obtain ⟨before, state⟩ := Option.isSome_iff_exists.mp o.received
  unfold ReceiveQueueOk at ok ⊢
  rw [state, receiveArrival_text o] at ok
  rw [state]
  exact ok

theorem receiveState_text (o : OldRx a p x) :
    receiveState a (p ++ [.received (textRx x)]) = receiveState a (p ++ [.received x]) := by
  obtain ⟨before, state⟩ := Option.isSome_iff_exists.mp o.received
  have step : ∀ y : Rx, receiveState a (p ++ [.received y]) =
      receiveStep a (receiveState a p) (p, .received y) := by
    intro y
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [step, step, state]
  simp only [receiveStep, receiveArrival_text o, textRx_d]

theorem peerFinSeq_text (o : OldRx a p x) :
    peerFinSeq a (p ++ [.received (textRx x)]) = peerFinSeq a (p ++ [.received x]) := by
  unfold peerFinSeq
  rw [receiveState_text o]

theorem sentAcks_text :
    sentAcks a (p ++ [.received (textRx x)]) = sentAcks a (p ++ [.received x]) := by
  unfold sentAcks
  rw [withPrefix_snoc, withPrefix_snoc, List.foldl_append, List.foldl_append]
  rfl

theorem rcvdData_text (o : OldRx a p x) :
    rcvdData a (p ++ [.received (textRx x)]) = rcvdData a (p ++ [.received x]) := by
  obtain ⟨before, state⟩ := Option.isSome_iff_exists.mp o.received
  unfold rcvdData
  rw [withPrefix_snoc, withPrefix_snoc, List.map_append, List.map_append]
  simp only [List.map_cons, List.map_nil, state, receiveState_text o]
  cases receiveState a (p ++ [.received x]) <;> rfl

theorem acceptedBytes_text (o : OldRx a p x) :
    acceptedBytes a (p ++ [.received (textRx x)]) = acceptedBytes a (p ++ [.received x]) := by
  obtain ⟨before, state⟩ := Option.isSome_iff_exists.mp o.received
  unfold acceptedBytes
  rw [withPrefix_snoc, withPrefix_snoc, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, state, receiveState_text o, textRx_taken,
    receivePositions_text o, textRx_seg, textSegment_data, textSegment_firstDataSeq]

theorem recvOctets_text (o : OldRx a p x) :
    recvOctets a (p ++ [.received (textRx x)]) = recvOctets a (p ++ [.received x]) := by
  obtain ⟨before, state⟩ := Option.isSome_iff_exists.mp o.received
  unfold recvOctets
  rw [withPrefix_snoc, withPrefix_snoc, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, recvOctetStep, state, receiveState_text o,
    Option.getD_some, textRx_taken, receivePositions_text o, octetAt, textRx_seg,
    textSegment_data, textSegment_firstDataSeq]

theorem peerOctets_text (o : OldRx a p x) :
    peerOctets a (p ++ [.received (textRx x)]) = peerOctets a (p ++ [.received x]) := by
  unfold peerOctets
  rw [recvOctets_text o]

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt and_zero_of_flag) in
/-- What the row shows of the receive side after `textRx x` it shows after `x`. -/
theorem receive_after_text {M B E Rw Ow : Type} {mem : memory.Memory M B E Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn B E} {delivered : Nat} (o : OldRx a p x)
    (after : ReceiveQueueOk a p (textRx x) ∧
      RcvSyncAt (runsLaw laws) row a (p ++ [.received (textRx x)]) ∧
      RecvBufAt (bufLaw laws) row a (p ++ [.received (textRx x)]) delivered ∧
      RecvEarlyAt (bufLaw laws) (runsLaw laws) row a (p ++ [.received (textRx x)])) :
    ReceiveQueueOk a p x ∧ RcvSyncAt (runsLaw laws) row a (p ++ [.received x]) ∧
      RecvBufAt (bufLaw laws) row a (p ++ [.received x]) delivered ∧
      RecvEarlyAt (bufLaw laws) (runsLaw laws) row a (p ++ [.received x]) := by
  obtain ⟨queue, sync, buffer, early⟩ := after
  refine ⟨receiveQueueOk_text o queue, ?_, ?_, ?_⟩
  · unfold RcvSyncAt at sync ⊢
    rw [receiveState_text o, peerFinSeq_text o, sentAcks_text] at sync
    exact sync
  · unfold RecvBufAt at buffer ⊢
    rw [rcvdData_text o, peerOctets_text o, acceptedBytes_text o] at buffer
    exact buffer
  · unfold RecvEarlyAt at early ⊢
    rw [recvOctets_text o, acceptedBytes_text o] at early
    exact early

open TcpLayerTopDataGeneralGoTextSpec (and_zero_of_flag) in
/-- The segment past its SYN has no SYN bit, and no FIN bit when the segment has none. -/
theorem textSeg_no_syn_bit (sg : arrive.Seg) : ((textSeg sg).flags &&& arrive.SYN) = 0#u8 :=
  and_zero_of_flag (TcpLayerArrive.has_syn _) (by rw [textSeg_flags])

open TcpLayerTopDataGeneralGoTextSpec (and_zero_of_flag) in
theorem textSeg_no_fin_bit {sg : arrive.Seg} {s : Segment} (rel : SegRel sg s)
    (noFin : s.header.flags.fin = false) : ((textSeg sg).flags &&& arrive.FIN) = 0#u8 :=
  and_zero_of_flag (TcpLayerArrive.has_fin _) (by rw [textSeg_flags, ← rel.flags]; exact noFin)

theorem textSeg_bytes {sg : arrive.Seg} {bytes : Slice U8}
    (inside : sg.at.val + sg.text.val ≤ bytes.length) :
    (textSeg sg).at.val + (textSeg sg).text.val ≤ bytes.length := by
  rw [textSeg_at, textSeg_text]; exact inside

/-- Before any octet of the stream was taken the urgent offset is the same: an urgent pointer at
the SYN itself is at or before RCV.NXT, as is the one past it. -/
theorem rxUrgentOffset_text (o : OldRx a p x) (none : rcvdData a p = 0)
    (synced : phase a p ≠ .synSent) :
    rxUrgentOffset a p (textRx x) = rxUrgentOffset a p x := by
  cases syn : x.seg.header.flags.syn
  · rw [textRx_of_no_syn syn]
  · have base : (phase a p == .synSent) = false := by simpa using synced
    have old := o.old syn
    unfold rxUrgentOffset rxUrgent
    simp only [textRx_seg, textRx_d, textSegment_urg, base, Bool.false_eq_true, ↓reduceIte, none,
      Nat.zero_add, Nat.zero_sub]
    cases x.seg.header.flags.urg
    · rfl
    · simp only [↓reduceIte]
      have shape : (textSegment x.seg).header.seq = x.seg.header.seq + 1 ∧
          (textSegment x.seg).header.urgent = UInt16.ofNat (x.seg.header.urgent.toNat - 1) := by
        simp only [textSegment, syn, ↓reduceIte, and_self]
      rw [shape.1, shape.2]
      by_cases zero : x.seg.header.urgent.toNat = 0
      · rw [zero]
        simp only [Nat.zero_sub]
        rw [show x.seg.header.seq + 1 + UInt32.ofNat (UInt16.ofNat 0).toNat = x.seg.header.seq + 1 by
            simp,
          show x.seg.header.seq + UInt32.ofNat 0 = x.seg.header.seq by simp, old]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i reached
          have same : x.seg.header.seq + 1 = x.d.rcvNxt := by
            rw [TcpLayerArrive.le32_nat] at reached old
            have b1 := x.d.rcvNxt.toNat_lt
            have b2 := x.seg.header.seq.toNat_lt
            apply UInt32.toNat.inj
            simp only [decide_eq_true_eq, decide_eq_false_iff_not, UInt32.toNat_add,
              show (1 : UInt32).toNat = 1 from rfl] at reached old ⊢
            omega
          rw [same]
          simp
        · rfl
      · have whole : x.seg.header.seq + 1 +
            UInt32.ofNat (UInt16.ofNat (x.seg.header.urgent.toNat - 1)).toNat =
              x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat := by
          have small := x.seg.header.urgent.toNat_lt
          rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          apply UInt32.toNat.inj
          simp only [UInt32.toNat_add, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl]
          omega
        rw [whole]

#print axioms rxUrgentOffset_text
#print axioms recvOctets_text

end TcpLayerOldSyn
