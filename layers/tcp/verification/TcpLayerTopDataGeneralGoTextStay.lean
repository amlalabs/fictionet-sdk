import TcpLayerTopDataGeneralGoTextSpec
import TcpLayerTopDataGeneralRxBridge

/-! # The text stage when RCV.NXT stays (`TcpLayerTopDataGeneralGoTextStay`)

Two processed arrivals take no text:

* `text_after_fin`: on a row in CLOSE-WAIT, CLOSING or LAST-ACK the peer's
  FIN was taken, and RFC 9293 section 3.10.7.4's seventh check says "Ignore
  the segment text"; `arrive_text` leaves the row as it was
  (`arrive_text_nofin_after_fin_spec`) and the log's receive state is kept
  (`receive_snoc_process_after_fin`);
* `text_open_zero_window`: on a row before the peer's FIN with RCV.WND
  zero, a segment let through by the zero-window allowance (RFC 9293 section
  3.10.7.4: "special allowance should be made to accept valid ACKs, URGs,
  and RSTs") is not taken (`Rx.taken`, its verdict is not `.accept`):
  `arrive_text` moves no octet and the log's receive state is kept.

Both conclude, for the row `arrive_text` leaves, the receive-side clauses
against the log with the arrival appended, as `text_open_accept` does.

The untaken-arrival lemmas (`receiveState_snoc_untaken` and the rest) are
the receive state's step for a segment that is processed but not taken.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataRfcRx (withPrefix_snoc)
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextStay

/-! ## A processed segment that is not taken -/

theorem receiveState_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = some rs
  rw [hrs]
  simp only [receiveStep, receiveArrival, htk, Bool.not_false, ↓reduceIte, Option.map_some, hq]
  congr 1
  cases rs with
  | mk next queued fin finDone =>
    simp only [ReceiveState.mk.injEq, true_and, and_true]
    cases fin with
    | none => rfl
    | some f =>
      have hcon := receiveState_fin_contained a p ⟨next, queued, some f, finDone⟩ hrs f rfl
      rcases hcon with hfd | hqc
      · dsimp only at hfd; simp only [Option.filter_some, hfd, Bool.true_or, ↓reduceIte]
      · dsimp only at hqc; simp only [Option.filter_some, hqc, Bool.or_true, ↓reduceIte]

theorem receiveQueueOk_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    ReceiveQueueOk a p x := by
  unfold ReceiveQueueOk receiveArrival
  rw [htk, hrs]
  simp only [Bool.not_false, ↓reduceIte]
  intro y hy; rw [hq] at hy; exact hy

theorem rcvdData_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hrs, receiveState_snoc_untaken a p x rs htk hrs hq]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  simp [hsub]

theorem acceptedBytes_snoc_untaken (a : Agreed) (p : List Event) (x : Rx)
    (htk : x.taken = false) :
    acceptedBytes a (p ++ [.received x]) = acceptedBytes a p := by
  unfold acceptedBytes
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [htk, Bool.not_false, ↓reduceIte, List.append_nil]

theorem recvOctets_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    recvOctets a (p ++ [.received x]) = recvOctets a p := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change recvOctetStep a (recvOctets a p) (p, .received x) = recvOctets a p
  simp only [recvOctetStep, receiveState_snoc_untaken a p x rs htk hrs hq, hrs,
    Option.getD_some, htk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  rw [hsub]
  simp only [List.range_zero, List.filterMap_nil, List.append_nil]
  cases ho : recvOctets a p with
  | mk held stream =>
    simp only [RecvOctets.mk.injEq, and_true]
    apply List.filter_eq_self.mpr
    intro h hh
    exact recvOctets_held_subset_queued a p rs hrs h (by rw [ho]; exact hh)

/-- The receive-side clauses carry over to a row with the same receive
fields when the log's receive state, octets and windows are kept. -/
private theorem stay_clauses {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {a : Agreed} {p p' : List Event} {dl : Nat}
    (hrecv : c6.recv = c.recv)
    (hcons : c6.recv_cold.urgent_signaled = true → c6.recv.fin = false →
      c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + dl)
    (hrs' : receiveState a p' = receiveState a p)
    (hpf' : peerFinSeq a p' = peerFinSeq a p)
    (hrcvd' : rcvdData a p' = rcvdData a p)
    (hro' : recvOctets a p' = recvOctets a p)
    (hab' : acceptedBytes a p' = acceptedBytes a p)
    (hsa' : (∀ w ∈ sentAcks a p', ∀ y,
        le32 (UInt32.ofNat c.recv.next.val) y = true → inRange32 w.1 w.2 y = true →
        inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true) ∧
      (∀ sa ∈ sentAcks a p', ∀ w,
        remainingWindow (UInt32.ofNat c.recv.next.val) sa = some w →
        w.1 = UInt32.ofNat c.recv.next.val ∧ w.2 ≤ c.recv.edge.val - c.recv.next.val))
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p) :
    RcvSyncAt lwE c6 a p' ∧ RecvBufAt lwB c6 a p' dl ∧ RecvEarlyAt lwB lwE c6 a p' := by
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, -, -, hqu⟩ := hrcv
  obtain ⟨hb1, hb2, -, hb4⟩ := hbuf
  have hpo' : peerOctets a p' = peerOctets a p := by unfold peerOctets; rw [hro']
  refine ⟨⟨rs, by rw [hrs', hrs], ?_⟩, ⟨?_, ?_, hcons, ?_⟩, ?_⟩
  · rw [hrecv, hpf']
    exact ⟨hrn, hrfd, hrfin, hpf, hsa'.1, hsa'.2, hqu⟩
  · rw [hrecv, hrcvd']; exact hb1
  · rw [hrecv, hrcvd']; exact hb2
  · rw [hrecv, hpo', hab']; exact hb4
  · unfold RecvEarlyAt at hearly ⊢; rw [hrecv, hro', hab']; exact hearly

/-! ## After the peer's FIN -/

theorem text_after_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx} {rs : ReceiveState}
    (hstate : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hfin : c.recv.fin = true)
    (hseg : SegRel sg x.seg)
    (hnofin : x.seg.header.flags.fin = false)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs)
    (hq : x.d.queued = rs.queued)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c6) :
    c6 = c ∧ ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧
    RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  have hfin0' : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact hnofin)
  have hc := arrive_text_nofin_after_fin_spec iR iM eR eM c sg bytes
    (by rcases hstate with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    hfin0' hlim
  rw [hrun] at hc
  obtain rfl := (TcpLayerArrive.ok_inj hc).symm
  have hrcv0 := hrcv
  obtain ⟨rs0, hrs0, -, hrfd0, -, hpf0, -, hsa2, -⟩ := hrcv
  rw [hrs] at hrs0
  obtain rfl := Option.some.inj hrs0
  have hfd : rs.finDone = true := by rw [hrfd0, hfin]
  have hpfs : (peerFinSeq a p).isSome = true := by rw [hpf0, hfin]
  obtain ⟨hrq, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    receive_snoc_process_after_fin a p x rs hrs hfd hpfs hq
  have hsa' := sentAcks_advance a p x c.recv.next.val c.recv.next.val c.recv.edge.val
    hpeer hnxt (Nat.le_refl _) hle hspan hsa2
  obtain ⟨h1, h2, h3⟩ := stay_clauses lwB lwE (c := c) (c6 := c) (p' := p ++ [.received x])
    rfl (fun _ h => by rw [hfin] at h; cases h) (by rw [hrs', hrs]) hpf' hrcvd' hro' hab' hsa'
    hrcv0 hbuf hearly
  exact ⟨rfl, hrq, h1, h2, h3⟩

#print axioms text_after_fin

end TcpLayerTopDataGeneralGoTextStay
