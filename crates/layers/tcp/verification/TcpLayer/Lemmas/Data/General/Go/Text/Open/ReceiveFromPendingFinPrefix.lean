import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveStateQueuedInOrder
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpProtoSpec.HostCalls (tcpLocalConfigOf)
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerTopDataGeneralOpenBranch (recvColdText recvTextFields)
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOpen

/-! # The text stage of an accepted segment on a row before the peer's FIN (`TcpLayerTopDataGeneralGoTextOpen`)

`text_open_accept`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that
has not taken the peer's FIN, an acceptable segment without SYN or FIN,
processed (`x.d.action = .process`), runs `arrive_text` from row `c` to row
`c6`. Given the receive-side clauses of `c` against the log `p`, the
decision `x` with the out-of-order positions `c6` holds (`x.d.queued`):

* meets `ReceiveQueueOk` (RFC 9293 section 3.10.7.4: the text from RCV.NXT
  is taken in order, the rest held; RFC 2018 section 8);
* `c6` meets the receive-side clauses against `p ++ [.received x]`:
  `RcvSyncAt`, `RecvBufAt` (the octets RCV.NXT passed are the peer's, in
  order) and `RecvEarlyAt` (the octets held above RCV.NXT are the peer's).

The Rust facts are P2's `arrive_text_nofin_open_bytes_spec`
(`ArriveTextOpenPost`, also returned for the other fields of `c6`); the
log facts are P2's `receiveArrival_open_nofin` and
`recvOctets_and_acceptedBytes_snoc_process_nofin`.

The run's segment octets are the decoded segment's (`hdata`), and the
out-of-order runs of `c` do not cover RCV.NXT (`hnot_at_next`); both are
hypotheses of P2's text spec as well.
-/

/-- **The log is synchronized after a received segment** when it was before: established before
(the peer's SYN taken and ours acknowledged stay so), or the peer's SYN taken and our FIN sent
(`phase`'s other synchronized case, RFC 9293 section 3.10.4: a CLOSE in SYN-RECEIVED). The receive
of text reads only this (`receiveArrival_open_nofin`), not that our SYN is acknowledged. -/
theorem synchronized_after (a : Agreed) (p : List Event) (x : Rx)
    (peer : (peerSyn p).isSome = true)
    (h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true) :
    (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true := by
  rcases Bool.or_eq_true_iff.mp h with hE | hF
  · apply Bool.or_eq_true_iff.mpr; left
    have acked := ((Bool.and_eq_true _ _).mp hE).2
    obtain ⟨_, peerBefore⟩ := Option.isSome_iff_exists.mp peer
    unfold established
    rw [TcpProtoSpec.Handshake.peerSyn_append peerBefore,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ acked]
    rfl
  · exact Bool.or_eq_true_iff.mpr (Or.inr hF)

#print axioms synchronized_after

/-- **The log of a row that takes text is synchronized** (`RowMatchesInc.phase_eq`, `rowPhase`):
established, or the peer's SYN taken and our FIN sent (FIN-WAIT-1 at SND.UNA = ISS, RFC 9293
section 3.10.4). -/
theorem sync_of_takesText {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM} {l} {nm : Nat}
    {c : conn.Conn B E} {inc} (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) :
    (established inc.agreed inc.proto ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true := by
  have h := hm.phase_eq
  have hr : rowPhase c = .synchronized := by
    unfold rowPhase; rcases ht with e | e | e <;> rw [e]
  rw [hr] at h
  cases hc : (established inc.agreed inc.proto ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome))
  · unfold phase at h
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> cases h
  · rfl

#print axioms sync_of_takesText

/-- **The log after a received segment is synchronized** when it was synchronized before
(`synchronized_after`): `phase` reads our FIN on the log before the segment, which a received
segment keeps. -/
theorem phase_after_sync (a : Agreed) (p : List Event) (x : Rx)
    (peer : (peerSyn p).isSome = true)
    (h : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true) :
    phase a (p ++ [.received x]) = .synchronized := by
  have hof : ourFinSeq (p ++ [.received x]) = ourFinSeq p := by
    unfold ourFinSeq txs
    rw [List.filterMap_append]
    simp [Event.tx?]
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp peer
  have hpe : peerSyn (p ++ [.received x]) = peerSyn p := by
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, hps]
  unfold phase
  rw [hof, hpe, h]
  rfl

#print axioms phase_after_sync

/-- `phase_after_sync` on the log of a row that takes text (`sync_of_takesText`). -/
theorem phase_after_of_takesText {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM} {l} {nm : Nat}
    {c : conn.Conn B E} {inc} (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (peer : (peerSyn inc.proto).isSome = true) (x : Rx) :
    phase inc.agreed (inc.proto ++ [.received x]) = .synchronized :=
  phase_after_sync _ _ x peer (synchronized_after _ _ x peer (sync_of_takesText hm ht))

#print axioms phase_after_of_takesText

/-- Receive-side refinement when the native row completes a retained FIN.
The prior marker and queued positions are read from the connection log.
The native witnesses describe the bytes on the completed row. -/
theorem receive_from_completed_retained_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx} {rs : ReceiveState}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false)
    (finPast : x.seg.header.flags.fin = false ∨
      (lifted c.recv.next.val x.seg.header.seq.toNat ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length))
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (oldNext : rs.next = UInt32.ofNat c.recv.next.val)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val))
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (pos : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (queued : ∀ y, y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val)
    (acks : ∀ w ∈ sentAcks a p, ∀ y, le32 (UInt32.ofNat c.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true)
    (remainder : ∀ sa ∈ sentAcks a p, ∀ w,
      remainingWindow (UInt32.ofNat c.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat c.recv.next.val ∧ w.2 ≤ c.recv.edge.val - c.recv.next.val)
    (hbuf : RecvBufAt lwB c a p dl) (hearly : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (finished : c6.recv.fin = true) (finalNext : c6.recv.next.val = c.recv_cold.early_fin.val + 1)
    (take : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (sameRing : c6.recv_buffer = beforeFin.recv_buffer) (emptyRuns : c6.early.len = 0#usize)
    (sameEdge : c6.recv.edge = c.recv.edge) (sameIrs : c6.recv.irs = c.recv.irs) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧ RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  have emptyLength : c6.early.len.val = 0 := by rw [emptyRuns]; rfl
  have emptyQueue : x.d.queued = [] := by
    rw [outputQueue]
    simp [boardOf, boardSeqs, emptyLength]
  set board := boardOf (lwE.view c.early.rows) c.early.len
  have boardBounds : ∀ held ∈ board, c.recv.next.val ≤ held.1 ∧ held.2 ≤ c.recv.edge.val := by
    intro held member
    have h := runs.within held member
    exact ⟨h.1, h.2.trans (Nat.min_le_left _ _)⟩
  have ahead : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have inside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have bound : c.recv.next.val ≤ c.recv.edge.val := ahead.trans inside.le
  have taken : x.taken = true := by simp [Rx.taken, verdict, action]
  have pos' : textPosition.val = lifted c.recv.next.val x.seg.header.seq.toNat := by
    rw [hseg.seq_toNat]
    exact pos
  have textLen : x.seg.data.length = sg.text.val := hseg.text.symm
  have lengthBound : x.seg.data.length ≤ 1073741824 := by rw [textLen]; have := hseg.text_le; omega
  obtain ⟨_, _, _, ringLen, covers, oldBytes, newBytes⟩ := take
  have covers' : ∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
      inBoard board q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) c.recv.edge.val) := by
    rw [← pos', textLen]
    exact covers
  have positions := (receivePositions_open a p x c.recv.next.val c.recv.edge.val peer noSyn
    rxNext receiveWindow liftable bound span lengthBound acks).2
  have segLenGe : x.seg.data.length ≤ x.seg.segLen := by
    cases hfn : x.seg.header.flags.fin <;> simp [Segment.segLen, noSyn, hfn]
  have modelCovers : ∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p x := by
    intro q lo hi
    rcases covers' q lo hi with held | incoming
    · left
      exact (queued _).mpr (Or.inl ((mem_boardSeqs_iff boardBounds (by omega) lo (hi.trans inside)).mpr held))
    · refine Or.inr ((positions _).mpr ⟨q, incoming.1, ?_, rfl⟩)
      have := Nat.lt_min.mp incoming.2
      exact Nat.lt_min.mpr ⟨by omega, this.2⟩
  -- A FIN on the segment lies past the kept one, so the kept FIN stays the candidate.
  have finPastSerial : x.seg.header.flags.fin = true →
      lt32 (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))
        (UInt32.ofNat c.recv_cold.early_fin.val) = false := by
    intro hf
    obtain ⟨inOrder, past⟩ : lifted c.recv.next.val x.seg.header.seq.toNat ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val <
          lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
      rcases finPast with h0 | h0
      · rw [h0] at hf; cases hf
      · exact h0
    have hlen : x.seg.segLen - 1 = x.seg.data.length := by
      simp [Segment.segLen, noSyn, hf]
    have hpos := ofNat32_lifted_eq c.recv.next.val x.seg.header.seq liftable
    rw [hlen, ← hpos, ofNat32_add_eq]
    have hle := le32_ofNat_false (a := lifted c.recv.next.val x.seg.header.seq.toNat +
      x.seg.data.length) (b := c.recv_cold.early_fin.val) past (by omega)
    unfold le32 at hle
    exact (Bool.or_eq_false_iff.mp hle).2
  obtain ⟨queueOK, modelNext, peerFin, byteCount⟩ :=
    receiveState_open_joins_kept_fin a p x rs c.recv.next.val c.recv_cold.early_fin.val taken
      finPastSerial establishedAfter before oldNext pending marker ahead (by omega) modelCovers
      emptyQueue
  obtain ⟨oldCount, oldCursor, _, oldBuffer⟩ := hbuf
  have oldCursor' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    simpa [oldFin] using oldCursor
  obtain ⟨accepted, peerBefore, peerNew⟩ := recvOctets_and_acceptedBytes_snoc_process_backed_fin a p x rs
    board c.recv.irs.val c.recv.next.val c.recv_cold.early_fin.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    verdict action noSyn peer before oldNext pending marker modelNext boardBounds queued
    rxNext receiveWindow liftable ahead inside.le span lengthBound acks covers' oldCursor'
    (fun q ⟨run, member, lo, hi⟩ => hearly run member q lo hi)
  have finalLen : c6.recv_buffer.len.val =
      c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) := by rw [sameRing]; exact ringLen
  have finalBound : c.recv.next.val ≤ c6.recv.next.val := by
    rw [finalNext]
    exact ahead.trans (Nat.le_add_right _ _)
  have finalInside : c6.recv.next.val ≤ c.recv.edge.val := by
    rw [finalNext]
    exact Nat.succ_le_of_lt inside
  refine ⟨queueOK, ?_, ?_, ?_⟩
  · obtain ⟨left, right⟩ := sentAcks_advance a p x c.recv.next.val c6.recv.next.val c.recv.edge.val
      peer rxNext finalBound finalInside span remainder
    refine ⟨_, modelNext, by rw [finalNext], by simp [finished], by simp [finished],
      by simp [peerFin, finished], ?_, ?_, ?_⟩
    · rw [sameEdge]; exact left
    · rw [sameEdge]; exact right
    · intro y member
      cases member
  · refine ⟨by rw [byteCount, oldCount, finalLen]; omega, ?_, by simp [finished], ?_⟩
    · rw [finished]
      change c6.recv.next.val - 1 = _
      rw [finalNext, Nat.add_sub_cancel, sameIrs, byteCount, ← Nat.add_assoc, ← oldCursor']
      exact (Nat.add_sub_of_le ahead).symm
    · intro k hk
      dsimp only
      rw [sameRing]
      by_cases old : k < c.recv_buffer.len.val
      · rw [oldBytes k old, peerBefore (dl + k) (by omega)]
        exact ⟨(oldBuffer k old).1, accepted _ (oldBuffer k old).2⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j :=
          ⟨k - c.recv_buffer.len.val, by omega⟩
        have sub : j < c.recv_cold.early_fin.val - c.recv.next.val := by rw [finalLen] at hk; omega
        have index : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        obtain ⟨peerByte, received⟩ := peerNew j sub
        rw [index] at peerByte received
        rw [newBytes j sub]
        dsimp only at peerByte received ⊢
        by_cases held : inBoard board (c.recv.next.val + j)
        · have observed : inBoard (boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + j) := held
          simp only [held, observed, ↓reduceIte, Nat.add_sub_cancel_left] at peerByte received ⊢
          exact ⟨peerByte, received⟩
        · have absent : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + j) := held
          simp only [held, absent, ↓reduceIte] at peerByte received ⊢
          have under : c.recv.next.val + j < c.recv_cold.early_fin.val := by omega
          have incoming := (covers' _ (Nat.le_add_right _ _) under).resolve_left held
          have inText : c.recv.next.val + j - textPosition.val < sg.text.val := by
            rw [← pos', textLen] at incoming
            have := (Nat.max_le.mp incoming.1).1
            have := (Nat.lt_min.mp incoming.2).1
            omega
          rw [← hdata _ inText]
          rw [pos']
          exact ⟨peerByte, received⟩
  · intro run member
    simp [boardOf, emptyLength] at member

private theorem eq_of_wrapped_eq_in_window {start edge first second : Nat}
    (span : edge - start ≤ 1073741824) (firstLo : start ≤ first) (firstHi : first < edge)
    (secondLo : start ≤ second) (secondHi : second < edge)
    (same : UInt32.ofNat first = UInt32.ofNat second) : first = second := by
  rcases Nat.le_total first second with order | order
  · have step := ofNat32_sub_toNat order (show second - first < 4294967296 by omega)
    rw [same] at step
    have zero : (UInt32.ofNat second - UInt32.ofNat second).toNat = 0 := by simp
    rw [zero] at step
    omega
  · have step := ofNat32_sub_toNat order (show first - second < 4294967296 by omega)
    rw [same] at step
    have zero : (UInt32.ofNat second - UInt32.ofNat second).toNat = 0 := by simp
    rw [zero] at step
    omega

/-- Read the RFC receive decision and byte history from a native in-order
receive that stops at a gap before the backed peer FIN. -/
theorem receive_from_pending_fin_prefix {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (noFin : x.seg.header.flags.fin = false)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (queueHistory : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (pos : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (sync : RcvSyncAt lwE c a p) (buffer : RecvBufAt lwB c a p dl) (early : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (backing : ∃ run ∈ boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val)
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val])
    (pending : final.recv.fin = false) (marker : final.recv_cold.early_fin = c.recv_cold.early_fin)
    (short : final.recv.next.val < c.recv_cold.early_fin.val)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + dl)
    (native : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes bR bM eR eM
      lwB lwE c final sg bytes textPosition) :
    ReceiveQueueOk a p x ∧ RcvSyncAt lwE final a (p ++ [.received x]) ∧
    RecvBufAt lwB final a (p ++ [.received x]) dl ∧ RecvEarlyAt lwB lwE final a (p ++ [.received x]) := by
  obtain ⟨rs, prior, priorNext, priorDone, priorFin, _, acks, remainder, priorQueue⟩ := sync
  have priorPending : rs.finDone = false := priorDone.trans oldFin
  have priorMarker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [priorFin oldFin, keptPeerFin, ite_eq_left ⟨oldFin, kept.1, kept.2⟩]
  have queued := queued_iff_board_or_fin lwB lwE c a p rs prior priorPending priorQueue early
  let board := boardOf (lwE.view c.early.rows) c.early.len
  let remaining := boardOf (lwE.view final.early.rows) final.early.len
  have oldBounds : ∀ held ∈ board, c.recv.next.val ≤ held.1 ∧ held.2 ≤ c.recv.edge.val :=
    fun held member => ⟨(runs.within held member).1, (runs.within held member).2.trans (Nat.min_le_left _ _)⟩
  have finishInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have finishAfter : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have receiveBounds : c.recv.next.val ≤ c.recv.edge.val := finishAfter.trans finishInside.le
  obtain ⟨progress, edgeFrame, irsFrame, ringLen, _, remainingRuns, covers, gap, textGap, retained,
    oldBytes, newBytes, heldBytes, _, _⟩ :=
    native
  have markerUncovered : ¬ inBoard board c.recv_cold.early_fin.val := by
    obtain ⟨run, member, endAt⟩ := backing
    rw [← endAt]
    exact run_end_not_inBoard runs.apart member
  have oldCap : ∀ q, inBoard board q → q < c.recv_cold.early_fin.val := by
    intro q covered
    obtain ⟨run, member, lo, hi⟩ := covered
    have bounds := oldBounds run member
    have low : c.recv.next.val ≤ q := bounds.1.trans lo
    have high : q < c.recv.edge.val := hi.trans_le bounds.2
    have old := (mem_boardSeqs_iff oldBounds (by omega) low high).mpr ⟨run, member, lo, hi⟩
    have queueMember := (queued _).mpr (Or.inl old)
    have ordered := (receiveState_queuedInOrder a p queueHistory rs prior _ queueMember).2 _ priorMarker
    by_contra! tooLate
    rcases Nat.eq_or_lt_of_le tooLate with rfl | beyond
    · exact markerUncovered ⟨run, member, lo, hi⟩
    · rw [le32_ofNat_false beyond (by omega)] at ordered
      exact Bool.false_ne_true ordered
  have keptWithin : ∀ run ∈ remaining,
      final.recv.next.val ≤ run.1 ∧ run.2 ≤ c.recv_cold.early_fin.val := by
    intro run member
    have nonempty := TcpLayerTopDataEarlyAbove.apart_lt remaining remainingRuns.apart run member
    have last : inBoard remaining (run.2 - 1) := ⟨run, member, by omega, by omega⟩
    have below := oldCap _ ((retained _).mp last).1
    exact ⟨(remainingRuns.within run member).1, by omega⟩
  have newInside : final.recv.next.val < c.recv.edge.val := short.trans finishInside
  have taken : x.taken = true := by simp [Rx.taken, verdict, action]
  have pos' : textPosition.val = lifted c.recv.next.val x.seg.header.seq.toNat := by rw [hseg.seq_toNat]; exact pos
  have textLen : x.seg.data.length = sg.text.val := hseg.text.symm
  have textBound : x.seg.data.length ≤ 1073741824 := by rw [textLen]; have := hseg.text_le; omega
  have inWire : ∀ q, c.recv.next.val ≤ q → q < final.recv.next.val →
      inBoard board q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) c.recv.edge.val) := by
    rw [← pos', textLen]
    exact covers
  have positions := (receivePositions_open_nofin a p x c.recv.next.val c.recv.edge.val peer noSyn (Or.inl noFin)
    rxNext receiveWindow liftable receiveBounds span textBound acks).2
  have covered : ∀ q, c.recv.next.val ≤ q → q < final.recv.next.val →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p x := by
    intro q low high
    rcases inWire q low high with old | new
    · exact Or.inl ((queued _).mpr (Or.inl ((mem_boardSeqs_iff oldBounds (by omega) low
          (high.trans newInside)).mpr old)))
    · exact Or.inr ((positions _).mpr ⟨q, new.1, new.2, rfl⟩)
  have absent : UInt32.ofNat final.recv.next.val ∉ rs.queued ∧
      UInt32.ofNat final.recv.next.val ∉ receivePositions a p x := by
    constructor
    · intro present
      rcases (queued _).mp present with member | finish
      · exact gap ((mem_boardSeqs_iff oldBounds (by omega) progress newInside).mp member)
      · rw [priorMarker] at finish
        exact (Nat.ne_of_lt short) (eq_of_wrapped_eq_in_window span progress newInside
          finishAfter finishInside (Option.some.inj finish).symm)
    · intro member
      obtain ⟨q, lo, hi, same⟩ := (positions _).mp member
      have qLow := (Nat.max_le.mp lo).2
      have qHigh := (Nat.lt_min.mp hi).2
      have qIsCursor := eq_of_wrapped_eq_in_window span qLow qHigh progress newInside same.symm
      subst q
      apply textGap room
      rw [pos', ← textLen]
      exact ⟨lo, hi⟩
  have keptBoth : ∀ y ∈ x.d.queued,
      (y ∈ rs.queued ∨ y ∈ receivePositions a p x) ∧
      le32 rs.next y = true ∧ le32 y (UInt32.ofNat c.recv_cold.early_fin.val) = true ∧
      le32 (UInt32.ofNat final.recv.next.val) y = true := by
    intro y member
    rw [outputQueue, List.mem_append, List.mem_singleton] at member
    rcases member with bytesLeft | rfl
    · obtain ⟨held, present, q, lo, hi, rfl⟩ := exists_of_mem_boardSeqs bytesLeft
      have bounds := keptWithin held present
      have old := (retained q).mp ⟨held, present, lo, hi⟩
      have lower : c.recv.next.val ≤ q := by omega
      have upper : q < c.recv.edge.val := (hi.trans_le bounds.2).trans finishInside
      have member := (mem_boardSeqs_iff oldBounds (by omega) lower upper).mpr old.1
      rw [priorNext]
      exact ⟨Or.inl ((queued _).mpr (Or.inl member)),
        le32_ofNat_true lower (by omega), le32_ofNat_true (by omega) (by omega),
        le32_ofNat_true old.2 (by omega)⟩
    · rw [priorNext]
      exact ⟨Or.inl ((queued _).mpr (Or.inr priorMarker)),
        le32_ofNat_true kept.1 (by omega), le32_ofNat_true (by omega) (by omega),
        le32_ofNat_true short.le (by omega)⟩
  have selected : UInt32.ofNat c.recv_cold.early_fin.val ∈ x.d.queued := by
    rw [outputQueue]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have newSpan : c.recv_cold.early_fin.val - c.recv.next.val < 2147483648 := by omega
  obtain ⟨queueOk, after, peerFin, count⟩ :=
    receiveState_open_advances_before_pending_fin a p x rs c.recv.next.val final.recv.next.val
      c.recv_cold.early_fin.val taken noFin establishedAfter prior priorNext priorPending priorMarker
      progress short newSpan covered absent selected keptBoth
  obtain ⟨oldCount, oldCursor, _, oldRing⟩ := buffer
  have cursor : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by simpa [oldFin] using oldCursor
  have queueForm : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs board ∨ y = UInt32.ofNat c.recv_cold.early_fin.val := by
    intro y
    rw [queued, priorMarker, Option.some.injEq]
    exact or_congr_right eq_comm
  have keptFrom : ∀ q, inBoard remaining q →
      inBoard board q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) c.recv.edge.val) :=
    fun q survives => Or.inl ((retained q).mp survives).1
  obtain ⟨accepted, prefixBytes, deliveredBytes, queuedBytes⟩ :=
    recvOctets_and_acceptedBytes_snoc_process_before_pending_fin a p x rs board remaining
      c.recv.irs.val c.recv.next.val final.recv.next.val c.recv_cold.early_fin.val c.recv.edge.val
      (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
      verdict action noSyn peer prior priorNext priorPending priorMarker (by
        rw [outputQueue] at after
        exact after)
      oldBounds queueForm rxNext receiveWindow liftable progress short finishInside.le span textBound
      acks inWire keptWithin keptFrom cursor
      (fun q ⟨r, found, lo, hi⟩ => early r found q lo hi)
  refine ⟨queueOk, ?_, ?_, ?_⟩
  · obtain ⟨left, right⟩ := sentAcks_advance a p x c.recv.next.val final.recv.next.val c.recv.edge.val
      peer rxNext progress newInside.le span remainder
    refine ⟨_, after, rfl, pending.symm, ?_, by simp [peerFin, pending], ?_, ?_, ?_⟩
    · intro _
      change some (UInt32.ofNat c.recv_cold.early_fin.val) = keptPeerFin final
      rw [keptPeerFin, marker, edgeFrame, ite_eq_left ⟨pending, short.le, finishInside⟩]
    · rw [edgeFrame]
      exact left
    · rw [edgeFrame]
      exact right
    · intro y member
      rw [outputQueue, List.mem_append, List.mem_singleton] at member
      rcases member with run | rfl
      · exact Or.inl (exists_of_mem_boardSeqs run)
      · exact Or.inr rfl
  · refine ⟨by rw [count, oldCount, ringLen]; omega, ?_, fun signaled _ => urgent signaled, ?_⟩
    · simp only [pending, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      rw [irsFrame, count, ← Nat.add_assoc, ← cursor, Nat.add_sub_of_le progress]
    · intro k hk
      dsimp only
      by_cases previously : k < c.recv_buffer.len.val
      · rw [oldBytes k previously, prefixBytes (dl + k) (by omega)]
        exact ⟨(oldRing k previously).1, accepted _ (oldRing k previously).2⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j := ⟨k - c.recv_buffer.len.val, by omega⟩
        have inPrefix : j < final.recv.next.val - c.recv.next.val := by rw [ringLen] at hk; omega
        obtain ⟨seen, received⟩ := deliveredBytes j inPrefix
        have index : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        rw [index] at seen received
        rw [newBytes j inPrefix]
        dsimp only at seen received ⊢
        by_cases held : inBoard board (c.recv.next.val + j)
        · have old : inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + j) := held
          simp only [held, old, ↓reduceIte, Nat.add_sub_cancel_left] at seen received ⊢
          exact ⟨seen, received⟩
        · have notHeld : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + j) := held
          simp only [held, notHeld, ↓reduceIte] at seen received ⊢
          have inside : c.recv.next.val + j < final.recv.next.val := by omega
          have text := (inWire _ (Nat.le_add_right _ _) inside).resolve_left held
          have index : c.recv.next.val + j - textPosition.val < sg.text.val := by
            rw [← pos', textLen] at text
            have := (Nat.max_le.mp text.1).1
            have := (Nat.lt_min.mp text.2).1
            omega
          rw [← hdata _ index, pos']
          exact ⟨seen, received⟩
  · intro r member q lo hi
    have present : inBoard remaining q := ⟨r, member, lo, hi⟩
    have old := ((retained q).mp present).1
    obtain ⟨seen, received⟩ := queuedBytes q present
    dsimp only at seen received ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true old)] at seen received
    rw [heldBytes q present, irsFrame]
    exact ⟨seen, received⟩

#print axioms receive_from_pending_fin_prefix

/-- Receive geometry after text leaves a backed peer FIN pending. -/
structure PendingFinReceiveGeometry {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c final : conn.Conn B E) : Prop where
  progresses : c.recv.next.val ≤ final.recv.next.val
  next_le_edge : final.recv.next.val ≤ final.recv.edge.val
  edge : final.recv.edge = c.recv.edge
  irs : final.recv.irs = c.recv.irs
  ring : RingWf lwB final.recv_buffer
  receive_capacity : (lwB.view final.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length
  early_capacity : (lwE.view final.early.rows).length = (lwE.view c.early.rows).length
  room : final.recv.edge.val - final.recv.next.val ≤
    (lwB.view final.recv_buffer.storage).length - final.recv_buffer.len.val
  runs : RunsInv lwE final.early final.recv.next.val
    (min final.recv.edge.val (final.recv.next.val +
      ((lwB.view final.recv_buffer.storage).length - final.recv_buffer.len.val)))
  early_above_next :
    ∀ held ∈ boardOf (lwE.view final.early.rows) final.early.len, final.recv.next.val < held.1

/-- The selected pending-FIN text keeps both receive capacities and leaves
every remaining run strictly above the new receive cursor. -/
theorem pending_fin_receive_geometry {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position : U64}
    (kept : TcpLayerArrive.KeptFin c) (short : final.recv.next.val < c.recv_cold.early_fin.val)
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (native : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE
      c final sg bytes position) :
    PendingFinReceiveGeometry lwB lwE c final := by
  obtain ⟨progress, edge, irs, len, ring, runs, _, oldGap, _, retained, _, _, _, buffers, tables⟩ := native
  have nextBound : final.recv.next.val ≤ final.recv.edge.val := by
    rw [edge]
    exact short.le.trans kept.2.le
  have finalRoom : final.recv.edge.val - final.recv.next.val ≤
      (lwB.view final.recv_buffer.storage).length - final.recv_buffer.len.val := by
    rw [edge, buffers, len]
    omega
  have upper : min final.recv.edge.val (final.recv.next.val +
      ((lwB.view final.recv_buffer.storage).length - final.recv_buffer.len.val)) = c.recv.edge.val := by
    rw [Nat.min_eq_left (by omega), edge]
  have gap : ¬ inBoard (boardOf (lwE.view final.early.rows) final.early.len) final.recv.next.val :=
    fun member => oldGap ((retained final.recv.next.val).mp member).1
  exact ⟨progress, nextBound, edge, irs, ring, buffers, tables, finalRoom,
    by rw [upper]; exact runs, TcpLayerTopDataEarlyAbove.above_of_runs runs gap⟩

theorem needsAck_of_receiveState (a : Agreed) (p : List Event) (x : Rx)
    {before after : ReceiveState}
    (prior : receiveState a p = some before)
    (result : receiveState a (p ++ [.received x]) = some after) :
    needsAck a p x = (x.taken && lt32 before.next after.next) := by
  unfold receiveState at result
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at result
  change receiveStep a (receiveState a p) (p, .received x) = some after at result
  simp only [receiveStep, Option.map_eq_some_iff] at result
  obtain ⟨arrived, read, rfl⟩ := result
  unfold needsAck
  rw [read, prior]
  rfl

/-- An accepted segment without data, SYN or FIN takes no receive positions
and counts as taken. -/
theorem empty_accept_taken {B E : Type} {c : conn.Conn B E} {now : Nat} {bts : Bytes}
    {arv : Arrival} {ceHonored : Bool} {queue : List UInt32} {sample : Option UInt32}
    {a : Agreed} {p : List Event}
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (empty : arv.segment.data = [])
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false) :
    let x := TcpLayerTopDataGeneralRx.openRx c now bts arv .process ceHonored queue sample
    x.taken = true ∧ receivePositions a p x = [] := by
  intro x
  have acceptedVerdict : x.d.verdict = .accept := verdict
  have length : x.seg.segLen = 0 := by
    change arv.segment.segLen = 0
    simp [Segment.segLen, empty, noSyn, noFin]
  refine ⟨?_, by simp [receivePositions, length]⟩
  unfold Rx.taken
  rw [acceptedVerdict]
  rfl

/-- A received segment that adds no receive positions, whose new receive
state is the old one with a queue holding the same positions, keeps
`RecvBufAt`: the octets RCV.NXT passed, the peer's octets and the accepted
bytes stay. -/
theorem recvBuf_without_new_positions {B : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {E : Type} (lwB : PoolProofs.Lawful iR iM)
    {row : conn.Conn B E} {a : Agreed} {p : List Event} {x : Rx} {rs : ReceiveState} {dl : Nat}
    (prior : receiveState a p = some rs)
    (after : receiveState a (p ++ [.received x]) = some { rs with queued := x.d.queued })
    (keepsQueue : ∀ y, y ∈ x.d.queued ↔ y ∈ rs.queued)
    (nothing : receivePositions a p x = [])
    (buffer : RecvBufAt lwB row a p dl) :
    RecvBufAt lwB row a (p ++ [.received x]) dl := by
  have counted : rcvdData a (p ++ [.received x]) = rcvdData a p := by
    unfold rcvdData
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [prior, after]
    have zero : (rs.next - rs.next).toNat = 0 := by
      change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
      simp
    simp [zero]
  obtain ⟨octets, accepted⟩ :=
    receiveBytes_unchanged_without_positions a p x rs prior after keepsQueue nothing
  have stream : peerOctets a (p ++ [.received x]) = peerOctets a p := by
    unfold peerOctets
    rw [octets]
  obtain ⟨b1, b2, b3, b4⟩ := buffer
  exact ⟨by rw [counted]; exact b1, by rw [counted]; exact b2, b3,
    by rw [stream, accepted]; exact b4⟩

#print axioms receive_from_completed_retained_fin
end TcpLayerTopDataGeneralGoTextOpen
