import TcpLayerTopDataGeneralGoTextRecv
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopDataGeneralPredictedSpec
import TcpLayerTopDataGeneralGoTextSpec
import TcpLayerTopDataGeneralRxBridge
import TcpLayerTopDataProcText
import TcpLayerTopDataProcRfc
import TcpLayerTopDataEarlyAbove
import TcpLayerTopCloseArriveTextSpec
import TcpLayerTopCloseArriveAckSyncSpec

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpProtoSpec.HostCalls (tcpLocalConfigOf)
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerTopDataGeneralOpenBranch (recvColdText recvTextFields)
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOpen

theorem text_open_accept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg sl : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sl x.seg) (hslq : sl.seq = sg.seq) (hslt : sl.text = sg.text)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0' : (sg.flags &&& arrive.FIN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnosyn : x.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered x c.recv.next.val c.recv.edge.val)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received x]) = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len)
      c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c6) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧
    RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) ∧
    ArriveTextOpenPost lwB lwE c c6 sg bytes := by
  -- The Rust run.
  obtain ⟨c', hc', hpost, hnoKeptOut⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c sg bytes hstate hfin0
    hsyn0 hfin0' hwf hruns hroom hle hedge hnot_at_next hbytes hnoKept
  rw [hrun] at hc'
  obtain rfl := TcpLayerArrive.ok_inj hc'
  have hpost0 := hpost
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost] at htake
  obtain ⟨-, -, -, -, hn_ge, hn_le, hlen', hruns', -, -, -, -, -, -, -, -, hcov, hstop, hb1sub,
    hold, hnew, hb1bytes⟩ := htake
  -- Fields `arrive_text` keeps.
  have hedge6 : c6.recv.edge = c.recv.edge := by rw [heq]
  have hfin6 : c6.recv.fin = c.recv.fin := by rw [heq]
  have hirs6 : c6.recv.irs = c.recv.irs := by rw [heq]
  -- The segment's place and length in the log's terms.
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := by rw [← hslq]; exact hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := by rw [← hslt]; exact hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by rw [hlen_eq, ← hslt]; have := hseg.text_le; omega
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have noMarker (row : conn.Conn B E) (hno : ¬ TcpLayerArrive.KeptFin row) :
      keptPeerFin row = none := (keptPeerFin_none_iff row).2
        (fun ⟨_, lo, hi⟩ => hno ⟨lo, hi⟩)
  have hrfin' : rs.fin = none := (hrfin hfin0).trans (noMarker c hnoKept)
  obtain ⟨hrcvd, hnxt_rcvd, hsig0, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c6.early.rows) c6.early.len with hb1
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c6.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  have hcov' : ∀ q, c.recv.next.val ≤ q → q < c6.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hcov
  have hstop' : ¬ (inBoard b0 c6.recv.next.val ∨
      (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c6.recv.next.val ∧
       c6.recv.next.val <
         min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val)) := by
    rw [hpos_eq, hlen_eq]; exact hstop
  have hb1sub' : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hb1sub
  -- The log after the arrival.
  obtain ⟨hrq, hrs', hpf', hrcvd'⟩ := receiveArrival_open_nofin a p x rs b0 b1
    c.recv.next.val c6.recv.next.val c.recv.edge.val hverd hact hnosyn hnoOffer hpeer (Bool.or_eq_true_iff.mpr (Or.inl hest)) hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop'
    hb1_win hb1sub' hq
  have hoct := recvOctets_and_acceptedBytes_snoc_process_nofin a p x rs b0 b1 c.recv.irs.val
    c.recv.next.val c6.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    hverd hact hnosyn hnoOffer hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle
    hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq hnxt_rcvd'
    (fun q hin => by
      obtain ⟨r, hr, h1, h2⟩ := hin
      exact hearly r hr q h1 h2)
  dsimp only at hoct
  obtain ⟨hab_mono, hpo_old, hpo_new, hheld⟩ := hoct
  -- The octet the segment carries at stream position `q`, outside the old runs.
  have hseg_byte : ∀ q, ¬ inBoard b0 q →
      (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
        q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) →
      x.seg.data.getD (q - lifted c.recv.next.val x.seg.header.seq.toNat) 0 =
        UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val)) 0#u8).val := by
    intro q _ hacc
    rw [hpos_eq]
    exact hdata _ (by have := Nat.max_le.mp hacc.1; have := Nat.lt_min.mp hacc.2; omega)
  refine ⟨hrq, ?_, ?_, ?_, hpost0⟩
  · -- `rcv_sync`
    obtain ⟨hs1, hs2⟩ := sentAcks_advance a p x c.recv.next.val c6.recv.next.val c.recv.edge.val
      hpeer hnxt hn_ge hn_le hspan (fun sa hsa w hw => hsa2 sa hsa w hw)
    refine ⟨_, hrs', rfl, by simp [hfin6, hfin0], (fun _ => (noMarker c6 hnoKeptOut).symm), by simp [hpf', hfin6, hfin0],
      ?_, ?_, ?_⟩
    · rw [hedge6]; exact hs1
    · rw [hedge6]; exact hs2
    · intro y hy
      exact Or.inl (exists_of_mem_boardSeqs hy)
  · -- `recv_buf_bytes`
    refine ⟨by rw [hrcvd']; omega, ?_, ?_, ?_⟩
    · rw [hfin6, hfin0, hirs6, hrcvd']; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      rw [← Nat.add_assoc, ← hnxt_rcvd', Nat.add_sub_cancel' hn_ge]
    · intro hs _
      rw [hirs6]
      cases hu : ((sg.flags &&& arrive.URG) != 0#u8)
      · have hc := hcons2 hu
        rw [hsig, hu] at hs
        simp only [Bool.false_and, Bool.false_or] at hs
        rw [hc]
        exact hsig0 hs hfin0
      · rw [hcons1 hu]; omega
    · intro k hk
      dsimp only
      by_cases hkl : k < c.recv_buffer.len.val
      · rw [hold k hkl]
        obtain ⟨h1, h2⟩ := hbytes0 k hkl
        refine ⟨?_, hab_mono _ h2⟩
        rw [hpo_old (dl + k) (by omega)]
        exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j := ⟨k - c.recv_buffer.len.val, by omega⟩
        have hj : j < c6.recv.next.val - c.recv.next.val := by omega
        obtain ⟨h1, h2⟩ := hpo_new j hj
        have hidx : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        have hbyte := hnew j hj
        rw [hbyte]
        rw [hidx] at h1 h2
        by_cases hin : inBoard b0 (c.recv.next.val + j)
        · simp only [hin, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        · simp only [hin, ↓reduceIte] at h1 h2 ⊢
          have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ c.recv.next.val + j ∧
              c.recv.next.val + j < min (lifted c.recv.next.val sg.seq.val + sg.text.val)
                c.recv.edge.val := by
            rcases hcov (c.recv.next.val + j) (Nat.le_add_right _ _)
              (by have hh := Nat.add_lt_add_left hj c.recv.next.val; rwa [Nat.add_sub_cancel' hn_ge] at hh) with h | h
            · exact absurd h hin
            · exact h
          rw [← hseg_byte _ hin hacc]
          exact ⟨h1, h2⟩
  · -- `recv_early_bytes`
    intro r hr q h1 h2
    dsimp only
    have hinb1 : inBoard b1 q := ⟨r, hr, h1, h2⟩
    obtain ⟨hl, hm⟩ := hheld q hinb1
    have hbyte := hb1bytes q hinb1
    rw [hbyte, hirs6]
    by_cases hin : inBoard b0 q
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      exact ⟨hl, hm⟩
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
          q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val := by
        rcases hb1sub q hinb1 with h | h
        · exact absurd h hin
        · exact h
      rw [← hseg_byte _ hin hacc]
      exact ⟨hl, hm⟩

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
    (noSyn : x.seg.header.flags.syn = false) (noFin : x.seg.header.flags.fin = false)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : established a (p ++ [.received x]) = true)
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
  have positions := (receivePositions_open_nofin a p x c.recv.next.val c.recv.edge.val peer noSyn (Or.inl noFin)
    rxNext receiveWindow liftable bound span lengthBound acks).2
  have modelCovers : ∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p x := by
    intro q lo hi
    rcases covers' q lo hi with held | incoming
    · left
      exact (queued _).mpr (Or.inl ((mem_boardSeqs_iff boardBounds (by omega) lo (hi.trans inside)).mpr held))
    · exact Or.inr ((positions _).mpr ⟨q, incoming.1, incoming.2, rfl⟩)
  obtain ⟨queueOK, modelNext, peerFin, byteCount⟩ :=
    receiveState_open_joins_kept_fin a p x rs c.recv.next.val c.recv_cold.early_fin.val taken noFin
      establishedAfter before oldNext pending marker ahead (by omega) modelCovers emptyQueue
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
    (establishedAfter : established a (p ++ [.received x]) = true)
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

/-- A no-FIN data segment can finish an already queued FIN by filling
the gap to its backing run. The completed FIN is not a receive-ring byte. -/
theorem text_open_fin_from_queue {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position textPosition : U64}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx} {rs : ReceiveState}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (noFin : x.seg.header.flags.fin = false)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : established a (p ++ [.received x]) = true)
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
    (nativeState : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (positionRun : seq.lift_seq c.recv.next sg.seq = ok position)
    (textPositionRun : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val)) (c.recv.edge.val - c.recv.next.val))
            ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val))
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (run : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c6) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧ RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  have noNativeFin : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact noFin)
  obtain ⟨beforeFin, afterFin, actual, call, _, _, _, _, _, finished, finalNext,
      take, sameRing, emptyRuns, sameEdge, sameIrs, _⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes bR bM eR eM lwB lwE c sg bytes
      position textPosition c.recv.next.val nativeState mask ring runs kept edge oldFin positionRun
      textPositionRun inOrder newText noNativeFin fit backed
  rw [run] at call
  obtain rfl := TcpLayerArrive.ok_inj call
  exact receive_from_completed_retained_fin lwB lwE hseg hdata noSyn noFin verdict action
    rxNext receiveWindow peer establishedAfter before oldNext pending marker oldFin kept liftable
    span pos queued acks remainder hbuf hearly runs outputQueue finished finalNext take
    sameRing emptyRuns sameEdge sameIrs

/-- Read the actual text input and final receive writeback after an
advancing ACK. The ACK and the following setup keep the receive storage
and the pending FIN at their original positions. -/
theorem advancing_ack_text_stage {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val) :
    c2.send.una = ack ∧ reply = .None ∧
    ∃ (input output : conn.Conn B E),
      input.state = .Established ∧ input.recv = c.recv ∧ input.recv_buffer = c.recv_buffer ∧
      input.early = c.early ∧ recvTextFields input = recvTextFields c ∧
      TextHostFrame c input ∧ ColdMaskSound input ∧
      arrive.Conn.arrive_text iR iM eR eM input sg bytes = ok output ∧
      final.state = output.state ∧ final.recv = output.recv ∧ final.recv_buffer = output.recv_buffer ∧
      final.early = output.early ∧ recvTextFields final = recvTextFields output ∧ TextHostFrame output final ∧
      (output.ack_owed = true → final.ack_owed = true) ∧
      (final.state ≠ .Closed → output.ack_owed = true → final.owes = true) ∧
      input.timers.retransmit = c2.timers.retransmit ∧ input.now = c2.now ∧ input.rtt = c2.rtt ∧
      final.timers.retransmit = output.timers.retransmit ∧ final.now = output.now ∧
      final.rtt = output.rtt ∧ (ColdMaskSound output → ColdMaskSound final) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack', step, post, ackRun, lifted, _, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun)
  rw [liftAck] at lifted
  obtain rfl := TcpLayerArrive.ok_inj lifted
  have lower := (Nat.sub_le c.send.una.val c.send.max_window.val).trans advancing.le
  obtain ⟨mask, ackDeferred, _, _, _, _, _, _, _, _, una, _, _, _, recv, ackNow, ackEnds, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, ackGeneration, _, _, _, cold, _, _, _, _, _, _, ackAdvice,
    _, _, _, _, _, _, _, _, _, after⟩ :=
    inside ⟨lower, sent⟩
  obtain ⟨state, ackReports⟩ : c2.state = .Established ∧ c2.reports = c.reports := by
    have notFinWait : c.state ≠ .FinWait1 := by rw [established]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [established]; intro h; cases h
    have notLastAck : c.state ≠ .LastAck := by rw [established]; intro h; cases h
    by_cases finished : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = true
    · obtain ⟨_, state, _, _, reports, _⟩ := (after.2 finished).2.2.2 notFinWait notClosing notLastAck
      exact ⟨state.trans established, reports⟩
    · obtain ⟨_, state, _, _, reports, _⟩ := after.1 (Bool.eq_false_iff.mpr finished)
      exact ⟨state.trans established, reports⟩
  have inactive : c.state ≠ .SynReceived := by
    rw [established]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl inactive)
  obtain ⟨step, post, ackRun, _, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sackLen ce
      reply final c run noRst hunsent stamp checks ⟨noSyn, rfl⟩ hasAck
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun)
  obtain ⟨noReply, _, input, output, textInput, finalTimer, finalNow, finalRtt, entered, finalState, outputSound, finalRecv,
    finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes, -⟩ := tail rfl
  obtain ⟨inputTimer, inputNow, inputRtt, inputRecv, inputState, inputRing, inputRuns, inputCold,
    inputHost, inputMask, -⟩ :=
    entered (by rw [recv]; exact env.next_lim)
  have hr := inputRecv.trans recv
  obtain ⟨buffer, early⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM _ _
    sg sack sackLen go
  have hb := inputRing.trans buffer
  have he := inputRuns.trans early
  have ackFields : recvTextFields c2 = recvTextFields c := by
    unfold recvTextFields
    rw [cold, ackReports]
  have ackHost : TextHostFrame c c2 := ⟨ackGeneration, ackEnds, ackNow, ackAdvice, by
    rw [state] at ackDeferred
    exact ackDeferred⟩
  rw [ite_eq_left advancing] at una
  exact ⟨una, noReply, input, output, inputState.trans state, hr, hb, he,
    inputCold.trans ackFields, ackHost.trans inputHost, inputMask mask,
    textInput, finalState, finalRecv, finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt, outputSound⟩

/-- An advancing ACK that answers `Go` preserves the backing receive storage
through the actual text input. When the new text reaches the backing run,
the text stage consumes the retained FIN and leaves the received bytes
through that FIN in order. -/
theorem advancing_ack_joins_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next sg.seq = ok position)
    (textRun : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    c2.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
    final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
    final.early.len = 0#usize ∧ final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
    final.ack_owed = true ∧ final.owes = true ∧
    final.timers.retransmit = c2.timers.retransmit ∧ final.now = c2.now ∧ final.rtt = c2.rtt ∧
    ∃ (input output beforeFin : conn.Conn B E),
      input.recv = c.recv ∧ input.recv_buffer = c.recv_buffer ∧ input.early = c.early ∧
      input.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM input sg bytes = ok output ∧
      final.recv = output.recv ∧ final.early = output.early ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
      final.recv_buffer = beforeFin.recv_buffer := by
  obtain ⟨una, noReply, input, output, state, hr, hb, he, cold, _, mask, textInput, finalState,
    finalRecv, finalRing, finalEarly, _, _, ackFrame, owedFrame,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have hf : input.recv_cold.early_fin = c.recv_cold.early_fin := congrArg (fun fields => fields.1.1) cold
  have keptInput : TcpLayerArrive.KeptFin input := by
    change input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val
    rw [hr, hf]
    exact kept
  obtain ⟨beforeFin, _, actual, arrived, _, _, _, _, _, consumed, next, received, sameRing,
    empty, finalEdge, finalIrs, closes, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE
      input sg bytes position textPosition c.recv.next.val (Or.inl state)
      mask (by rw [hb]; exact ring) (by rw [he, hr, hb]; exact runs)
      keptInput (by rw [hr]; exact edge) (by rw [hr]; exact fresh)
      (by rw [hr]; exact positionRun) textRun (by rw [hr]; exact inOrder)
      (by rw [hr]; exact newText) noFin fit (by rw [he, hr, hb, hf]; exact backed)
  rw [textInput] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  have outputState := (closes state).1
  have closed := finalState.trans outputState
  have ack := (closes state).2.1
  obtain ⟨clockAfterText, rttAfterText, _, timerAfterText⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM lwB lwE state mask
      (by rw [hb]; exact ring) (by rw [he, hr, hb]; exact runs)
      (by rw [hr]; exact kept.1.trans kept.2.le) (by rw [hr]; exact edge) fit textInput
  have survives : output.timers.retransmit = input.timers.retransmit := by
    rcases timerAfterText with same | ⟨reset, _⟩
    · exact same
    · rw [outputState] at reset
      cases reset
  refine ⟨una, noReply, closed,
    by rw [finalRecv, consumed], by rw [finalRecv, next, hf], by rw [finalEarly, empty],
    by rw [finalRecv, finalEdge, hr], by rw [finalRecv, finalIrs, hr],
    ackFrame ack, owedFrame (by rw [closed]; intro impossible; cases impossible) ack,
    finalTimer.trans (survives.trans inputTimer), finalNow.trans (clockAfterText.trans inputNow),
    finalRtt.trans (rttAfterText.trans inputRtt), input, output, beforeFin, hr, hb, he, hf, textInput, finalRecv, finalEarly, ?_,
    finalRing.trans sameRing⟩
  simpa only [TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes, hr, hb, he, hf] using received

/-- The pure advancing ACK at RCV.NXT keeps the backed FIN in the actual
output row when its segment carries no sequence space. -/
theorem advancing_ack_without_text {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (flags : (sg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (position : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (empty : ¬ sg.text > 0#usize) :
    c2.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv = c.recv ∧ final.recv_buffer = c.recv_buffer ∧ final.early = c.early ∧
    final.recv_cold.early_fin = c.recv_cold.early_fin := by
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, cold, _, _, text, finalState,
    finalRecv, finalRing, finalEarly, finalCold, _, _, _, _, _, _, _, _, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have same := TcpLayerTopDataGeneralPredictedSpec.arrive_text_empty_eq iR iM eR eM input sg bytes
    state (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).1
    (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).2.2.1
    (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).2.2.2.1
    (by rw [recv]; exact position) empty
  have bounded : ¬ input.recv.next ≥ seq.LIMIT := by
    change ¬ seq.LIMIT.val ≤ input.recv.next.val
    rw [recv]
    exact Nat.not_le_of_gt env.next_lim
  rw [ite_eq_right bounded, text] at same
  obtain rfl := TcpLayerArrive.ok_inj same
  exact ⟨una, noReply, finalState.trans state, finalRecv.trans recv, finalRing.trans buffer,
    finalEarly.trans early, congrArg (fun fields => fields.1.1) (finalCold.trans cold)⟩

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

/-- The actual advancing-ACK continuation keeps its pending FIN when
in-order text leaves the established receive phase open. -/
theorem advancing_ack_keeps_fin_after_inorder_text {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (remains : final.state = .Established ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) :
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv.fin = false ∧ final.recv_cold.early_fin = c.recv_cold.early_fin ∧
    final.recv.next.val < c.recv_cold.early_fin.val ∧
    (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
      held.2 = c.recv_cold.early_fin.val) ∧
    TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
    recvColdText final.recv_cold = recvColdText c.recv_cold ∧
    final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final ∧
    final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
    final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, cold, inputHost, mask, textRun, stateAfter,
    finalRecv, finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes, _, _, _, _, _, _, finalSound⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have marker : input.recv_cold.early_fin = c.recv_cold.early_fin := congrArg (fun fields => fields.1.1) cold
  have finalMarker : final.recv_cold.early_fin = output.recv_cold.early_fin := congrArg (fun fields => fields.1.1) finalCold
  have keptInput : TcpLayerArrive.KeptFin input := by
    change input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val
    rw [recv, marker]
    exact kept
  have backedInput : ∃ held ∈ boardOf (lwE.view input.early.rows) input.early.len,
      held.2 = input.recv_cold.early_fin.val := by
    rw [early, marker]
    exact backed
  have staysOpen : output.state = .Established ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE input sg textPosition :=
    remains.imp (stateAfter.symm.trans ·) (by
      intro short
      unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
      rw [recv, buffer, early, marker]
      exact short)
  obtain ⟨stillOpen, pending, held, pointer, reports, textHost, _, preserved, textSound⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_keeps_pending_fin iR iM eR eM lwB lwE
      state mask (by rw [buffer]; exact ring) (by rw [early, recv, buffer]; exact runs)
      (by rw [recv]; exact fresh) keptInput (by rw [recv]; exact edge)
      (by rw [recv]; exact lifted) textLifted (by rw [recv]; exact inOrder)
      (by rw [recv]; exact newText) noFin noUrg fit textRun staysOpen
  obtain ⟨below, stillBacked, octets, ack, counted⟩ := preserved backedInput
  have textFields : recvTextFields output = recvTextFields input := by
    unfold recvTextFields
    rw [held, reports]
  have fields := finalCold.trans (textFields.trans cold)
  have live : final.state ≠ .Closed := by
    rw [stateAfter, stillOpen]
    intro impossible
    cases impossible
  refine ⟨una, noReply, stateAfter.trans stillOpen, by rw [finalRecv]; exact pending,
    finalMarker.trans ((congrArg conn.RecvCold.early_fin held).trans marker), ?_, ?_, ?_,
    congrArg Prod.fst fields, by rw [finalRecv, pointer, recv], congrArg Prod.snd fields,
    (inputHost.trans textHost).trans finalHost, finalAck ack, finalOwes live ack, finalSound textSound,
    by rw [finalRecv, counted, recv]⟩
  · rw [finalRecv, ← marker]
    exact below
  · rw [finalEarly, ← marker]
    exact stillBacked
  · unfold TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes at *
    rw [finalRecv, finalRing, finalEarly, ← recv, ← buffer, ← early]
    exact octets

#print axioms advancing_ack_keeps_fin_after_inorder_text

/-- An established row with a backed FIN selects its advancing ACK from
the options actually read by the row arrival. In-order text that stops short
keeps the marker and its backing run in the selected row. -/
theorem arrive_row_advancing_ack_keeps_pending_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (remains : final.state = .Established ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      final.recv.fin = false ∧ final.recv_cold.early_fin = c.recv_cold.early_fin ∧
      final.recv.next.val < c.recv_cold.early_fin.val ∧
      (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
        held.2 = c.recv_cold.early_fin.val) ∧
      TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
      recvColdText final.recv_cold = recvColdText c.recv_cold ∧
      final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final ∧
      final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
      final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes net sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  obtain ⟨sacks, sackLen, marked, afterAck, general, go, _, _, _, ceForward, ceBack⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backed liftAck advancing sent run
  obtain ⟨una, quiet, stillOpen, active, marker, below, held, octets, cold, pointer, reports, host,
    finalAck, finalOwes, finalMask, counted⟩ :=
    advancing_ack_keeps_fin_after_inorder_text
    lwB lwE env established general noRst stamp checks noSyn hasAck go liftAck advancing sent
    ring runs kept edge backed fresh lifted textLifted inOrder newText noFin noUrg fit remains
  exact ⟨sacks, sackLen, marked, afterAck, general, go, una, quiet, stillOpen, ceForward, ceBack,
    active, marker, below, held, octets, cold, pointer, reports, host, finalAck, finalOwes, finalMask, counted⟩

#print axioms arrive_row_advancing_ack_keeps_pending_fin

/-- An actual row arrival that advances SND.UNA and fills the gap to the
stored FIN returns CLOSE-WAIT with its ACK owed and its received octets
before the FIN available in the ring. -/
theorem arrive_row_advancing_ack_joins_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      afterAck.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      final.early.len = 0#usize ∧ final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
      final.ack_owed = true ∧ final.owes = true ∧
      final.timers.retransmit = afterAck.timers.retransmit ∧ final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
      ∃ beforeFin,
        TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
        final.recv_buffer = beforeFin.recv_buffer := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes net sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  have backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val := by
    obtain ⟨held, member, marker, _⟩ := reaches
    exact ⟨held, member, marker⟩
  obtain ⟨sacks, sackLen, marked, afterAck, general, go, _, _, _, ceForward, ceBack⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backed liftAck advancing sent run
  obtain ⟨una, quiet, closed, consumed, next, cleared, edgeFrame, irs, ackOwed, owes, timer, clock, rtt,
    _, _, beforeFin, _, _, _, _, _, _, _, octets, sameRing⟩ := advancing_ack_joins_retained_fin
      lwB lwE env established general noRst stamp checks noSyn hasAck go liftAck advancing sent
      ring runs kept edge fresh lifted textLifted inOrder newText noFin fit reaches
  exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet, closed,
    consumed, next, cleared, edgeFrame, irs, ackOwed, owes, timer, clock, rtt, beforeFin, octets, sameRing⟩

#print axioms arrive_row_advancing_ack_joins_retained_fin

/-- The capped text and the backing run select whether an actual advancing
ACK completes the pending FIN or keeps it for a subsequent arrival. -/
theorem arrive_row_advancing_ack_backed_fin_cases {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (arrival : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      afterAck.send.una = ack ∧ reply = .None ∧
      ((final.state = .Established ∧ final.recv.fin = false ∧
        final.recv_cold.early_fin = c.recv_cold.early_fin ∧ final.recv.next.val < c.recv_cold.early_fin.val ∧
        (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
          held.2 = c.recv_cold.early_fin.val) ∧
        TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
        recvColdText final.recv_cold = recvColdText c.recv_cold ∧
        final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final) ∨
       (final.state = .CloseWait ∧ final.recv.fin = true ∧
        final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ final.early.len = 0#usize ∧
        final.ack_owed = true ∧ final.owes = true ∧ final.timers.retransmit = afterAck.timers.retransmit ∧
        final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
        ∃ beforeFin,
          TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
          final.recv_buffer = beforeFin.recv_buffer)) := by
  obtain ⟨run, member, endAt⟩ := backed
  let stop := c.recv.next.val + min
    (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
      (c.recv.edge.val - c.recv.next.val))
      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    (c.recv_cold.early_fin.val - c.recv.next.val)
  by_cases reaches : run.1 ≤ stop
  · obtain ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      closed, consumed, next, cleared, _, _, ackOwed, owes, timer, clock, rtt, beforeFin, octets, ring⟩ :=
      arrive_row_advancing_ack_joins_retained_fin lwB lwE key env established ready endpoints
        arrival noRst stamp checks noSyn hasAck liftAck advancing sent ring runs kept edge fresh
        lifted textLifted inOrder newText noFin fit ⟨run, member, endAt, reaches⟩
    exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      Or.inr ⟨closed, consumed, next, cleared, ackOwed, owes, timer, clock, rtt, beforeFin, octets, ring⟩⟩
  · have gap : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition :=
      ⟨run, member, endAt, Nat.lt_of_not_ge reaches⟩
    obtain ⟨sacks, sackLen, marked, afterAck, general, go, una, quiet, stillOpen, ceForward,
      ceBack, fresh, marker, below, held, octets, cold, pointer, reports, host, _, _, _, _⟩ :=
      arrive_row_advancing_ack_keeps_pending_fin lwB lwE key
          env established ready endpoints arrival noRst stamp checks noSyn hasAck liftAck advancing sent
          ring runs kept edge ⟨run, member, endAt⟩ fresh lifted textLifted inOrder newText noFin noUrg fit (Or.inr gap)
    exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      Or.inl ⟨stillOpen, fresh, marker, below, held, octets, cold, pointer, reports, host⟩⟩

#print axioms arrive_row_advancing_ack_backed_fin_cases

#print axioms advancing_ack_text_stage
#print axioms advancing_ack_without_text
/-- Interpret a completed retained FIN using the row's existing receive
history. The processed decision has no queued positions because the
actual final row cleared its early runs. -/
theorem retained_fin_receive_of_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    {c final beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (consumed : final.recv.fin = true) (next : final.recv.next.val = c.recv_cold.early_fin.val + 1)
    (received : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (ring : final.recv_buffer = beforeFin.recv_buffer) (empty : final.early.len = 0#usize)
    (edge : final.recv.edge = c.recv.edge) (irs : final.recv.irs = c.recv.irs)
    (ceHonored : Bool) (sample : Option UInt32) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) := by
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro h; cases h
  obtain ⟨old, before, oldNext, oldDone, oldMarker, _, acks, remainder, queued⟩ :=
    rowMatch.rcv_sync connected notSynSent
  rw [env.rcv] at before
  obtain rfl := Option.some.inj before
  have pending : rs.finDone = false := oldDone.trans fresh
  have marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [oldMarker fresh, keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
  have early := rowMatch.recv_early_bytes connected notSynSent
  have inQueue (y : UInt32) : y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val := by
    have h := queued_iff_board_or_fin lwB lwE c inc.agreed inc.proto rs env.rcv pending queued early y
    rw [h, marker, Option.some.injEq]
    exact or_congr Iff.rfl eq_comm
  have establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have acked := ((Bool.and_eq_true _ _).mp establishedHistory).2
    obtain ⟨peer, peerSynBefore⟩ := Option.isSome_iff_exists.mp env.peer_syn
    unfold established
    rw [TcpProtoSpec.Handshake.peerSyn_append peerSynBefore,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ acked]
    rfl
  have outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) := by
    have zero : final.early.len.val = 0 := by rw [empty]; rfl
    simp [x, TcpLayerTopDataGeneralRx.openRx, boardOf, boardSeqs, zero]
  exact receive_from_completed_retained_fin lwB lwE (x := x) segment data noSyn noFin verdict rfl
    rfl rfl env.peer_syn establishedAfter env.rcv oldNext pending marker fresh kept env.next_lo
    env.wnd_le position inQueue acks remainder (rowMatch.recv_buf_bytes connected notSynSent)
    early runs outputQueue consumed next received ring empty edge irs

private theorem needsAck_of_receiveState (a : Agreed) (p : List Event) (x : Rx)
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

/-- An advancing ACK with an accepted segment builds a valid receive event
from the queue positions that the native text stage retained. -/
theorem recvOk_of_advancing_ack {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {ack : U64} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (segment : SegRel sg arv.segment)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (noRst : arv.segment.header.flags.rst = false) (noSyn : arv.segment.header.flags.syn = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (rx : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ce : Bool) (ceForward : ce = true → arv.ce = true)
    (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (ecn : ecnRequired p = true → c.agreed.ecn = .On)
    (queue : List UInt32) (sample : Option UInt32)
    (sampleOk : ∀ value, sample = some value →
      tsOkNow a p = true ∧
      acksNew a p (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
        (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample
    ReceiveQueueOk a p x → RecvOk net (tcpLocalConfigOf rb key) a p x := by
  intro x queueOk
  have unaLower : 4294967296 ≤ c.send.una.val := by
    have lower := env.iss_lo.trans env.iss_le_una
    rw [show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; decide] at lower
    exact lower
  have unaLimit : c.send.una.val < 2 ^ 62 := by
    have bound := env.una_le_max.trans_lt env.max_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at bound
    exact bound
  obtain ⟨selected, lift, liftedAck⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack unaLimit)
  rw [liftAck] at lift
  obtain rfl := TcpLayerArrive.ok_inj lift
  have bounds : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨(Nat.sub_le c.send.una.val c.send.max_window.val).trans advancing.le, sent⟩
  have processAck : ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, segment.ack]
    rw [TcpLayerTopDataGeneralClassify.ackAction_open _ _ _ _ unaLower env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le
      (by simpa using sg.ack.hBounds), ← liftedAck]
    exact ite_eq_left_of_eq_true _ _ (eq_true bounds)
  open TcpLayerTopDataGeneralRx in
  have inWindow : rxInWin c arv.segment = true := by
    cases missing : rxMissing c arv.segment <;> cases paws : rxPawsRej c arv.segment <;>
      cases window : rxInWin c arv.segment <;>
      first | rfl | simp [rxVerd, missing, paws, window] at verdict
  have keepDecision : x.d.verdict ≠ .rejectSendAck := by
    show TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ _
    rw [verdict]; intro h; cases h
  have hasStamp : x.d.verdict ≠ .dropMissingTs := by
    show TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ _
    rw [verdict]; intro h; cases h
  have action : ActionOk (tcpLocalConfigOf rb key) a p x :=
    TcpLayerTopDataGeneralRxAction.actionOk_synced rb key a p x env.phase env.time_wait
      keepDecision hasStamp (Or.inr (Or.inl inWindow))
      (TcpLayerTopDataGeneralRxAction.synced_ack rb key a p x _ env.phase
        noRst noSyn hasAck processAck.symm)
  exact TcpLayerTopDataGeneralGoTextRecv.recvOk_go rb key net env c.now.val bts arv rx rfl
    dispatched hasStamp noRst noSyn hasAck ce ceForward (fun h0 _ => ceBack h0) ecn queue sample action queueOk sampleOk

#print axioms recvOk_of_advancing_ack

/-- An accepted partial receive that stops before the backed peer FIN: the
decision's queue and the receive sync, buffer and run clauses after it, from
the row's earlier clauses and the native readback. It reads no URG bit; the
urgent state enters only through the consumed count when the signal is set. -/
theorem pending_fin_receive_queue {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (pending : final.recv.fin = false)
    (short : final.recv.next.val < c.recv_cold.early_fin.val)
    (native : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM
      lwB lwE c final sg bytes textPosition)
    (marker : final.recv_cold.early_fin = c.recv_cold.early_fin)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + (receivedStream (entries inc.log)).length)
    (ceHonored : Bool) (sample : Option UInt32) :
    let queued := boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored queued sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) := by
  intro queued x
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro h; cases h
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
    rfl
  have establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have acked := ((Bool.and_eq_true _ _).mp establishedHistory).2
    obtain ⟨peer, peerBefore⟩ := Option.isSome_iff_exists.mp env.peer_syn
    unfold established
    rw [TcpProtoSpec.Handshake.peerSyn_append peerBefore,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ acked]
    rfl
  have queueHistory : ∀ before r after,
      inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
    intro before r after historySplit
    have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
      rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
      apply TcpProtoSpec.SendStream.withPrefix_append_mem
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history
    have valid : RecvOk net (cfgOf secret) inc.agreed before r := (events _ seen).2.2.2.2.2.2
    exact valid.2.2.2.2.2.1
  have priorBuf := rowMatch.recv_buf_bytes connected notSynSent
  have priorSync := rowMatch.rcv_sync connected notSynSent
  exact receive_from_pending_fin_prefix lwB lwE (x := x)
    segment data noSyn noFin verdict rfl rfl rfl env.peer_syn establishedAfter fresh kept
    env.next_lo env.wnd_le room queueHistory position priorSync
    priorBuf (rowMatch.recv_early_bytes connected notSynSent) runs
    (rowMatch.kept_fin_backed connected markerPresent) rfl pending marker short urgent native

#print axioms pending_fin_receive_queue

/-- An accepted partial receive reads its decision and octets from the row
that keeps the peer FIN pending. The receive facts carry into the log after
the allowed reaction entries. -/
theorem pending_fin_receive_of_row {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (noUrg : arv.segment.header.flags.urg = false)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (pending : final.recv.fin = false)
    (short : final.recv.next.val < c.recv_cold.early_fin.val)
    (native : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM
      lwB lwE c final sg bytes textPosition)
    (cold : recvColdText final.recv_cold = recvColdText c.recv_cold)
    (pointer : final.recv.urgent = c.recv.urgent)
    (ceHonored : Bool) (sample : Option UInt32) :
    let queued := boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored queued sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RxUrgentAt final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    needsAck inc.agreed inc.proto x = true ∧
    (∀ (m : RecvMore) (rest : List (Entry Msg)),
      (∀ e ∈ rest, TcpLayerTopDataGeneralGoLog.BurstEntry e) →
      (∀ e ∈ rest, ∀ y m', e ≠ .received y m') →
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: rest)
      RcvSyncAt lwE final inc'.agreed inc'.proto ∧
      RecvBufAt lwB final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      RecvEarlyAt lwB lwE final inc'.agreed inc'.proto ∧
      RxUrgentAt final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      final.recv.irs.val + 1 ≤ final.recv.urgent.val ∧
      (final.recv_cold.urgent_signaled = false → ∀ v,
        rcvUpOffset inc'.agreed inc'.proto = some v → v ≤ (receivedStream (entries inc'.log)).length)) := by
  intro queued x
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro h; cases h
  have marker : final.recv_cold.early_fin = c.recv_cold.early_fin := congrArg Prod.fst cold
  have signal : final.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled :=
    congrArg (fun fields => fields.2.1) cold
  have consumed : final.recv_cold.consumed = c.recv_cold.consumed :=
    congrArg (fun fields => fields.2.2) cold
  have establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have acked := ((Bool.and_eq_true _ _).mp establishedHistory).2
    obtain ⟨peer, peerBefore⟩ := Option.isSome_iff_exists.mp env.peer_syn
    unfold established
    rw [TcpProtoSpec.Handshake.peerSyn_append peerBefore,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ acked]
    rfl
  have priorBuf := rowMatch.recv_buf_bytes connected notSynSent
  have priorSync := rowMatch.rcv_sync connected notSynSent
  have urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
    rw [signal, consumed, native.2.2.1]
    exact fun signaled => priorBuf.2.2.1 signaled fresh
  obtain ⟨queueOk, sync, buffer, early⟩ :=
    pending_fin_receive_queue lwB lwE (bts := bts) env rowMatch history establishedRow establishedHistory
      segment data noSyn noFin verdict fresh kept room position runs pending short
      native marker urgent ceHonored sample
  have noPeerFin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨_, _, _, _, _, peer, _⟩ := priorSync
    rw [fresh] at peer
    cases mark : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some finish => rw [mark] at peer; cases peer
  have noOffset : rxUrgentOffset inc.agreed inc.proto x = none := by
    have clear : x.seg.header.flags.urg = false := noUrg
    simp only [rxUrgentOffset, rxUrgent, clear, Bool.false_eq_true, ↓reduceIte]
  have urgentOffset : rcvUpOffset inc.agreed (inc.proto ++ [.received x]) =
      rcvUpOffset inc.agreed inc.proto := by
    rw [rcvUpOffset_snoc_process_open inc.agreed inc.proto x rfl
      (phase_synchronized_of_established establishedAfter) noPeerFin, noOffset]
  have urgentSync : RxUrgentAt final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length := by
    unfold RxUrgentAt
    rw [urgentOffset, signal, native.2.2.1, pointer]
    exact rowMatch.rx_urgent_sync connected notSynSent fresh
  refine ⟨queueOk, sync, buffer, early, urgentSync, ?_, fun m rest burst noReceive => ?_⟩
  · obtain ⟨after, afterState, afterNext, _⟩ := sync
    obtain ⟨progress, _, _, _, _, _, _, _, physicalGap, _⟩ := native
    have beforeEdge : final.recv.next.val < c.recv.edge.val := short.trans kept.2
    have advanced : c.recv.next.val < final.recv.next.val := by
      by_contra! notAdvanced
      have same := Nat.le_antisymm notAdvanced progress
      have gap := physicalGap room
      rw [same] at gap beforeEdge
      exact gap ⟨Nat.max_le.mpr ⟨inOrder, Nat.le_refl _⟩, Nat.lt_min.mpr ⟨by omega, beforeEdge⟩⟩
    have taken : x.taken = true := by
      have accepted : x.d.verdict = .accept := verdict
      rw [Rx.taken, accepted]
      rfl
    have span : final.recv.next.val - c.recv.next.val < 2147483648 := by
      have width := env.wnd_le
      omega
    rw [needsAck_of_receiveState _ _ _ env.rcv afterState, taken, Bool.true_and, env.rcv_next,
      afterNext, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    change TcpProtoSpec.Before.lt32 (UInt32.ofNat c.recv.next.val)
      (UInt32.ofNat final.recv.next.val) = true
    unfold TcpProtoSpec.Before.lt32
    rw [ofNat32_sub_toNat progress (by omega)]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    omega
  · obtain ⟨processedSync, processedBuffer, processedEarly, processedUrgent⟩ :=
      TcpLayerTopDataGeneralGoTextRecv.rx_clauses_procInc
        (c6 := final) (c' := final) burst noReceive rfl rfl rfl rfl sync buffer early urgentSync
    refine ⟨processedSync, processedBuffer, processedEarly, processedUrgent, ?_⟩
    let logged := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: rest)
    have agreement : logged.agreed = inc.agreed := rfl
    have protocol : logged.proto = inc.proto ++ [.received x] ++ proj rest :=
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto inc x m rest
    have delivered : (receivedStream (entries logged.log)).length =
        (receivedStream (entries inc.log)).length := by
      rw [show entries logged.log = _ from
        TcpLayerTopDataGeneralGoLog.procInc_entries inc (Entry.received x m :: rest)]
      rw [TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst _ _ x m burst]
    obtain ⟨_, _, _, _, _, offset, _⟩ :=
      TcpLayerTopDataGeneralGoTextRecv.obs_append_cwnd inc.agreed (inc.proto ++ [.received x]) (proj rest)
        (TcpLayerTopDataGeneralGoTextRecv.proj_burst_cwnd rest burst noReceive)
    change _ ∧ (final.recv_cold.urgent_signaled = false → ∀ v,
      rcvUpOffset logged.agreed logged.proto = some v → v ≤ (receivedStream (entries logged.log)).length)
    rw [agreement, protocol, delivered, offset, urgentOffset, signal, native.2.2.1, pointer]
    exact rowMatch.rx_urgent_floor connected notSynSent fresh

#print axioms pending_fin_receive_of_row

/-- The actual advancing ACK selects the pending FIN route when its
in-order text stops before the backing run. Its selected row and receive
event agree through the processed log. -/
theorem advancing_ack_receives_pending_fin {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noRst : arv.segment.header.flags.rst = false) (noSyn : arv.segment.header.flags.syn = false)
    (noFin : arv.segment.header.flags.fin = false) (noUrg : arv.segment.header.flags.urg = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (liftedStart : seq.lift_seq c.recv.next sg.seq = ok position)
    (textStart : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (gap : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition)
    (rx : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ceForward : ce = true → arv.ce = true)
    (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (sample : Option UInt32)
    (sampleOk : ∀ queue value, sample = some value →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
        (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv.fin = false ∧ final.recv_cold.early_fin = c.recv_cold.early_fin ∧
    final.recv.next.val < c.recv_cold.early_fin.val ∧
    (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
      held.2 = c.recv_cold.early_fin.val) ∧
    final.reports = c.reports ∧ TextHostFrame c final ∧
    final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
    final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 ∧
    TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
    let queue := boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample
    RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RxUrgentAt final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    needsAck inc.agreed inc.proto x = true ∧
    (∀ (m : RecvMore) (rest : List (Entry Msg)),
      (∀ e ∈ rest, TcpLayerTopDataGeneralGoLog.BurstEntry e) →
      (∀ e ∈ rest, ∀ y m', e ≠ .received y m') →
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: rest)
      RcvSyncAt lwE final inc'.agreed inc'.proto ∧
      RecvBufAt lwB final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      RecvEarlyAt lwB lwE final inc'.agreed inc'.proto ∧
      RxUrgentAt final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      final.recv.irs.val + 1 ≤ final.recv.urgent.val ∧
      (final.recv_cold.urgent_signaled = false → ∀ v,
        rcvUpOffset inc'.agreed inc'.proto = some v → v ≤ (receivedStream (entries inc'.log)).length)) := by
  obtain ⟨runBacks, found, finish, stops⟩ := gap
  have backing : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val := ⟨runBacks, found, finish⟩
  have finBit := and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (segment.flags ▸ noFin)
  have urgBit := and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) (segment.flags ▸ noUrg)
  have textLifted : textPosition.val = lifted c.recv.next.val sg.seq.val := by
    have synBit := and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (segment.flags ▸ noSyn)
    have limit : c.recv.next.val < 2 ^ 62 := by
      simpa only [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] using env.next_lim
    obtain ⟨actual, lift, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq limit)
    rw [liftedStart] at lift
    obtain rfl := TcpLayerArrive.ok_inj lift
    have start : position + 0#u64 = ok textPosition := by
      simpa only [synBit, bne_self_eq_false, TcpLayerTopDataGeneralPredictedSpec.from_false] using textStart
    rw [TcpLayerArrive.add_ok _ _ _ start, show (0#u64).val = 0 by rfl, Nat.add_zero]
    exact positionValue
  obtain ⟨una, quiet, stillOpen, pending, marker, short, stillBacked, octets, cold, pointer, reports,
    host, finalAck, finalOwes, finalMask, counted⟩ :=
    advancing_ack_keeps_fin_after_inorder_text lwB lwE env establishedRow run
      (segment.flags ▸ noRst) stamp checks (segment.flags ▸ noSyn) (segment.flags ▸ hasAck)
      go liftAck advancing sent ring runs kept edge backing fresh liftedStart textStart inOrder newText
      finBit urgBit fit (Or.inr ⟨runBacks, found, finish, stops⟩)
  obtain ⟨queueOk, sync, buffer, early, urgent, needs, processed⟩ :=
    pending_fin_receive_of_row lwB lwE (bts := bts) env rowMatch history establishedRow establishedHistory
      segment data noSyn noFin noUrg verdict fresh kept room textLifted inOrder newText runs pending short
      octets cold pointer (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) sample
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  exact ⟨una, quiet, stillOpen,
    pending, marker, short, stillBacked, reports, host, finalAck, finalOwes, finalMask, counted, octets,
    recvOk_of_advancing_ack rb key net env segment verdict noRst noSyn hasAck liftAck advancing sent
      rx dispatched ce ceForward ceBack (fun h0 => (rowMatch.ecn_sync connected).2.2.1 h0 env.peer_syn) _ sample (sampleOk _) queueOk,
    sync, buffer, early, urgent, needs, processed⟩

#print axioms advancing_ack_receives_pending_fin

/-- An accepted advancing ACK that fills the gap to a retained FIN
produces a CLOSE-WAIT row and the receive decision for that row. -/
theorem advancing_ack_receives_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noRst : arv.segment.header.flags.rst = false)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - lifted c.recv.next.val sg.seq.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - lifted c.recv.next.val sg.seq.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val))
    (rx : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ceForward : ce = true → arv.ce = true)
    (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (sample : Option UInt32)
    (sampleOk : ∀ value, sample = some value →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
          (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
    final.ack_owed = true ∧ final.owes = true ∧
    final.timers.retransmit = afterAck.timers.retransmit ∧ final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample
    RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = true ∧
    (∀ (m : RecvMore) (rest : List (Entry Msg)),
      (∀ e ∈ rest, TcpLayerTopDataGeneralGoLog.BurstEntry e) →
      (∀ e ∈ rest, ∀ y m', e ≠ .received y m') →
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: rest)
      RcvSyncAt lwE final inc'.agreed inc'.proto ∧
      RecvBufAt lwB final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      RecvEarlyAt lwB lwE final inc'.agreed inc'.proto) := by
  open TcpLayerTopDataGeneralRx in
  have noMissing : rxMissing c arv.segment = false := by
    cases h : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h] at verdict
  open TcpLayerTopDataGeneralRx in
  have noPaws : rxPawsRej c arv.segment = false := by
    cases h : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, noMissing, h] at verdict
  open TcpLayerTopDataGeneralRx in
  have inWindow : rxInWin c arv.segment = true := by
    cases h : rxInWin c arv.segment
    · simp [rxVerd, noMissing, noPaws, h] at verdict
    · rfl
  have nextLimit : c.recv.next.val < 2 ^ 62 := by
    have bound := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at bound
    exact bound
  have receiveChecks :
      TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
    refine ⟨?_, ?_, ?_⟩
    · rw [missingStamp_eq c segment noRst]; exact noMissing
    · rw [pawsRejects_eq c segment]; exact noPaws
    · intro L W accepted _ length window acceptable _
      obtain ⟨W', computed, width⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [window] at computed
      obtain rfl := TcpLayerArrive.ok_inj computed
      rw [acceptable_eq c segment env.next_lo nextLimit env.wnd_le L W accepted length width acceptable]
      exact Or.inl inWindow
  have synFlag : (Flags.ofNat sg.flags.val).syn = false := segment.flags ▸ noSyn
  have finFlag : (Flags.ofNat sg.flags.val).fin = false := segment.flags ▸ noFin
  have noSynBit := and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) synFlag
  have noFinBit := and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) finFlag
  obtain ⟨position, positionRun, positionLifted⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq nextLimit)
  have noAdvance : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok position := by
    rw [noSynBit]
    change position + 0#u64 = ok position
    obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := position) (y := 0#u64) (by
        have zero : (0#u64).val = 0 := rfl
        rw [zero, Nat.add_zero]
        scalar_tac))
    have same : sum = position := UScalar.eq_of_val_eq (by simpa using value)
    simpa only [same] using run
  obtain ⟨una, noReply, closed, consumed, next, empty, edgeFrame, irs, ackOwed, owes,
    timer, clock, rtt, _, _, beforeFin, _, _, _, _, _, _, _, received, ringFrame⟩ :=
    advancing_ack_joins_retained_fin lwB lwE env establishedRow run
      (segment.flags ▸ noRst) receiveChecks.1 receiveChecks.2 synFlag
      (segment.flags ▸ hasAck) go liftAck advancing sent ring runs kept edge fresh positionRun
      noAdvance (positionLifted.symm ▸ inOrder) (positionLifted.symm ▸ newText)
      noFinBit fit (positionLifted.symm ▸ backed)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
    (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample
  have receiveProof := retained_fin_receive_of_row lwB lwE (bts := bts) env rowMatch establishedRow
    establishedHistory segment data noSyn noFin verdict fresh kept positionLifted runs consumed next
    received ringFrame empty edgeFrame irs (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) sample
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  obtain ⟨queueOk, sync, buffer, early⟩ := receiveProof
  refine ⟨una, noReply, closed, ackOwed, owes,
    timer, clock, rtt, ?_, queueOk, sync, buffer, early, ?_, ?_⟩
  · exact recvOk_of_advancing_ack rb key net env segment verdict noRst noSyn hasAck liftAck
      advancing sent rx dispatched ce ceForward ceBack (fun h0 => (rowMatch.ecn_sync connected).2.2.1 h0 env.peer_syn)
      [] sample sampleOk queueOk
  · obtain ⟨after, afterState, afterNext, _⟩ := sync
    have taken : x.taken = true := by
      have accepted : x.d.verdict = .accept := verdict
      unfold Rx.taken
      rw [accepted]
      rfl
    have lower : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
    have upper : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
    have span : c.recv_cold.early_fin.val + 1 - c.recv.next.val < 2147483648 := by
      have width := env.wnd_le
      omega
    rw [needsAck_of_receiveState _ _ _ env.rcv afterState, taken, Bool.true_and, env.rcv_next,
      afterNext, next, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    change TcpProtoSpec.Before.lt32 (UInt32.ofNat c.recv.next.val)
      (UInt32.ofNat (c.recv_cold.early_fin.val + 1)) = true
    have distance := ofNat32_sub_toNat (a := c.recv.next.val) (b := c.recv_cold.early_fin.val + 1)
      (by omega) (by omega)
    unfold TcpProtoSpec.Before.lt32
    rw [distance]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    omega
  · intro m rest burst noReceive
    exact TcpLayerTopDataGeneralGoTextRecv.rx_payload_procInc
      (c6 := final) (c' := final) burst noReceive rfl rfl rfl rfl sync buffer early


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

/-- A processed arrival with no new receive positions retains the queued FIN
and its backing data while RCV.NXT stays below every held position. The
arrival's queue holds the row's held positions and the FIN's. -/
theorem retained_fin_queue_without_new_positions {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c final : conn.Conn B E} {x : Rx}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : c.state = .Established)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (finalRecv : final.recv = c.recv) (finalBuffer : final.recv_buffer = c.recv_buffer)
    (finalEarly : final.early = c.early)
    (finalMarker : final.recv_cold.early_fin = c.recv_cold.early_fin)
    (accepted : x.taken = true) (noFin : x.seg.header.flags.fin = false)
    (noPositions : receivePositions inc.agreed inc.proto x = [])
    (nextRx : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (decision : ∀ y, y ∈ x.d.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val) :
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = false ∧
    RecvBufAt lwB c inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length := by
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro h; cases h
  obtain ⟨old, state, next, done, oldMarker, peerFin, _, remainder, inQueue⟩ :=
    rowMatch.rcv_sync connected notSynSent
  rw [env.rcv] at state
  obtain rfl := Option.some.inj state
  have pending : rs.finDone = false := done.trans fresh
  have marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [oldMarker fresh, keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [← oldMarker fresh, marker]
    rfl
  obtain ⟨backing, member, finish⟩ := rowMatch.kept_fin_backed connected markerPresent
  have markerAbove : c.recv.next.val < c.recv_cold.early_fin.val := by
    have above := rowMatch.early_above_next connected backing member
    have boardLength : (boardOf (lwE.view c.early.rows) c.early.len).length = c.early.len.val := by
      simp [boardOf, Nat.min_eq_left runs.len_le]
    obtain ⟨i, index, read⟩ := List.mem_iff_getElem.mp member
    have bound : i < c.early.len.val := by rwa [boardLength] at index
    have interval := (TcpLayerSackInv.runsInv_to_sliceRunsOk runs).bounds i bound
    have inside : backing.1 < backing.2 := by
      rw [← read]
      simpa [boardOf, List.getElem_take] using interval.2.1
    omega
  have nextEdge : c.recv.next.val ≤ c.recv.edge.val := Nat.le_of_lt (markerAbove.trans kept.2)
  have serialBack {i : Nat} (gt : c.recv.next.val < i) (edge : i < c.recv.edge.val) :
      le32 (UInt32.ofNat i) (UInt32.ofNat c.recv.next.val) = false :=
    le32_ofNat_false gt (by have := env.wnd_le; omega)
  have gap : rs.next ∉ rs.queued := by
    intro atNext
    rcases inQueue rs.next atNext with ⟨r, hr, i, start, ending, wire⟩ | fin
    · have above := rowMatch.early_above_next connected r hr
      have inside := runs.within r hr
      have backward := serialBack (i := i) (by omega) (by omega)
      rw [← wire, ← next] at backward
      simp [le32] at backward
    · rw [marker, Option.some.injEq, next] at fin
      have backward := serialBack markerAbove kept.2
      rw [fin] at backward
      simp [le32] at backward
  have finAhead : rs.fin.any (fun f => lt32 f rs.next) = false := by
    have backward := serialBack markerAbove kept.2
    rw [marker, next]
    apply Bool.eq_false_of_not_eq_true
    intro behind
    change lt32 (UInt32.ofNat c.recv_cold.early_fin.val) (UInt32.ofNat c.recv.next.val) = true at behind
    simp [le32, behind] at backward
  have queueHistory : ∀ before r after,
      inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
    intro before r after splitLog
    have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
      rw [splitLog, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
      apply TcpProtoSpec.SendStream.withPrefix_append_mem
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history
    have valid : RecvOk net (cfgOf secret) inc.agreed before r :=
      (events _ seen).2.2.2.2.2.2
    exact valid.2.2.2.2.2.1
  have eligible : ∀ y ∈ rs.queued, (le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = true := by
    intro y member
    obtain ⟨front, back⟩ := receiveState_queuedInOrder inc.agreed inc.proto queueHistory rs env.rcv y member
    rw [marker]
    exact (Bool.and_eq_true _ _).mpr ⟨front, back _ marker⟩
  have keepsQueue : ∀ y, y ∈ x.d.queued ↔ y ∈ rs.queued := by
    intro y
    rw [decision y, queued_iff_board_or_fin lwB lwE c inc.agreed inc.proto rs env.rcv pending
      inQueue (rowMatch.recv_early_bytes connected notSynSent) y, marker, Option.some.injEq]
    exact or_congr_right ⟨Eq.symm, Eq.symm⟩
  obtain ⟨queueOk, newState⟩ := receiveState_open_keeps_pending_fin inc.agreed inc.proto x rs
    env.rcv pending accepted noFin noPositions gap eligible finAhead keepsQueue
  have peerUnchanged : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
      peerFinSeq inc.agreed inc.proto := by
    simp [peerFinSeq, newState, env.rcv]
  obtain ⟨ackWindows, remaining⟩ := sentAcks_advance inc.agreed inc.proto x c.recv.next.val c.recv.next.val
    c.recv.edge.val env.peer_syn nextRx (Nat.le_refl _) nextEdge env.wnd_le remainder
  refine ⟨queueOk, ?_, ?_, ?_, recvBuf_without_new_positions lwB env.rcv newState keepsQueue
    noPositions (rowMatch.recv_buf_bytes connected notSynSent)⟩
  · refine ⟨{ rs with queued := x.d.queued }, newState, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [finalRecv]; exact next
    · rw [finalRecv]; exact done
    · simp only [keptPeerFin, finalRecv, finalMarker]
      simpa only [keptPeerFin] using oldMarker
    · rw [peerUnchanged, finalRecv]; exact peerFin
    · rw [finalRecv]; exact ackWindows
    · rw [finalRecv]; exact remaining
    · rw [finalEarly]
      exact fun y member => inQueue y ((keepsQueue y).mp member)
  · obtain ⟨octets, acceptedBytesEq⟩ := receiveBytes_unchanged_without_positions inc.agreed inc.proto
      x rs env.rcv newState keepsQueue noPositions
    unfold RecvEarlyAt
    rw [finalRecv, finalBuffer, finalEarly, octets, acceptedBytesEq]
    exact rowMatch.recv_early_bytes connected notSynSent
  · rw [needsAck_of_receiveState _ _ _ env.rcv newState, accepted, Bool.true_and,
      ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    try dsimp only
    have zero : (rs.next - rs.next).toNat = 0 := by
      change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
      simp
    rw [zero]
    decide

/-- An accepted pure advancing ACK leaves its backed FIN pending in both
the row returned by general arrival and the RFC receive state. -/
theorem advancing_empty_ack_keeps_retained_fin {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {wireNet : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {key : Std.Array U8 32#usize}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (established : c.state = .Established)
    (segment : SegRel sg arv.segment)
    (empty : arv.segment.data = [])
    (noRst : arv.segment.header.flags.rst = false)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of wireNet sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes wireNet
      sourcePort destPort ce now = ok (reply, final))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (pureAck : (sg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (atNext : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (sample : Option UInt32) :
    ∃ sacks sackLen marked afterAck,
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
    arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv_buffer = c.recv_buffer ∧
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c)
      (boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ++
        [UInt32.ofNat c.recv_cold.early_fin.val]) sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = false := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes wireNet sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  have connected : HasFourTuple c.state := by rw [established]; trivial
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
    rfl
  have backing := rowMatch.kept_fin_backed connected markerPresent
  obtain ⟨sacks, sackLen, marked, afterAck, native, go, _, _, _, _, _⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backing liftAck advancing sent run
  have noText : ¬ sg.text > 0#usize := by
    change ¬ 0 < sg.text.val
    rw [segment.text, empty]
    exact Nat.lt_irrefl 0
  obtain ⟨una, noReply, state, recv, buffer, early, marker⟩ :=
    advancing_ack_without_text lwB lwE env established native (segment.flags ▸ noRst) stamp checks
      (segment.flags ▸ noSyn) (segment.flags ▸ hasAck) go liftAck advancing sent pureAck atNext noText
  obtain ⟨accepted, noPositions⟩ := empty_accept_taken (now := c.now.val) (bts := bts)
    (ceHonored := ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c)
    (queue := boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]) (sample := sample)
    (a := inc.agreed) (p := inc.proto) verdict empty noSyn noFin
  obtain ⟨queueOk, sync, held, needs, -⟩ := retained_fin_queue_without_new_positions env rowMatch
    established history fresh kept runs recv buffer early marker accepted noFin noPositions rfl
    (fun y => by
      show y ∈ _ ++ [_] ↔ _
      rw [List.mem_append, List.mem_singleton])
  exact ⟨sacks, sackLen, marked, afterAck, native, go, una, noReply, state, buffer,
    queueOk, sync, held, needs⟩

#print axioms receive_from_completed_retained_fin
#print axioms text_open_fin_from_queue
#print axioms advancing_ack_joins_retained_fin

#print axioms retained_fin_receive_of_row
#print axioms advancing_ack_receives_retained_fin
#print axioms retained_fin_queue_without_new_positions
#print axioms advancing_empty_ack_keeps_retained_fin

#print axioms text_open_accept

end TcpLayerTopDataGeneralGoTextOpen
