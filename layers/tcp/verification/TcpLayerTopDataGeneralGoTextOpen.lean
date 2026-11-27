import TcpLayerTopDataGeneralGoTextSpec
import TcpLayerTopDataGeneralRxBridge
import TcpLayerTopDataProcText
import TcpLayerTopDataProcRfc
import TcpLayerTopCloseArriveTextSpec
import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopDataGeneralPredictedSpec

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
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOpen

theorem text_open_accept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnosyn : x.seg.header.flags.syn = false) (hnofin : x.seg.header.flags.fin = false)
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
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (by rw [← hseg.flags]; exact hnosyn)
  have hfin0' : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact hnofin)
  obtain ⟨c', hc', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c sg bytes hstate hfin0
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
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by have := hseg.text_le; omega
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := hrfin hfin0
  obtain ⟨hrcvd, hnxt_rcvd, hsig0, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c6.early.rows) c6.early.len with hb1
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c6.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 := queued_iff_board lwB lwE c a p rs hrs hqu hearly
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
    c.recv.next.val c6.recv.next.val c.recv.edge.val hverd hact hnosyn hnofin hpeer hest hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop'
    hb1_win hb1sub' hq
  have hoct := recvOctets_and_acceptedBytes_snoc_process_nofin a p x rs b0 b1 c.recv.irs.val
    c.recv.next.val c6.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    hverd hact hnosyn hnofin hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle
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
    refine ⟨_, hrs', rfl, by simp [hfin6, hfin0], fun _ => rfl, by simp [hpf', hfin6, hfin0],
      ?_, ?_, ?_⟩
    · rw [hedge6]; exact hs1
    · rw [hedge6]; exact hs2
    · intro y hy
      exact exists_of_mem_boardSeqs hy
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
  have positions := (receivePositions_open_nofin a p x c.recv.next.val c.recv.edge.val peer noSyn noFin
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
    verdict action noSyn noFin peer before oldNext pending marker modelNext boardBounds queued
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
      input.early = c.early ∧ input.recv_cold.early_fin = c.recv_cold.early_fin ∧ ColdMaskSound input ∧
      arrive.Conn.arrive_text iR iM eR eM input sg bytes = ok output ∧
      final.state = output.state ∧ final.recv = output.recv ∧ final.recv_buffer = output.recv_buffer ∧
      final.early = output.early ∧ final.recv_cold.early_fin = output.recv_cold.early_fin ∧
      (output.ack_owed = true → final.ack_owed = true) ∧
      (final.state ≠ .Closed → output.ack_owed = true → final.owes = true) ∧
      input.timers.retransmit = c2.timers.retransmit ∧ input.now = c2.now ∧ input.rtt = c2.rtt ∧
      final.timers.retransmit = output.timers.retransmit ∧ final.now = output.now ∧
      final.rtt = output.rtt := by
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
  obtain ⟨mask, _, _, _, _, _, _, _, _, _, una, _, _, _, recv, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, after⟩ :=
    inside ⟨lower, sent⟩
  have state : c2.state = .Established := by
    have notFinWait : c.state ≠ .FinWait1 := by rw [established]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [established]; intro h; cases h
    have notLastAck : c.state ≠ .LastAck := by rw [established]; intro h; cases h
    refine Eq.trans ?_ established
    by_cases finished : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = true
    · exact ((after.2 finished).2.2.2 notFinWait notClosing notLastAck).2.1
    · exact (after.1 (Bool.eq_false_iff.mpr finished)).2.1
  obtain ⟨step, post, ackRun, _, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sackLen ce
      reply final c run noRst stamp checks (Or.inl ⟨noSyn, rfl⟩) hasAck
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun)
  obtain ⟨noReply, _, input, output, textInput, finalTimer, finalNow, finalRtt, entered, finalState, _, finalRecv,
    finalRing, finalEarly, finalMarker, finalAck, finalOwes⟩ := tail rfl
  obtain ⟨inputTimer, inputNow, inputRtt, inputRecv, inputState, inputRing, inputRuns, inputMarker,
    inputMask⟩ :=
    entered (by rw [recv]; exact env.next_lim)
  have hr := inputRecv.trans recv
  obtain ⟨buffer, early⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM _ _
    sg sack sackLen go
  have hb := inputRing.trans buffer
  have he := inputRuns.trans early
  have hf := inputMarker.trans
    (TcpLayerArrive.arrive_ack_with_go_early_fin iR iM eR eM _ _ sg sack sackLen go)
  rw [ite_eq_left advancing] at una
  exact ⟨una, noReply, input, output, inputState.trans state, hr, hb, he, hf, inputMask mask,
    textInput, finalState, finalRecv, finalRing, finalEarly, finalMarker, finalAck, finalOwes,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt⟩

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
  obtain ⟨una, noReply, input, output, state, hr, hb, he, hf, mask, textInput, finalState,
    finalRecv, finalRing, finalEarly, _, ackFrame, owedFrame,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have keptInput : TcpLayerArrive.KeptFin input := by
    change input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val
    rw [hr, hf]
    exact kept
  obtain ⟨beforeFin, _, actual, arrived, _, _, _, _, _, consumed, next, received, sameRing,
    empty, finalEdge, finalIrs, closes⟩ :=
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
  have ack := (closes state).2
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
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, marker, _, text, finalState,
    finalRecv, finalRing, finalEarly, finalMarker, _, _, _, _, _, _, _, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have same := TcpLayerTopDataGeneralPredictedSpec.arrive_text_empty_eq iR iM eR eM input sg bytes
    state flags (by rw [recv]; exact position) empty
  have bounded : ¬ input.recv.next ≥ seq.LIMIT := by
    change ¬ seq.LIMIT.val ≤ input.recv.next.val
    rw [recv]
    exact Nat.not_le_of_gt env.next_lim
  rw [ite_eq_right bounded, text] at same
  obtain rfl := TcpLayerArrive.ok_inj same
  exact ⟨una, noReply, finalState.trans state, finalRecv.trans recv, finalRing.trans buffer,
    finalEarly.trans early, finalMarker.trans marker⟩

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
    ∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
      held.2 = c.recv_cold.early_fin.val := by
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, marker, mask, textRun, stateAfter,
    finalRecv, _, finalEarly, finalMarker, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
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
  obtain ⟨stillOpen, pending, held, preserved⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_keeps_pending_fin iR iM eR eM lwB lwE
      state mask (by rw [buffer]; exact ring) (by rw [early, recv, buffer]; exact runs)
      (by rw [recv]; exact fresh) keptInput (by rw [recv]; exact edge)
      (by rw [recv]; exact lifted) textLifted (by rw [recv]; exact inOrder)
      (by rw [recv]; exact newText) noFin noUrg fit textRun staysOpen
  obtain ⟨below, stillBacked⟩ := preserved backedInput
  refine ⟨una, noReply, stateAfter.trans stillOpen, by rw [finalRecv]; exact pending,
    finalMarker.trans (held.trans marker), ?_, ?_⟩
  · rw [finalRecv, ← marker]
    exact below
  · rw [finalEarly, ← marker]
    exact stillBacked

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
      ∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
        held.2 = c.recv_cold.early_fin.val := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes net sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  obtain ⟨sacks, sackLen, marked, afterAck, general, go, _, _, _, ceForward, ceBack⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backed liftAck advancing sent run
  obtain ⟨una, quiet, stillOpen, active, marker, below, held⟩ := advancing_ack_keeps_fin_after_inorder_text
    lwB lwE env established general noRst stamp checks noSyn hasAck go liftAck advancing sent
    ring runs kept edge backed fresh lifted textLifted inOrder newText noFin noUrg fit remains
  exact ⟨sacks, sackLen, marked, afterAck, general, go, una, quiet, stillOpen, ceForward, ceBack,
    active, marker, below, held⟩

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
        ∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
          held.2 = c.recv_cold.early_fin.val) ∨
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
      ceBack, fresh, marker, below, held⟩ := arrive_row_advancing_ack_keeps_pending_fin lwB lwE key
          env established ready endpoints arrival noRst stamp checks noSyn hasAck liftAck advancing sent
          ring runs kept edge ⟨run, member, endAt⟩ fresh lifted textLifted inOrder newText noFin noUrg fit (Or.inr gap)
    exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      Or.inl ⟨stillOpen, fresh, marker, below, held⟩⟩

#print axioms arrive_row_advancing_ack_backed_fin_cases

#print axioms advancing_ack_text_stage
#print axioms advancing_ack_without_text
#print axioms receive_from_completed_retained_fin
#print axioms text_open_fin_from_queue
#print axioms advancing_ack_joins_retained_fin

#print axioms text_open_accept

end TcpLayerTopDataGeneralGoTextOpen
