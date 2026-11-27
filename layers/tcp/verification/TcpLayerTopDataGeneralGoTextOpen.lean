import TcpLayerTopDataGeneralGoTextSpec
import TcpLayerTopDataGeneralRxBridge
import TcpLayerTopDataProcText
import TcpLayerTopDataProcRfc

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

#print axioms text_open_accept

end TcpLayerTopDataGeneralGoTextOpen
