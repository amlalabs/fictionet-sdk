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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.KeptFinSplit
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.KeptTailWhole
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.ReceiveArrivalOpenFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.RecvOctetsAndAcceptedBytesSnocProcessFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoTextFin

section Queue

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ReceiveQueueOk` of an accepted segment without FIN** (see the module
comment): the decision queues the positions the row after `arrive_text` holds
(and the FIN it keeps, none). -/
theorem text_open_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hnofin : x.seg.header.flags.fin = false)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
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
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  -- The Rust run: no FIN kept.
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (by rw [← hseg.flags]; exact hnosyn)
  have hfin0' : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact hnofin)
  obtain ⟨c0, hc0, hpost, hnk0, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c sg bytes
    hstate hfin0 hsyn0 hfin0' hwf hruns hroom hle hedge hnot_at_next hbytes hnoKept
  have e0 : c' = c0 := TcpLayerArrive.ok_inj (hrun.symm.trans hc0)
  rw [e0] at hq
  have hk0 : keptPeerFin c0 = none := (keptPeerFin_none_iff c0).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
  rw [hk0] at hq
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hruns' := htake.runs
  have hcov := htake.covered
  have hstop := htake.first_gap
  have hb1sub := htake.retained
  dsimp only at hn_ge hn_le hruns' hcov hstop hb1sub
  -- The segment's place and length in the log's terms.
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by have := hseg.text_le; omega
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c0.early.rows) c0.early.len
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c0.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  have hcov' : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hcov
  have hstop' : ¬ (inBoard b0 c0.recv.next.val ∨
      (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c0.recv.next.val ∧
       c0.recv.next.val <
         min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val)) := by
    rw [hpos_eq, hlen_eq]; exact hstop
  have hb1sub' : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hb1sub
  have hq1 : x.d.queued = boardSeqs b1 := hq.trans (List.append_nil _)
  exact (receiveArrival_open_nofin a p x rs b0 b1 c.recv.next.val c0.recv.next.val
    c.recv.edge.val hverd hact hnosyn (Or.inl hnofin) hpeer (Bool.or_eq_true_iff.mpr (Or.inl hest)) hrs hrn hrfd' hrfin' hb0_win hq0
    hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq1).1

/-- **The receive side after a FIN taken in order** (case (A) of
`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`, and its twin on a row keeping a FIN at or
after this one, `TcpLayerTopCloseArriveFinTakeKept.arrive_text_fin_taken_kept`): from the row
`X` the text stage leaves, RCV.NXT at the FIN below the edge, `arrive_fin` gives `c'`. RCV.NXT
moves past the FIN, the FIN is done, the text before it is delivered
(`TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken`,
`recvOctets_and_acceptedBytes_snoc_process_fin_taken`; a FIN the log retains is at or after
this one, `receiveArrival`'s earliest FIN), and no run is held. -/
theorem text_fin_taken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' X : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hdirect : ¬ TcpLayerArrive.KeptFin c ∨
      lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv_cold.early_fin.val)
    (hXrun : arrive.Conn.arrive_fin iR iM eR eM X = ok c')
    (hXn : X.recv.next.val = lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hXlt : X.recv.next.val < c.recv.edge.val) (hXe : X.recv.edge = c.recv.edge)
    (hXf : X.recv.fin = false)
    (hXs : X.state = .Established ∨ X.state = .FinWait1 ∨ X.state = .FinWait2)
    (hc1f : c'.recv.fin = true) (hc1l : c'.early.len = 0#usize)
    (hXtf : TcpLayerTopCloseArriveFinTake.TextFrame c X)
    (hXbytes : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
      (lifted c.recv.next.val sg.seq.val) X.recv.next.val X.recv_buffer) :
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
  obtain ⟨hX_ge, hcovF, -, -, -, hXlen, hXold, hXnew⟩ := hXbytes
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  -- A FIN the row keeps is at or after this one (`hdirect`).
  have hrfin' : ∀ f, rs.fin = some f → ∃ k, f = UInt32.ofNat k ∧
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length ≤ k ∧
      k < c.recv.edge.val := by
    intro f hf
    rw [hrfin hfin0] at hf
    unfold keptPeerFin at hf
    split at hf
    · rename_i hk
      obtain ⟨-, hk1, hk2⟩ := hk
      refine ⟨c.recv_cold.early_fin.val, (Option.some.inj hf).symm, ?_, hk2⟩
      rw [hpos_eq, hlen_eq]
      rcases hdirect with h | h
      · exact (h ⟨hk1, hk2⟩).elim
      · exact h
    · cases hf
  obtain ⟨hrcvd, hnxt_rcvd, -, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y :=
    queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly
  -- The row after `arrive_fin`.
  have hn1 := (TcpLayerArrive.arrive_fin_next iR iM eR eM X c' hXrun).1
  change c'.recv.next.val = X.recv.next.val + (if X.recv.fin then 0 else 1) at hn1
  rw [hXf] at hn1
  simp only [Bool.false_eq_true, ↓reduceIte] at hn1
  obtain ⟨hbuf1, -, hedge1, hirs1⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
      hXs hXf (by omega) hXrun
  have hirsX : X.recv.irs = c.recv.irs := by
    unfold TcpLayerTopCloseArriveFinTake.TextFrame at hXtf
    rw [hXtf]
  have hedge' : c'.recv.edge = c.recv.edge := hedge1.trans hXe
  have hirs' : c'.recv.irs = c.recv.irs := hirs1.trans hirsX
  have hk : keptPeerFin c' = none :=
    (keptPeerFin_none_iff c').2 (fun ⟨h, _, _⟩ => by rw [hc1f] at h; cases h)
  have e1 : boardOf (lwE.view c'.early.rows) c'.early.len = [] := by
    rw [hc1l]; exact boardOf_zero
  have hq1 : x.d.queued = [] := by
    rw [hq, e1, hk]; rfl
  -- The FIN's place and the positions before it, in the log's terms.
  have hfin_lo : c.recv.next.val ≤
      lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
    rw [hpos_eq, hlen_eq, ← hXn]; exact hX_ge
  have hfin_hi : lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length <
      c.recv.edge.val := by
    rw [hpos_eq, hlen_eq, ← hXn]; exact hXlt
  have hcovX : ∀ q, c.recv.next.val ≤ q →
      q < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]
    intro q h1 h2
    exact hcovF q h1 (by rw [hXn]; exact h2)
  -- The log after the arrival.
  obtain ⟨-, hrs', hpf', hrcvd'⟩ := TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken
    a p x rs b0 c.recv.next.val c.recv.edge.val hverd hact hnosyn hfin hpeer hest hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hfin_lo hfin_hi
    (fun q h1 h2 => (hcovX q h1 h2).imp id (fun h => h.1)) hq1
  have hoct := TcpLayerTopDataProcRfcFin.recvOctets_and_acceptedBytes_snoc_process_fin_taken
    a p x rs b0 c.recv.irs.val c.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    hverd hact hnosyn hfin hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle
    hspan hdlen hsa1 hfin_lo hfin_hi hcovX hq1 hnxt_rcvd'
    (fun q hin => by
      obtain ⟨r, hr, h1, h2⟩ := hin
      exact hearly r hr q h1 h2)
  dsimp only at hoct
  rw [hpos_eq, hlen_eq, ← hXn] at hrs' hpf' hrcvd' hoct
  obtain ⟨hab_mono, hpo_old, hpo_new⟩ := hoct
  -- The octet the segment carries at stream position `q`, outside the old runs.
  have hseg_byte : ∀ q, ¬ inBoard b0 q →
      (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
        q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) →
      x.seg.data.getD (q - lifted c.recv.next.val sg.seq.val) 0 =
        UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val))
          0#u8).val := by
    intro q _ hacc
    exact hdata _ (by have := Nat.max_le.mp hacc.1; have := Nat.lt_min.mp hacc.2; omega)
  refine ⟨?_, ?_, ?_⟩
  · -- `rcv_sync`
    obtain ⟨hs1, hs2⟩ := sentAcks_advance a p x c.recv.next.val c'.recv.next.val
      c.recv.edge.val hpeer hnxt (by omega) (by omega) hspan
      (fun sa hsa w hw => hsa2 sa hsa w hw)
    refine ⟨_, hrs', (by rw [hn1]), (by rw [hc1f]), (fun h => by rw [hc1f] at h; cases h),
      (by simp [hpf', hc1f]), ?_, ?_, ?_⟩
    · rw [hedge']; exact hs1
    · rw [hedge']; exact hs2
    · intro y hy
      simp at hy
  · -- `recv_buf_bytes`
    refine ⟨by rw [hrcvd', hbuf1, hXlen]; omega, ?_, ?_, ?_⟩
    · rw [hc1f, hirs', hrcvd']
      simp only [↓reduceIte]
      omega
    · intro _ h
      rw [hc1f] at h
      cases h
    · intro k hk
      dsimp only
      rw [hbuf1] at hk ⊢
      by_cases hkl : k < c.recv_buffer.len.val
      · rw [hXold k hkl]
        obtain ⟨h1, h2⟩ := hbytes0 k hkl
        refine ⟨?_, hab_mono _ h2⟩
        rw [hpo_old (dl + k) (by omega)]
        exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j :=
          ⟨k - c.recv_buffer.len.val, by omega⟩
        have hj : j < X.recv.next.val - c.recv.next.val := by omega
        obtain ⟨h1, h2⟩ := hpo_new j hj
        have hidx : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        have hbyte := hXnew j hj
        rw [hbyte]
        rw [hidx] at h1 h2
        by_cases hin : inBoard b0 (c.recv.next.val + j)
        · simp only [hin, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        · simp only [hin, ↓reduceIte] at h1 h2 ⊢
          have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤
                c.recv.next.val + j ∧
              c.recv.next.val + j < min (lifted c.recv.next.val sg.seq.val + sg.text.val)
                c.recv.edge.val := by
            rcases hcovF (c.recv.next.val + j) (Nat.le_add_right _ _) (by omega) with h | h
            · exact absurd h hin
            · exact h
          rw [← hseg_byte _ hin hacc]
          exact ⟨h1, h2⟩
  · -- `recv_early_bytes`: no run is held.
    intro r hr
    rw [e1] at hr
    simp at hr

/-- **In-order text on a row keeping a FIN takes a FIN** (RFC 9293 section 3.10.7.4): on an
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN and keeps one at
`kf` beyond RCV.NXT, held at the end of a run, a FIN segment whose text reaches RCV.NXT with
new octets leaves a row that has taken a FIN: its own when it ends at or before `kf`
(`take_text_kept_fin_split`, `fin_here`, `arrive_fin`), else the kept one, reached when the
text is cut at `kf` and the held runs are joined (`take_text_reaches_backed_fin_with_bytes`). -/
theorem arrive_text_kept_inorder_taken (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hfin' : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (htext_le : sg.text.val ≤ 1073741824)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hkept : TcpLayerArrive.KeptFin c)
    (hbacked : ∃ r ∈ boardOf (lwE.view c.early.rows) c.early.len, r.2 = c.recv_cold.early_fin.val)
    (hlo : lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val)
    (hhi : c.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    c'.recv.fin = true := by
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  obtain ⟨rk, hrk, hrk2⟩ := hbacked
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv] at hlo hhi
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos hstate
    hsyn' hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf.1
    have h2 := hwf.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok] at hstages
  rw [hstages] at hrun
  obtain ⟨⟨Y, whole⟩, hts, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
  change (do
      let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM Y whole sg pos
      TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c' at htail
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have hst1 : c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2 := by
    rw [hs1]; exact hstate
  have htx : sg.text > 0#usize := by change 0 < sg.text.val; omega
  have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
  rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
  obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
  have hle_pos : pos.val ≤ c.recv.next.val := hlo
  have hfin0f : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
  have hbF : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h := (TcpLayerHas.has_eq sg.flags arrive.FIN).symm.trans
      (TcpLayerArrive.has_fin sg.flags)
    rw [TcpLayerArrive.ok_inj h]; exact hfin'
  have hkept1 : TcpLayerArrive.KeptFin c1 := by
    unfold TcpLayerArrive.KeptFin
    rw [hn1, he1, hk1]
    exact hkept
  have hne0 : ¬ c1.early.len = 0#usize := by
    intro h0
    rw [hearly1] at h0
    have : b0 = [] := by rw [hb0, h0]; exact boardOf_zero
    rw [this] at hrk
    cases hrk
  have hsplit := TcpLayerTopCloseArriveTextSpec.take_text_kept_fin_split iR iM eR eM lwB lwE c1 sg
    (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos rfl rfl hfin0f hbF
    (by rw [hb1]; exact hwf) (by rw [hearly1, hn1, he1]; exact hruns)
    (by rw [hb1, hn1, he1]; exact hroom) (by omega) (by omega) hbytes hkept1 hne0
    (by omega) (by omega)
  by_cases hwithin : pos.val + sg.text.val ≤ c1.recv_cold.early_fin.val
  · -- Its own FIN, at the end of the text below the kept one.
    obtain ⟨X, hX, hXn, hXe, hXf, hXs, -, -⟩ := hsplit.1 hwithin
    rw [hX] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
    rw [hk1] at hwithin
    exact (kept_tail_whole _ c' sg pos hfin'
      (by rw [hXs]; exact hst1) (by rw [hXf, hf1, hfin0]) (by rw [hXn, hXe]; omega)
      (by rw [hXe, he1v]; exact hedge) htail).1
  · -- Past the kept FIN: cut at it, the held runs joined, the kept FIN taken.
    have hpast : c1.recv_cold.early_fin.val < pos.val + sg.text.val := by omega
    rw [(hsplit.2 hpast).1] at htake
    have hroomE : min c1.recv.edge.val (c1.recv.next.val +
        ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)) =
        c1.recv.edge.val := by rw [hb1, hn1, he1]; omega
    have hrk' : rk ∈ boardOf (lwE.view c1.early.rows) c1.early.len := by
      rw [hearly1]; exact hrk
    have hrk2' : rk.2 = c1.recv_cold.early_fin.val := by rw [hk1]; exact hrk2
    have hrkw := hb0_win rk hrk
    obtain ⟨wh, beforeFin, afterFin, final, took, finish, atFin, bstate, -, -, ffin, fnext, -,
        -, fearly, bfin, -⟩ :=
      TcpLayerTopCloseArriveTextSpec.take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c1
        (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos c1.recv.next.val
        (by rw [hb1]; exact hwf) (by rw [hroomE, hearly1, hn1, he1]; exact hruns) hkept1
        (by omega) (by rw [hf1]; exact hfin0) (by omega) (by change _ < sg.text.val; omega)
        hfin0f hbytes ⟨rk, hrk', hrk2', by
          rw [hk1, hn1, hb1]
          have hft : (TcpLayerTopCloseArriveFinTake.finFree sg).text.val = sg.text.val := rfl
          rw [hft, he1v]
          have hk1v : c1.recv_cold.early_fin.val = c.recv_cold.early_fin.val := by rw [hk1]
          have hrk1 := apart_mem_lt hruns.apart hrk
          have hm : c.recv_cold.early_fin.val - c.recv.next.val ≤
              min (min (min (sg.text.val - (c.recv.next.val - pos.val))
                (c.recv.edge.val - c.recv.next.val))
                ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
                (c.recv_cold.early_fin.val - c.recv.next.val) :=
            Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨sub_le_text (by rw [← hk1v]; exact hpast) hle_pos,
              Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _⟩,
              Nat.le_trans (Nat.sub_le_sub_right (Nat.le_of_lt hkf2) _) hroom⟩,
              Nat.le_refl _⟩
          omega⟩
    rw [took] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
    have hbst : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
        beforeFin.state = .FinWait2 := by rw [bstate]; exact hst1
    have hafter := (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_storage hbst bfin
      (by rw [atFin, hk1]; omega) finish).2
    exact (kept_tail_done lwE _ c' sg pos _ hfin' hfit ffin
      (by rw [fearly]; exact hafter) (by rw [fnext, hk1]; omega) htail).1

end Queue

end TcpLayerTopDataGeneralGoTextFin

#print axioms TcpLayerTopDataGeneralGoTextFin.text_open_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.arrive_text_kept_inorder_taken
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_taken
