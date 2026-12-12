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
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.KeptTailWhole
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextOpenQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.ReceiveArrivalOpenFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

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

/-! ## The queue -/

/-- **`ReceiveQueueOk` of an accepted FIN segment** (see the module comment):
the decision queues the positions the row after `arrive_text` holds and the
FIN it keeps. -/
theorem text_fin_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hcms : ColdMaskSound c)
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
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  -- The receive result by FIN outcome.
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [hc1] at hq
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hrfin' : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  -- The FIN-free run `c0`.
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hruns' := htake.runs
  have hcov := htake.covered
  have hstop := htake.first_gap
  have hb1sub := htake.retained
  dsimp only at hn_ge hn_le hruns' hcov hstop hb1sub
  have hedge0 : c0.recv.edge = c.recv.edge := by rw [heq]
  have hfin0' : c0.recv.fin = c.recv.fin := by rw [heq]
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c0.early.rows) c0.early.len
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c0.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  -- The FIN not offered: the queue is the FIN-free run's.
  have hnoOff : (lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.next.val ∨
      c.recv.edge.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val) →
      FinNotOffered x c.recv.next.val c.recv.edge.val := by
    intro h
    unfold FinNotOffered
    rw [hpos_eq, hlen_eq]
    exact Or.inr h
  have viaNofin : FinNotOffered x c.recv.next.val c.recv.edge.val →
      x.d.queued = boardSeqs b1 → ReceiveQueueOk a p x := by
    intro hno hq1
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
    exact (receiveArrival_open_nofin a p x rs b0 b1 c.recv.next.val c0.recv.next.val
      c.recv.edge.val hverd hact hnosyn hno hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd
      hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq1).1
  -- The FIN offered and RCV.NXT of `c0` below it: the queue lies at or before the FIN.
  have viaOffered : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val →
      lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
      c0.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val →
      (∀ y ∈ x.d.queued, ∃ q, c0.recv.next.val ≤ q ∧
        q ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        (inBoard b0 q ∨ max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q) ∧
        y = UInt32.ofNat q) →
      ReceiveQueueOk a p x := by
    intro hlo hhi hlt hqq
    have hfin_lo : c.recv.next.val ≤
        lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
      rw [hpos_eq, hlen_eq]; exact hlo
    have hfin_hi : lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length <
        c.recv.edge.val := by
      rw [hpos_eq, hlen_eq]; exact hhi
    have hnxt'_lt : c0.recv.next.val <
        lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length := by
      rw [hpos_eq, hlen_eq]; exact hlt
    have hcov'' : ∀ q, c.recv.next.val ≤ q → q < c0.recv.next.val →
        inBoard b0 q ∨
          (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
           q < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) := by
      rw [hpos_eq, hlen_eq]
      intro q h1 h2
      exact (hcov q h1 h2).imp id (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.min_le_left _ _)⟩)
    have hstop'' : ¬ (inBoard b0 c0.recv.next.val ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c0.recv.next.val ∧
         c0.recv.next.val < lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)) := by
      rw [hpos_eq, hlen_eq]
      rintro (h | ⟨h1, h2⟩)
      · exact hstop (Or.inl h)
      · exact hstop (Or.inr ⟨h1, Nat.lt_min.mpr ⟨h2, Nat.lt_trans h2 hhi⟩⟩)
    have hqq' : ∀ y ∈ x.d.queued, ∃ q, c0.recv.next.val ≤ q ∧
        q ≤ lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length ∧
        (inBoard b0 q ∨ max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q) ∧
        y = UInt32.ofNat q := by
      rw [hpos_eq, hlen_eq]; exact hqq
    exact TcpLayerTopDataProcRfcFin.receiveQueueOk_open_fin_offered a p x rs b0 c.recv.next.val
      c0.recv.next.val c.recv.edge.val hverd hact hnosyn hfin hpeer hest hrs hrn hrfd' hrfin'
      hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hfin_lo hfin_hi hn_ge hnxt'_lt hcov''
      hstop'' hqq'
  -- The cases of the FIN tail.
  rcases hcases with ⟨_X, -, -, -, -, -, -, hfinT, hlen0, -⟩ | ⟨hc0n, hc0e, hc1B⟩ |
    ⟨-, hNew, _ao, -, ⟨hc1A, hreason⟩ |
      ⟨hlo, hhi, index, run, hidx, hget, hend, hbefore, ⟨-, fin, tbl, n, hfv, hn, hview, hc1K⟩ |
        ⟨-, _mask, -, hc1D⟩⟩⟩
  · -- (A) the FIN taken in order: nothing queued.
    have hk : keptPeerFin c1 = none :=
      (keptPeerFin_none_iff c1).2 (fun ⟨h, _, _⟩ => by rw [hfinT] at h; cases h)
    have e1 : boardOf (lwE.view c1.early.rows) c1.early.len = [] := by
      rw [hlen0]; exact boardOf_zero
    have hqnil : x.d.queued = [] := by
      rw [hq, e1, hk]; rfl
    unfold ReceiveQueueOk
    rw [hqnil]
    cases receiveArrival a p (receiveState a p) x with
    | none => exact rfl
    | some _ => intro y hy; cases hy
  · -- (B) the text whole at the receive edge: the FIN at the edge, not offered.
    have hk : keptPeerFin c1 = none := by
      rw [hc1B]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    apply viaNofin (hnoOff (Or.inr (Nat.le_of_eq (hc0e.symm.trans hc0n))))
    rw [hq, hk, hc1B]
    exact List.append_nil _
  · -- (C), the row the FIN-free one up to its ACK bit.
    have hk : keptPeerFin c1 = none := by
      rw [hc1A]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs b1 := by
      rw [hq, hk, hc1A]
      exact List.append_nil _
    by_cases hoff : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val
    · -- Offered and not kept: every held run ends below the FIN.
      have hlt := hNew hoff.1 hoff.2
      apply viaOffered hoff.1 hoff.2 hlt
      intro y hy
      rw [hq1] at hy
      obtain ⟨q, h1, -, hinb, rfl⟩ := mem_boardSeqs_exists hb1_win hy
      have hqfp : q < lifted c.recv.next.val sg.seq.val + sg.text.val := by
        rcases hreason with h | h | h
        · exact absurd h (Nat.not_le.mpr hlt)
        · exact absurd h (Nat.not_le.mpr hoff.2)
        · exact inBoard_below h hinb
      exact ⟨q, h1, Nat.le_of_lt hqfp, (hb1sub q hinb).imp id (fun h => h.1), rfl⟩
    · exact viaNofin (hnoOff (not_offered hoff)) hq1
  · -- (C), the FIN kept at the run reaching it, cut there.
    have hcond : c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧
        fin.val < c0.recv.edge.val :=
      ⟨by rw [hfin0', hfin0], by rw [hfv]; exact Nat.le_of_lt hlo, by rw [hedge0, hfv]; exact hhi⟩
    have hk : keptPeerFin c1 =
        some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) := by
      rw [hc1K]
      show (if c0.recv.fin = false ∧ c0.recv.next.val ≤ fin.val ∧ fin.val < c0.recv.edge.val then
        some (UInt32.ofNat fin.val) else none) = _
      rw [ite_eq_left hcond, hfv]
    rw [hk, hc1K] at hq
    apply viaOffered (Nat.le_trans hn_ge (Nat.le_of_lt hlo)) hhi hlo
    intro y hy
    rw [hq] at hy
    rcases List.mem_append.mp hy with hyb | hyf
    · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
      obtain ⟨hin1, hqfp⟩ := inBoard_cut (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hruns'.len_le hget hfv hview hend hbefore hn hinb
      have hin1' := hin1
      obtain ⟨r, hr, h1, -⟩ := hin1'
      have hw := hb1_win r hr
      exact ⟨q, Nat.le_trans hw.1 h1, Nat.le_of_lt hqfp, (hb1sub q hin1).imp id (fun h => h.1), rfl⟩
    · have hyv : y = UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val) :=
        List.mem_singleton.mp hyf
      refine ⟨lifted c.recv.next.val sg.seq.val + sg.text.val, Nat.le_of_lt hlo, Nat.le_refl _,
        Or.inr ?_, hyv⟩
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hn_ge (Nat.le_of_lt hlo)⟩
  · -- (C), the runs from the one reaching the FIN dropped, no FIN kept.
    have hk : keptPeerFin c1 = none := by rw [hc1D]; exact keptPeerFin_fresh _ rfl
    rw [hk, hc1D] at hq
    apply viaOffered (Nat.le_trans hn_ge (Nat.le_of_lt hlo)) hhi hlo
    intro y hy
    rw [hq] at hy
    rcases List.mem_append.mp hy with hyb | hyn
    · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
      obtain ⟨hin1, hqfp⟩ := inBoard_prefix (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hbefore hinb
      have hin1' := hin1
      obtain ⟨r, hr, h1, -⟩ := hin1'
      have hw := hb1_win r hr
      exact ⟨q, Nat.le_trans hw.1 h1, Nat.le_of_lt hqfp, (hb1sub q hin1).imp id (fun h => h.1), rfl⟩
    · simp at hyn

/-- **The receive side of an accepted FIN segment** (the FIN analogue of
`TcpLayerTopDataGeneralGoTextOpen.text_open_accept`): on a row in
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that has not taken the peer's FIN and
keeps none, an acceptable segment without SYN, with FIN, processed, runs
`arrive_text` from `c` to `c'`. Given the receive-side clauses of `c` against
the log `p`, the decision meets `ReceiveQueueOk` (`text_fin_queue`) and `c'`
meets them against `p ++ [.received x]`, by the cases of
`arrive_text_fin_board`:

* (A) the FIN taken in order (RFC 9293 section 3.10.7.4, eighth check):
  RCV.NXT past the FIN, the FIN done, the text before it delivered
  (`TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken`,
  `recvOctets_and_acceptedBytes_snoc_process_fin_taken`), no run held;
* (B), and (C) with the FIN's place outside the window: the FIN not offered,
  the row the FIN-free run's up to its ACK bit (`text_open_accept`);
* (C) with the FIN offered and not reached: `text_fin_held`. -/
theorem text_fin_accept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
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
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hrq := text_fin_queue lwB lwE hstate hfin0 hseg hbytes hnosyn hfin hverd hact hnxt hwnd hq
    hpeer hest hcms hwf hruns hroom hnext_lo hle hspan hedge hnot_at_next hrcv hearly hnoKept hrun
  refine ⟨hrq, ?_⟩
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  -- The receive result by FIN outcome.
  obtain ⟨c0, c1, hrun0, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  -- The FIN-free run `c0`.
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  dsimp only at hn_ge
  -- The FIN not offered: the row is the FIN-free run's up to its ACK bit.
  have hnoOff : (lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.next.val ∨
      c.recv.edge.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val) →
      FinNotOffered x c.recv.next.val c.recv.edge.val := by
    intro h
    unfold FinNotOffered
    rw [hpos_eq, hlen_eq]
    exact Or.inr h
  have viaFree : ∀ ao : Bool, c' = { c0 with incarnation.ack_owed := ao } →
      FinNotOffered x c.recv.next.val c.recv.edge.val →
      RcvSyncAt lwE c' a (p ++ [.received x]) ∧
      RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
      RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
    intro ao hc1 hno
    have hk : keptPeerFin c' = none := by
      rw [hc1]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) := by
      rw [hq, hk, hc1]
      exact List.append_nil _
    obtain ⟨-, hrcv0, hbuf0, hearly0, -⟩ :=
      TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c) (c6 := c0)
        (sg := TcpLayerTopCloseArriveFinTake.finFree sg) (sl := sg) (x := x) hstate hfin0 hseg
        rfl rfl
        (and_zero_of_flag (TcpLayerArrive.has_syn _)
          (by rw [TcpLayerTopCloseArriveFinTake.finFree_syn, ← hfl]; exact hnosyn))
        (and_zero_of_flag (TcpLayerArrive.has_fin _) (TcpLayerTopCloseArriveFinTake.finFree_fin sg))
        hbytes hdata hnosyn hno hverd hact hnxt hwnd hq1 hpeer hest hwf hruns hroom hnext_lo hle
        hspan hedge hnot_at_next hrcv hbuf hearly hnoKept hrun0
    rw [hc1]
    exact ⟨hrcv0, hbuf0, hearly0⟩
  rcases hcases with ⟨X, hXrun, hXn, hXlt, hXe, hXf, hXs, hc1f, hc1l, hXtf, hXbytes, -, -⟩ |
    ⟨hc0n, hc0e, hc1B⟩ | ⟨-, hNew, hheld⟩
  · -- (A) the FIN taken in order.
    exact text_fin_taken lwB lwE hfin0 hseg hdata hnosyn hfin hverd hact hnxt hwnd hq hpeer hest
      hruns hnext_lo hle hspan hedge hrcv hbuf hearly (Or.inl hnoKept) hXrun hXn hXlt hXe hXf
      (by rw [hXs]; exact hstate) hc1f hc1l hXtf hXbytes
  · -- (B) the text whole at the receive edge: the FIN at the edge, not offered.
    exact viaFree true hc1B (hnoOff (Or.inr (Nat.le_of_eq (hc0e.symm.trans hc0n))))
  · -- (C) the FIN not in order.
    by_cases hoff : c.recv.next.val ≤ lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val
    · exact text_fin_held lwB lwE hfin0 hseg hdata hnosyn hfin hverd hact hnxt hwnd
        hq hpeer hest hruns hnext_lo hle hspan hrcv hbuf
        hearly hnoKept hpost0 hnk0 hoff.1 hoff.2 (hNew hoff.1 hoff.2) hheld
    · obtain ⟨ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩ := hheld
      · exact viaFree ao hc1A (hnoOff (by omega))
      · exfalso
        omega

end Queue

end TcpLayerTopDataGeneralGoTextFin

#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_accept
