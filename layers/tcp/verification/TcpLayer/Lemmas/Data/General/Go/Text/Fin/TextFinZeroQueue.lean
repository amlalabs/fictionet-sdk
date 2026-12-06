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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.KeptFinSplit
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.KeptTailWhole
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Stay.RecvOctetsSnocUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.RecvOctetsAndAcceptedBytesSnocProcessFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveStateQueuedInOrder
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec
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

/-- **`ReceiveQueueOk` of a FIN segment let through by the zero-window
allowance** (see the module comment): nothing is queued, nothing taken. -/
theorem text_fin_zero_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict ≠ .accept)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [hc1] at hq
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  have hruns' := htake.runs
  dsimp only at hn_ge hruns'
  -- The FIN-free run holds nothing: its window is empty.
  have hb1_nil : boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨r, hr, q, h1, h2, -⟩ := exists_of_mem_boardSeqs hy
    have hw : c0.recv.next.val ≤ r.1 ∧ r.2 ≤ c.recv.edge.val := hruns'.within r hr
    omega
  have hqnil : x.d.queued = [] := by
    rcases hcases with ⟨_X, -, -, -, -, -, -, hfinT, hlen0, -⟩ | ⟨-, -, hc1B⟩ |
      ⟨-, -, _ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
    · -- (A) the FIN taken: no run held, no FIN kept.
      have hk : keptPeerFin c1 = none :=
        (keptPeerFin_none_iff c1).2 (fun ⟨h, _, _⟩ => by rw [hfinT] at h; cases h)
      have e1 : boardOf (lwE.view c1.early.rows) c1.early.len = [] := by
        rw [hlen0]; exact boardOf_zero
      rw [hq, e1, hk]; rfl
    · -- (B) the FIN-free row up to its ACK bit.
      have hk : keptPeerFin c1 = none := by
        rw [hc1B]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
      rw [hq, hk, hc1B]
      exact (List.append_nil _).trans hb1_nil
    · -- (C) the FIN-free row up to its ACK bit.
      have hk : keptPeerFin c1 = none := by
        rw [hc1A]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
      rw [hq, hk, hc1A]
      exact (List.append_nil _).trans hb1_nil
    · -- (C) a FIN kept strictly inside an empty window: impossible.
      exfalso
      omega
  -- The receive state before holds nothing either.
  obtain ⟨rs, hrs, -, -, hrfin, -, -, -, hqu⟩ := hrcv
  have modelMarker : rs.fin = none := (hrfin hfin0).trans
    ((keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩))
  have hrs_nil : rs.queued = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    rcases hqu y hy with ⟨r, hr, q, h1, h2, -⟩ | finish
    · have := hruns.within r hr
      omega
    · rw [modelMarker] at finish
      cases finish
  have htk : x.taken = false := by
    unfold Rx.taken
    rw [beq_false_of_ne hverd]; rfl
  exact TcpLayerTopDataGeneralGoTextStay.receiveQueueOk_untaken a p x rs htk hrs
    (hqnil.trans hrs_nil.symm)

/-- **The receive side of a FIN segment the zero-window allowance lets
through** (not acceptable, RCV.WND = 0): the FIN is never taken or kept below
an empty edge, so the row is the FIN-free run's up to its ACK bit, and the
FIN-free zero-window step gives the receive-side clauses
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`). -/
theorem text_fin_zero (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnosyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = true)
    (hverd : x.d.verdict ≠ .accept)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hpeer : (peerSyn p).isSome = true)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    RcvSyncAt lwE c' a (p ++ [.received x]) ∧
    RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨c0, c1, -, hpost0, ⟨hnk0, -⟩, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 (by rw [← hfl]; exact hfin) (by rw [← hfl]; exact hnosyn) hcms hwf hruns hroom hle
      hedge hnot_at_next hbytes (Nat.lt_of_le_of_lt hseg.text_le (by decide)) hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  dsimp only at hn_ge
  have viaFree : ∀ ao : Bool, c' = { c0 with incarnation.ack_owed := ao } →
      RcvSyncAt lwE c' a (p ++ [.received x]) ∧
      RecvBufAt lwB c' a (p ++ [.received x]) dl ∧
      RecvEarlyAt lwB lwE c' a (p ++ [.received x]) := by
    intro ao hc1
    have hk : keptPeerFin c' = none := by
      rw [hc1]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
    have hq1 : x.d.queued = boardSeqs (boardOf (lwE.view c0.early.rows) c0.early.len) := by
      rw [hq, hk, hc1]
      exact List.append_nil _
    obtain ⟨-, hrcv0, hbuf0, hearly0⟩ :=
      TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE hpost0 hfin0 hverd hnxt hq1
        hpeer hruns hzero hrcv hbuf
    rw [hc1]
    exact ⟨hrcv0, hbuf0, hearly0⟩
  rcases hcases with ⟨X, -, -, hXlt, -, -, -, -, -, -, hXbytes, -, -⟩ | ⟨-, -, hc1B⟩ |
    ⟨-, -, ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
  · -- (A) the FIN taken below an empty edge: impossible.
    exfalso
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
    have := hXbytes.1
    omega
  · exact viaFree true hc1B
  · exact viaFree ao hc1A
  · -- (C) a FIN kept strictly inside an empty window: impossible.
    exfalso
    omega

/-- **A FIN the zero-window allowance lets through stays untaken** (RCV.WND = 0): the window
`[RCV.NXT, RCV.EDGE)` is empty, so the FIN is neither taken in order nor kept
(`arrive_text_fin_board`, arms (A) and (C) with the FIN kept are impossible). -/
theorem fin_zero_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (htext : sg.text.val < 2 ^ 62)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hcms : ColdMaskSound c)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    c'.recv.fin = false := by
  obtain ⟨c0, c1, -, hpost0, -, hrun1, hcases⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c sg bytes hstate
      hfin0 hfin hsyn hcms hwf hruns hroom hle hedge hnot_at_next hbytes htext hnoKept
  have hc1 : c' = c1 := TcpLayerArrive.ok_inj (hrun.symm.trans hrun1)
  rw [← hc1] at hcases
  have hpost := hpost0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq0, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TcpLayerTopCloseArriveFinTake.finFree] at htake
  have hn_ge := htake.next_lower
  dsimp only at hn_ge
  have fin0 : c0.recv.fin = false := by rw [heq0]; exact hfin0
  rcases hcases with ⟨X, -, -, hXlt, -, -, -, -, -, -, hXbytes, -, -⟩ | ⟨-, -, hc1B⟩ |
    ⟨-, -, ao, -, ⟨hc1A, -⟩ | ⟨hlo, hhi, -⟩⟩
  · exfalso
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hXbytes
    have := hXbytes.1
    omega
  · rw [hc1B]; exact fin0
  · rw [hc1A]; exact fin0
  · exfalso
    omega

/-- **`ReceiveQueueOk` of an accepted FIN segment on a row keeping the peer's
FIN** (`KeptFin`: a FIN at `kf`, RCV.NXT ≤ `kf` < RCV.EDGE, held at the end
of a run, `hbacked`), from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: the decision
queuing the positions the row after `arrive_text` holds and the FIN it keeps
meets `ReceiveQueueOk` (RFC 9293 section 3.10.7.4). The Rust run, by case:

* text in order up to RCV.NXT: the FIN taken, at the segment's end
  (`take_text_kept_fin_split`, `fin_here`) or at `kf` when the text passes it
  (cut at `kf`, the held runs joined, `take_text_reaches_backed_fin_with_bytes`);
  a bare FIN or old text ending at RCV.NXT is taken too; nothing is queued;
* otherwise RCV.NXT stays: text ahead held below `kf` (`hold_early` under
  `fin_room`), then `hold_fin` at the segment's FIN (`kept_hold_fin_step`):
  the queue lies past RCV.NXT, at or before `kf`, held, the kept FIN or
  brought, and at or before the segment's FIN once that FIN is kept below
  `kf` (`TcpLayerTopDataProcRfcFin.receiveQueueOk_kept_fin_untaken`).

The held positions lie below `kf`: the log's queue is ordered up to its FIN
(`receiveState_queuedInOrder`, from `hvalid`) and `kf` ends a run. -/
theorem text_kept_fin_queue (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hvalid : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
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
    (hkept : TcpLayerArrive.KeptFin c)
    (hbacked : ∃ r ∈ boardOf (lwE.view c.early.rows) c.early.len, r.2 = c.recv_cold.early_fin.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c') :
    ReceiveQueueOk a p x := by
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by
    rw [hlen_eq]; exact Nat.le_trans hseg.text_le (by decide)
  have htext_le : sg.text.val ≤ 1073741824 := Nat.le_trans hseg.text_le (by decide)
  have hfin' : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hnosyn
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, -, hsa1, -, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hrfin' : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [hrfin hfin0]
    unfold keptPeerFin
    rw [ite_eq_left ⟨hfin0, hkf1, hkf2⟩]
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y :=
    queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly
  obtain ⟨rk, hrk, hrk2⟩ := hbacked
  have hn_kf : c.recv.next.val < c.recv_cold.early_fin.val := by
    have hw := hb0_win rk hrk
    have := apart_mem_lt hruns.apart hrk
    omega
  -- Held positions lie past RCV.NXT and below the kept FIN.
  have hb0_kf : ∀ q, inBoard b0 q → c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val := by
    intro q hin
    obtain ⟨r, hr, h1, h2⟩ := hin
    have hw := hb0_win r hr
    have hqn : q ≠ c.recv.next.val := by
      intro he
      exact hnot_at_next (he ▸ ⟨r, hr, h1, h2⟩)
    have hmem : UInt32.ofNat q ∈ rs.queued :=
      (hq0 _).mpr (Or.inl ((mem_boardSeqs_iff hb0_win (by omega) (by omega) (by omega)).mpr
        ⟨r, hr, h1, h2⟩))
    have hord := (TcpLayerTopDataProcRfc.receiveState_queuedInOrder a p hvalid rs hrs _ hmem).2 _
      hrfin'
    have hne : q ≠ c.recv_cold.early_fin.val := by
      intro he
      have hk := TcpLayerTopDataRunsMem.run_end_not_inBoard hruns.apart hrk
      rw [hrk2, ← he] at hk
      exact hk ⟨r, hr, h1, h2⟩
    refine ⟨by omega, ?_⟩
    by_contra hge
    have hf := TcpLayerTopDataProcPos.le32_ofNat_false (a := q) (b := c.recv_cold.early_fin.val)
      (by omega) (by omega)
    rw [hf] at hord
    cases hord
  -- The Rust run in stages.
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  have hlift : lifted c.recv.next.val x.seg.header.seq.toNat = pos.val := by rw [hpos_eq, hposv]
  -- Nothing queued once the FIN is taken.
  have viaTaken : c'.recv.fin = true ∧ c'.early.len = 0#usize → ReceiveQueueOk a p x := by
    rintro ⟨hf, hl⟩
    have hk : keptPeerFin c' = none :=
      (keptPeerFin_none_iff c').2 (fun ⟨h, _, _⟩ => by rw [hf] at h; cases h)
    have e1 : boardOf (lwE.view c'.early.rows) c'.early.len = [] := by
      rw [hl]; exact boardOf_zero
    have hqnil : x.d.queued = [] := by
      rw [hq, e1, hk]; rfl
    unfold ReceiveQueueOk
    rw [hqnil]
    cases receiveArrival a p (receiveState a p) x with
    | none => exact rfl
    | some _ => intro y hy; cases hy
  -- RCV.NXT stays: the decision's queue as the spec reads it.
  have viaHold : ∀ R : conn.Conn B E,
      R.recv.next = c.recv.next → R.recv.edge = c.recv.edge → R.recv.fin = false →
      (R.recv_cold.early_fin = c.recv_cold.early_fin ∨ R.recv_cold.early_fin = seq.FAR) →
      R.early.len.val ≤ (lwE.view R.early.rows).length →
      (∀ q, inBoard (boardOf (lwE.view R.early.rows) R.early.len) q →
        c.recv.next.val < q ∧ q < c.recv_cold.early_fin.val ∧
        (inBoard b0 q ∨ (pos.val ≤ q ∧ q < pos.val + sg.text.val ∧ q < c.recv.edge.val))) →
      (c.recv.next.val < pos.val ∨ pos.val + sg.text.val < c.recv.next.val) →
      (do
        let c3 ← TcpLayerTopCloseArriveFinTake.finStep iR iM eR eM R false sg pos
        TcpLayerTopCloseArriveFinTake.limitStep iR iM eR eM c3) = ok c' →
      ReceiveQueueOk a p x := by
    intro R hRn hRe hRf hRk hRlen hRb hgap hR
    obtain ⟨c3, hc3, hl3⟩ := TcpLayerArrive.bind_ok_inv hR
    obtain ⟨h3n, h3b, h3k, h3cut⟩ := kept_hold_fin_step lwE c R c3 sg pos _ hfin' hfit
      hRn hRe hRf hRk hRlen hkf2 hedge hRb hc3
    rw [TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM c3
      (by rw [h3n]; omega)] at hl3
    have e3 : c3 = c' := TcpLayerArrive.ok_inj hl3
    rw [e3] at h3b h3k h3cut
    apply TcpLayerTopDataProcRfcFin.receiveQueueOk_kept_fin_untaken a p x rs b0 c.recv.next.val
      c.recv.edge.val c.recv_cold.early_fin.val hverd hact hnosyn hfin hpeer hrs hrn hrfd' hrfin'
      hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_kf hkf2 hnot_at_next
    · rw [hlift, hlen_eq]; exact hgap
    · rw [hlift, hlen_eq]
      intro y hy
      rw [hq] at hy
      rcases List.mem_append.mp hy with hyb | hyf
      · obtain ⟨q, hinb, rfl⟩ := mem_boardSeqs_inBoard hyb
        obtain ⟨h1, h2, hs⟩ := h3b q hinb
        refine ⟨q, rfl, h1, Nat.le_of_lt h2, ?_, fun ha hb _ => Nat.le_of_lt (h3cut ha hb q hinb)⟩
        rcases hs with hs | ⟨s1, s2, s3⟩
        · exact Or.inl hs
        · exact Or.inr (Or.inr ⟨s1, Nat.le_of_lt s2, s3⟩)
      · obtain ⟨f, hkf, hyf'⟩ : ∃ f, keptPeerFin c' = some f ∧ y = f := by
          cases hk : keptPeerFin c' with
          | none => rw [hk] at hyf; cases hyf
          | some f => rw [hk] at hyf; exact ⟨f, rfl, List.mem_singleton.mp hyf⟩
        rw [hyf']
        rcases h3k f hkf with rfl | ⟨rfl, hlo, hhi⟩
        · refine ⟨c.recv_cold.early_fin.val, rfl, hn_kf, Nat.le_refl _, Or.inr (Or.inl rfl), ?_⟩
          intro ha hb hmem
          exfalso
          rw [hq] at hmem
          rcases List.mem_append.mp hmem with hmb | hmf
          · obtain ⟨q, hinb, heq⟩ := mem_boardSeqs_inBoard hmb
            have hq1 := (h3b q hinb).1
            have hq2 := h3cut ha hb q hinb
            have hmod : (pos.val + sg.text.val) % 4294967296 = q % 4294967296 := by
              have := congrArg UInt32.toNat heq; simpa [TcpLayerArrive.ofNat32] using this
            omega
          · rw [hkf] at hmf
            have heq := List.mem_singleton.mp hmf
            have hmod : (pos.val + sg.text.val) % 4294967296 =
                c.recv_cold.early_fin.val % 4294967296 := by
              have := congrArg UInt32.toNat heq; simpa [TcpLayerArrive.ofNat32] using this
            omega
        · exact ⟨pos.val + sg.text.val, rfl, hlo, Nat.le_of_lt hhi,
            Or.inr (Or.inr ⟨Nat.le_add_right _ _, Nat.le_refl _, by omega⟩), fun _ _ _ => Nat.le_refl _⟩
  -- Stages.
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
  -- The row the URG step leaves, up to its ACK bit, before `hold_fin`.
  have viaC1 : ∀ v : Bool,
      (c.recv.next.val < pos.val ∨ pos.val + sg.text.val < c.recv.next.val) →
      Y = { c1 with incarnation.ack_owed := v } → whole = false → ReceiveQueueOk a p x := by
    intro v hgap hY hw
    subst hY hw
    refine viaHold { c1 with incarnation.ack_owed := v } (by change c1.recv.next = _; exact hn1)
      (by change c1.recv.edge = _; exact he1) (by change c1.recv.fin = false; rw [hf1, hfin0])
      (Or.inl (by change c1.recv_cold.early_fin = _; exact hk1))
      (by change c1.early.len.val ≤ (lwE.view c1.early.rows).length; rw [hearly1]; exact hruns.len_le)
      ?_ hgap htail
    intro q hqin
    change inBoard (boardOf (lwE.view c1.early.rows) c1.early.len) q at hqin
    rw [hearly1] at hqin
    exact ⟨(hb0_kf q hqin).1, (hb0_kf q hqin).2, Or.inl hqin⟩
  by_cases htx : sg.text > 0#usize
  · have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
    rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
    obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
    by_cases hgt : pos > c1.recv.next
    · -- Ahead of RCV.NXT: held below the kept FIN.
      have hgtv : c.recv.next.val < pos.val := by rw [← hn1v]; exact hgt
      have hedge_u64 : c1.recv.edge.val ≤ U64.max := by
        have := c1.recv.edge.hBounds
        rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
      obtain ⟨c2, hc2, hc2eq, marker, -, -, -, -, -, -, hinv2, -, hboard2, -⟩ :=
        TcpLayerTopDataRunsMem.arrive_hold_early_bytes_spec lwB lwE c1 sg.at sg.text bytes pos
          c1.recv.next.val c1.recv.edge.val (by rw [hb1]; exact hwf)
          (by rw [hearly1, hn1, he1]; exact hruns) (by omega) (Nat.le_refl _) (by omega) hbytes
          (by rw [hb1, hn1, he1]; exact hroom) rfl hedge_u64
      have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (false, c2) := by
        unfold arrive.Conn.take_text
        simp only [hgt, ↓reduceIte, hc2, bind_ok]
      rw [htk] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake)
      have hc2n : c2.recv.next = c.recv.next := by rw [hc2eq, hn1]
      have hc2e : c2.recv.edge = c.recv.edge := by rw [hc2eq, he1]
      refine viaHold c2 hc2n hc2e (by rw [hc2eq, hf1, hfin0]) ?_ hinv2.len_le ?_ (Or.inl hgtv) htail
      · rcases marker with h | h
        · exact Or.inl (h.trans hk1)
        · exact Or.inr h
      · intro q hqin
        rcases hboard2 q hqin with h0 | ⟨hp1, hp2, hp3⟩
        · rw [hearly1] at h0
          exact ⟨(hb0_kf q h0).1, (hb0_kf q h0).2, Or.inl h0⟩
        · have hk := hp3 (by rw [hn1, hk1]; exact hkf1)
          rw [hk1] at hk
          refine ⟨by omega, hk, Or.inr ⟨hp1, ?_, ?_⟩⟩
          · have := Nat.min_le_left sg.text.val (c1.recv.edge.val - pos.val)
            omega
          · have := Nat.min_le_right sg.text.val (c1.recv.edge.val - pos.val)
            omega
    · have hle_pos : pos.val ≤ c.recv.next.val := by
        have : ¬ c1.recv.next.val < pos.val := hgt
        omega
      obtain ⟨diff, hdiff, hdiffv, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.sub_spec (x := c1.recv.next) (y := pos) (by rw [hn1v]; exact hle_pos))
      set skip := UScalar.cast .Usize diff with hskip
      have hskipv : skip.val = c.recv.next.val - pos.val := by
        rw [hskip, TcpLayerTopDataArriveText.cast_u64_usize diff (by
          rw [hdiffv, hn1v, Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;>
            simp only [Usize.numBits, UScalarTy.Usize_numBits_eq, h] <;> omega),
          hdiffv, hn1v]
      by_cases hsk : skip >= sg.text
      · -- Old text only: an ACK; the FIN taken when the text ends at RCV.NXT.
        have hskv : sg.text.val ≤ skip.val := hsk
        have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos =
            ok (decide (skip = sg.text), { c1 with incarnation.ack_owed := true }) := by
          unfold arrive.Conn.take_text
          simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
          change (if skip >= sg.text then _ else _) = _
          simp only [hsk, ↓reduceIte]
          try rfl
        rw [htk] at htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
        by_cases hse : skip = sg.text
        · rw [decide_eq_true hse] at htail
          have hsev : skip.val = sg.text.val := congrArg UScalar.val hse
          exact viaTaken (kept_tail_whole _ c' sg pos hfin'
            (by change c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2
                exact hst1)
            (by change c1.recv.fin = false; rw [hf1, hfin0])
            (by change c1.recv.next.val < c1.recv.edge.val; exact hopen)
            (by change c1.recv.edge.val < _; rw [he1v]; exact hedge) htail)
        · have hsev : skip.val ≠ sg.text.val := fun h => hse (UScalar.eq_of_val_eq h)
          exact viaC1 true (Or.inr (by omega)) rfl (decide_eq_false hse)
      · -- New text in order: the FIN taken.
        have hnew : c.recv.next.val < pos.val + sg.text.val := by
          have : ¬ sg.text.val ≤ skip.val := hsk
          omega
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
        · obtain ⟨X, hX, hXn, hXe, hXf, hXs, -, -⟩ := hsplit.1 hwithin
          rw [hX] at htake
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
          rw [hk1] at hwithin
          exact viaTaken (kept_tail_whole _ c' sg pos hfin'
            (by rw [hXs]; exact hst1) (by rw [hXf, hf1, hfin0]) (by rw [hXn, hXe]; omega)
            (by rw [hXe, he1v]; exact hedge) htail)
        · have hpast : c1.recv_cold.early_fin.val < pos.val + sg.text.val := by omega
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
          exact viaTaken (kept_tail_done lwE _ c' sg pos _ hfin' hfit ffin
            (by rw [fearly]; exact hafter) (by rw [fnext, hk1]; omega) htail)
  · -- No text: the FIN at the segment's place.
    have htext0 : sg.text = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0 < sg.text.val) := fun h => htx h
      have z : (0#usize : Usize).val = 0 := rfl
      omega
    have htv : sg.text.val = 0 := by rw [htext0]; rfl
    rw [TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0] at hts
    by_cases hp : pos = c1.incarnation.recv.next
    · rw [ite_eq_left hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      exact viaTaken (kept_tail_whole _ c' sg pos hfin'
        (by change c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2
            exact hst1)
        (by change c1.recv.fin = false; rw [hf1, hfin0]) (by change c1.recv.next.val < c1.recv.edge.val; omega)
        (by change c1.recv.edge.val < _; rw [he1v]; exact hedge) htail)
    · rw [ite_eq_right hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      have hpv : pos.val ≠ c.recv.next.val := by
        intro h; exact hp (UScalar.eq_of_val_eq (by rw [h]; exact hn1v.symm))
      exact viaC1 _ (by omega) rfl rfl

end Queue

end TcpLayerTopDataGeneralGoTextFin

#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_zero
#print axioms TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue
#print axioms TcpLayerTopDataGeneralGoTextFin.text_kept_fin_queue
