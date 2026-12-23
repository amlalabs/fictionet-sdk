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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.AckKept
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.PastSyn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerOldSyn

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive tail after an ACK check that opened the row** (RFC 9293
section 3.10.7.4, sixth to eighth checks). The old row `c` has its receive
bounds, ring, runs and room; its receive side is open, holds no FIN, and its
early runs do not start at RCV.NXT; it may hold the peer's FIN beyond RCV.NXT
(`KeptFin`). A segment without <RST> or <SYN>, with
<ACK>, with or without <FIN> (with <FIN> or a held FIN, `c2`'s cold mask is sound), that the receive test accepts or that the zero-window allowance
lets through (first check: "If the RCV.WND is zero, no segments will be
acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"), whose ACK check answered `Go` with a row `c2` in ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with `c`'s receiving side: no reply, and the run's
steps from `c2`: `heard` (`c3`), the Timestamps step (`c4`) and the CE step
(`c5`), both only for an acceptable segment (`rxInWin`), the `<CWR>` step,
the text stage (`c6`, with `ArriveTextOpenPost` for a segment without
<FIN> on a row without a held FIN), and the final row `c'`:
for an acceptable segment `c6` with `owes` raised by `tailOwes`; for one let
through by the allowance, `c6` owing an ACK, with `owes` raised. -/
theorem open_tail_shape_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv)
    (hcms2 : (s.header.flags.fin = true ∨ TcpLayerArrive.KeptFin c) → ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (s.header.flags.fin = false → ¬ TcpLayerArrive.KeptFin c →
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have noSyn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have whole := textSeg_of_no_syn noSyn
  obtain ⟨hreply, c3, c4, p, c5, c6, a1, a2, a3, a4, a5, settled, rest⟩ :=
    past_tail_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst (past_of_no_syn hsyn)
      hack hverd hrfin hbytes hgo hrun h2st h2recv hcms2 ackKept
  rw [whole] at *
  obtain rfl := TcpLayerTopDataGeneralOpenBranch.go_syn_ack_kept iR iM eR eM rfl noSyn settled
  exact ⟨hreply, c3, c4, _, c6, a1, a2, a3, a4, a5, rest⟩

#print axioms open_tail_shape_any

/-- **`open_tail_shape_any` for a segment without <FIN>**: the text stage's
post-condition holds outright. -/
theorem open_tail_shape (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = false)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      ArriveTextOpenPost lwB lwE c5 c6 sg bytes ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have noSyn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have whole := textSeg_of_no_syn noSyn
  obtain ⟨hreply, c3, c4, p, c5, c6, a1, a2, a3, a4, a5, settled, rest⟩ :=
    past_tail lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst (past_of_no_syn hsyn)
      hack hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv ackKept
  rw [whole] at *
  obtain rfl := TcpLayerTopDataGeneralOpenBranch.go_syn_ack_kept iR iM eR eM rfl noSyn settled
  exact ⟨hreply, c3, c4, _, c6, a1, a2, a3, a4, a5, rest⟩

#print axioms open_tail_shape

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep) in
/-- **`open_tail_shape_any` for a segment with <FIN>**, its text stage split
over the same segment without its FIN (`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`,
RFC 9293 section 3.10.7.4, seventh and eighth checks): `c0`, the row the
FIN-free segment leaves (`ArriveTextOpenPost`, no FIN kept), and the FIN step
from it: (A) the FIN taken in order below the receive edge (`arrive_fin` on a
row with RCV.NXT at the FIN, the held runs cleared); (B) the text whole at the
receive edge, so only an ACK is owed; (C) the FIN not in order, offered to
`hold_fin` (`FinHeldBoard`). The ACK check's row `c2` has a sound cold mask. -/
theorem open_tail_shape_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c0 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      ColdMaskSound c5 ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      arrive.Conn.arrive_text iR iM eR eM c5 (finFree sg) bytes = ok c0 ∧
      ArriveTextOpenPost lwB lwE c5 c0 (finFree sg) bytes ∧
      (¬ TcpLayerArrive.KeptFin c0 ∧ TcpLayerTopDataProcText.MarkerKept c5 c0) ∧
      ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c6 ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c5.recv.edge.val ∧
          x.recv.edge = c5.recv.edge ∧ x.recv.fin = false ∧ x.state = c5.state ∧
          c6.recv.fin = true ∧ c6.early.len = 0#usize ∧ TextFrame c5 x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c5 sg bytes
            (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c5 x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c5.recv.edge.val ∧ c6 = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c5.recv.edge.val) ∧
          (c5.recv.next.val ≤ TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val < c5.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c6
            (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val) c5.recv.edge.val)) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have noSyn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have whole := textSeg_of_no_syn noSyn
  obtain ⟨hreply, c3, c4, p, c5, c0, c6, a1, a2, a3, a4, a5, settled, rest⟩ :=
    past_tail_fin lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst (past_of_no_syn hsyn)
      hack hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv hcms2 ackKept
  rw [whole] at *
  obtain rfl := TcpLayerTopDataGeneralOpenBranch.go_syn_ack_kept iR iM eR eM rfl noSyn settled
  exact ⟨hreply, c3, c4, _, c0, c6, a1, a2, a3, a4, a5, rest⟩

#print axioms open_tail_shape_fin

/-- **An ACK that leaves FIN-WAIT-1 has not acknowledged our FIN** (RFC 9293
section 3.10.7.4, fifth check, FIN-WAIT-1 STATE: "if the FIN segment is now
acknowledged, then enter FIN-WAIT-2 and continue processing in that state"):
when `arrive_ack_with` answers `Go` with a FIN-WAIT-1 row, SND.UNA is at or
below our FIN. The acknowledging run moves the row to FIN-WAIT-2
(`TcpLayerTopDataGeneralGoTakesText.ackedState`), so the FIN-WAIT-1-acked arm
of `OpenTailState` does not follow the ACK check. -/
theorem finWait1_fin_unacked_after_ack (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a p rs} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst2 : c2.state = .FinWait1) :
    ∀ at' : U64, c2.send.fin = .Sent at' → c2.send.una.val ≤ at'.val := by
  intro at' hfin
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin hrangeInside
  have h2una := inRangeFacts.una_after
  have hfa := inRangeFacts.fin_transition
  obtain ⟨hF, hT⟩ := hfa
  cases hcf : c.send.fin with
  | None =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, hfin2, -⟩ := hF rfl
    rw [hfin2] at hfin
    cases hfin
  | Queued =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, hfin2, -⟩ := hF rfl
    rw [hfin2] at hfin
    cases hfin
  | Sent at0 =>
    rw [hcf] at hF hT
    by_cases hac : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at0.val
    · obtain ⟨hfw, hcl, hla, hoth⟩ := hT (decide_eq_true hac)
      by_cases s1 : c.state = .FinWait1
      · rw [(hfw s1).2.1] at hst2; cases hst2
      by_cases s2 : c.state = .Closing
      · rw [(hcl s2).2.1] at hst2; cases hst2
      by_cases s3 : c.state = .LastAck
      · cases (hla s3).1
      · obtain ⟨-, hs, -⟩ := hoth s1 s2 s3
        rw [hs] at hst2
        exact absurd hst2 s1
    · obtain ⟨-, -, -, -, hfin2, -⟩ := hF (decide_eq_false hac)
      rw [hfin2] at hfin
      injection hfin with e
      subst e
      rw [h2una]
      by_cases hlt : c.send.una.val < ack.val
      · rw [ite_eq_left hlt] at hac; rw [ite_eq_left hlt]; omega
      · rw [ite_eq_right hlt] at hac; rw [ite_eq_right hlt]; omega

#print axioms finWait1_fin_unacked_after_ack

/-- The row after the ACK check stands in for the one the receive tail
starts from: a row with its state and send side has our FIN unacknowledged
in FIN-WAIT-1 (`finWait1_fin_unacked_after_ack`). -/
theorem finWait1_fin_unacked_of_go (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 : conn.Conn B E} {a p rs} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send) :
    c5.state = .FinWait1 → ∀ at' : U64, c5.send.fin = .Sent at' → c5.send.una.val ≤ at'.val := by
  intro s at' hf
  rw [hsend5] at hf ⊢
  exact finWait1_fin_unacked_after_ack lwB lwE env hgo (hst5.symm.trans s) at' hf

#print axioms finWait1_fin_unacked_of_go

open TcpLayerTopCloseArriveTextSpec (TailFrame) in
/-- **The receive tail changes only `TailFrame`'s fields**, for a segment with
or without <FIN>: `open_tail_shape_any` with its text stage read as
`TailFrame c5 c6`. Without FIN it is `ArriveTextOpenPost`'s first part; with
FIN it is that of the FIN-free row `c0` (`open_tail_shape_fin`) followed by
(A) `arrive_fin` (`arrive_fin_tailFrame`), (B) the ACK bit, or (C) what
`hold_fin` writes (the ACK bit, the kept FIN, the held runs, the cold mask).
The state moves as `OpenTailState` says; without FIN the state and the receive
FIN bit stay; with our FIN unsent, a taken peer FIN enters CLOSE-WAIT or
CLOSING and sets the receive FIN bit (`arrive_fin_unsent_state`). -/
theorem open_tail_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : s.header.flags.fin = true → ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      TailFrame c5 c6 ∧ TcpLayerTopCloseArriveTextSpec.OpenTailState c5 c6 ∧
      c5.send = c2.send ∧
      (s.header.flags.fin = false → c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∧
      ((c5.state = .Established ∨ c5.state = .FinWait1) →
        (c6.send.fin = .None ∨ c6.send.fin = .Queued) →
        (c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∨
          (((c5.state = .Established ∧ c6.state = .CloseWait) ∨
            (c5.state = .FinWait1 ∧ c6.state = .Closing)) ∧ c6.recv.fin = true)) ∧
      (c5.ack_owed = true → c6.ack_owed = true) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have noSyn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have whole := textSeg_of_no_syn noSyn
  obtain ⟨hreply, c3, c4, p, c5, c6, a1, a2, a3, a4, a5, settled, rest⟩ :=
    past_tail_frame lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst (past_of_no_syn hsyn)
      hack hverd hrfin hnoKept hbytes hgo hrun h2st h2recv hcms2 ackKept
  rw [whole] at *
  obtain rfl := TcpLayerTopDataGeneralOpenBranch.go_syn_ack_kept iR iM eR eM rfl noSyn settled
  exact ⟨hreply, c3, c4, _, c6, a1, a2, a3, a4, a5, rest⟩

#print axioms open_tail_frame

end Tail

section SynRecv

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

/-! ## The ACK check of a SYN-RECEIVED row -/

/-- On a SYN-RECEIVED row (`SlotWf`), an ACK with SND.UNA < SEG.ACK =< SND.NXT
(RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE): `accept_ack` on the row
`synAckedRow` makes (ESTABLISHED, or FIN-WAIT-1 after a CLOSE) keeps the
receiving side and leaves ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2. -/
theorem synRecv_ack_row {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (w mw wl1 ack : U64) (cm : U8)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (mask : ColdMaskSound (synAckedRow c w mw wl1 ack cm))
    {step : arrive.Step} {next : conn.Conn B E}
    (run : arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (synAckedRow c w mw wl1 ack cm) seg sack sackLen ack = ok (step, next)) :
    next.recv = c.recv ∧
      (next.state = .Established ∨ next.state = .FinWait1 ∨ next.state = .FinWait2) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  have sendRing := wf.send_ring
  have board := wf.sack_board
  have hConnected := wf.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened seg sack sackLen ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run'))
  rw [sameNext]
  have inRangeFacts := core
  have hrecv := inRangeFacts.recv_kept
  have afterAck := inRangeFacts.fin_transition
  dsimp only at afterAck
  refine ⟨hrecv, ?_⟩
  cases done : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) with
  | false =>
    rw [(afterAck.1 done).2.1]
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  | true =>
    rcases openedState with established | waiting
    · rw [((afterAck.2 done).2.2.2 (by rw [established]; nofun) (by rw [established]; nofun)
        (by rw [established]; nofun)).2.1]
      exact Or.inl established
    · exact Or.inr (Or.inr ((afterAck.2 done).1 waiting).2.1)

#print axioms synRecv_ack_row

end SynRecv
end TcpLayerTopHandshakeSynRecvGoTail
