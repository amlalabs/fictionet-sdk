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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The receive tail of a SYN-RECEIVED arrival past the ACK check (`TcpLayerTopHandshakeSynRecvGoTail`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The native ACK check (`arrive_ack_with`, `ack_of_syn`) moves the row to
ESTABLISHED, or to FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4), and
runs `accept_ack` there; the rest of `arrive_open_general_with` (the sixth to
eighth checks) then runs on that row as on ESTABLISHED: the text is taken
(seventh check, ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 STATES: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers").

* `open_tail_shape_any`: the receive tail after an ACK check that answered `Go`
  with a row `c2` in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 whose receiving
  side is the old row's, for a segment without <RST> or <SYN>, with or
  without <FIN>, that is
  acceptable or let through by the zero-window allowance, on a receive side
  open and without a held FIN: the pre-text steps
  (`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape` reads them), the
  text stage, with its post-condition (`TcpLayerTopDataProcText.ArriveTextOpenPost`)
  for a segment without <FIN> (a FIN text stage leaves the row in a synced
  state, `TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`, so not CLOSED),
  and the final `owes` (and, for a segment the allowance let through, the ACK
  owed). It does not read the old row's state, so it serves
  SYN-RECEIVED, where `TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`
  (ESTABLISHED) does not apply.
* `open_tail_shape`: the same for a segment without <FIN>.
* `open_tail_shape_fin`: the same for a segment with <FIN>, its text stage
  split over the same segment without its FIN (`arrive_text_fin_board`): the
  FIN taken in order, the text whole at the receive edge, or the FIN offered
  to `hold_fin`.
* `arrive_fin_unsent_state`: the peer's FIN taken with our FIN unsent enters
  CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1, never TIME-WAIT.
* `synRecv_ack_row`: on a SYN-RECEIVED row, `accept_ack` on the row
  `synAckedRow` makes keeps the receiving side and leaves ESTABLISHED,
  FIN-WAIT-1 or FIN-WAIT-2: the two facts about `c2` that `open_tail_shape`
  takes.
-/

/-- The receive test's verdicts that let a segment past the first check to
the ACK check (RFC 9293 section 3.10.7.4, first check): acceptable, or, at a
zero receive window, let through by the allowance for "valid ACKs, URGs, and
RSTs" (an <ACK> or <URG> at RCV.NXT, or an <ACK> at RCV.NXT + 1). -/
abbrev GoVerdict (c : conn.Conn B E) (s : Segment) : Prop :=
  rxVerd c s = .accept ∨
    (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
      ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
       (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true)))

open TcpLayerTopCloseArriveTextSpec (TailFrame) in
/-- **The text stage of an open row keeps what the recovery record reads**:
`TailFrame` changes only receive-side fields, the state, the timers and the
deadlines, so the send side, the congestion and cold send state, the
retransmission, Karn and RTT state, the agreement, `last_send` and the ECN
timer hold are the row's (`TcpLayerTopRowRecovery.TailKeep`). -/
theorem tailKeep_of_tailFrame {c x : conn.Conn B E} (h : TailFrame c x) :
    TcpLayerTopRowRecovery.TailKeep c x := by
  unfold TailFrame at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]

#print axioms tailKeep_of_tailFrame

open TcpLayerTopCloseArriveTextSpec (OpenTailState) in
/-- The states `OpenTailState` leaves: the row's own, CLOSE-WAIT, CLOSING or
TIME-WAIT. -/
theorem openTail_new_state {c5 c6 : conn.Conn B E} (h : OpenTailState c5 c6) :
    c6.state = c5.state ∨ c6.state = .CloseWait ∨ c6.state = .Closing ∨
      c6.state = .TimeWait := by
  rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))
  · exact Or.inr (Or.inr (Or.inr e))

open TcpLayerTopCloseArriveTextSpec (OpenTailState) in
/-- **TIME-WAIT after the receive tail comes from TIME-WAIT or FIN-WAIT-2**
(RFC 9293 section 3.10.7.4, eighth check): with our FIN unacknowledged on a
FIN-WAIT-1 row (`finWait1_fin_unacked_of_go`), the FIN-WAIT-1-acked arm of
`OpenTailState` does not occur. -/
theorem openTail_timeWait_of {c5 c6 : conn.Conn B E} (h : OpenTailState c5 c6)
    (fw1 : c5.state = .FinWait1 → ∀ at' : U64, c5.send.fin = .Sent at' →
      c5.send.una.val ≤ at'.val) :
    c6.state = .TimeWait → c6.state = c5.state ∨ c5.state = .FinWait2 := by
  intro tw
  rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h1, -, at', hf, hlt⟩ | ⟨h1, -⟩
  · exact Or.inl e
  · rw [e] at tw; cases tw
  · rw [e] at tw; cases tw
  · exact absurd (fw1 h1 at' hf) (by omega)
  · exact Or.inr h1

#print axioms openTail_timeWait_of

/-- **The peer's FIN with our FIN unsent** (RFC 9293 section 3.10.7.4, eighth
check): `arrive_fin` on a row in ESTABLISHED or FIN-WAIT-1 that has not taken
the peer's FIN, whose result has our FIN not sent (`None` or `Queued`), keeps
the send side and enters CLOSE-WAIT from ESTABLISHED ("Enter the CLOSE-WAIT
state") and CLOSING from FIN-WAIT-1 ("If our FIN has been ACKed ... enter
TIME-WAIT ...; otherwise, enter the CLOSING state"): our FIN is not sent, so
no ACK covers it and TIME-WAIT is not entered. -/
theorem arrive_fin_unsent_state {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6)
    (hfin0 : c6.send.fin = .None ∨ c6.send.fin = .Queued) :
    c6.send = x.send ∧ (x.state = .Established → c6.state = .CloseWait) ∧
      (x.state = .FinWait1 → c6.state = .Closing) := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -⟩ := first hfresh
  rcases hst with hE | hW
  · have hne : x.state ≠ .FinWait1 := by rw [hE]; intro h; cases h
    obtain ⟨off, on⟩ := est hE
    cases idle : x.idle
    · have e := off idle
      subst e
      exact ⟨rfl, fun _ => rfl, fun h => absurd h hne⟩
    · obtain ⟨_, _, e, -⟩ := on idle
      subst e
      exact ⟨rfl, fun _ => rfl, fun h => absurd h hne⟩
  · have hne : x.state ≠ .Established := by rw [hW]; intro h; cases h
    obtain ⟨unsent, sent⟩ := wait1 hW
    cases hxf : x.send.fin with
    | Sent at' =>
      exfalso
      obtain ⟨acked, pending⟩ := sent at' hxf
      by_cases done : x.send.una.val > at'.val
      · obtain ⟨_, e, -⟩ := acked done
        subst e
        have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
        rw [hxf] at h'
        rcases h' with h | h <;> cases h
      · obtain ⟨off, on⟩ := pending done
        cases idle : x.idle
        · have e := off idle
          subst e
          have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
          rw [hxf] at h'
          rcases h' with h | h <;> cases h
        · obtain ⟨_, _, e, -⟩ := on idle
          subst e
          have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
          rw [hxf] at h'
          rcases h' with h | h <;> cases h
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl hxf)
      cases idle : x.idle
      · have e := off idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
      · obtain ⟨_, _, e, -⟩ := on idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr hxf)
      cases idle : x.idle
      · have e := off idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
      · obtain ⟨_, _, e, -⟩ := on idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩

#print axioms arrive_fin_unsent_state

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep FinTailKeep) in
/-- **The FIN step of the receive tail, from ESTABLISHED or FIN-WAIT-1 with
our FIN not sent** (the three arms `open_tail_shape_fin` returns): what it
keeps (`TcpLayerTopCloseArriveFinTake.fin_tail_keep`), the receive ring's
size, and the state: kept with the receive FIN bit, or, on the peer's FIN
taken in order, CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1 with
the receive FIN bit set (`arrive_fin_unsent_state`). -/
theorem fin_tail_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : (c.state = .Established ∨ c.state = .FinWait1) ∧
      (c.send.fin = .None ∨ c.send.fin = .Queued))
    (hpost0 : ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val) :
    FinTailKeep c c' ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    ((c'.state = c.state ∧ c'.recv.fin = c.recv.fin) ∨
      (((c.state = .Established ∧ c'.state = .CloseWait) ∨
        (c.state = .FinWait1 ∧ c'.state = .Closing)) ∧ c'.recv.fin = true)) := by
  have keep := TcpLayerTopCloseArriveFinTake.fin_tail_keep iR iM eR eM lwB lwE
    (hstate.1.elim Or.inl (fun h => Or.inr ⟨h, hstate.2⟩)) hpost0 hcase hedge
  have hp := hpost0
  dsimp only [ArriveTextOpenPost] at hp
  obtain ⟨heq0, -, -, -, -, -, -, take⟩ := hp
  have hlen0 := take.storage
  dsimp only at hlen0
  have hs0 : c0.state = c.state := by rw [heq0]
  have hf0 : c0.recv.fin = c.recv.fin := by rw [heq0]
  refine ⟨keep, ?_⟩
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, hfin, -, hxT, hbytes, -⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (TcpLayerTopCloseArriveFinTake.textFrame_state hxT).2
    have hxst : x.state = .Established ∨ x.state = .FinWait1 := by rw [hxs]; exact hstate.1
    have hxl : x.recv.next.val < seq.LIMIT.val := by omega
    have hrf := TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
      (hxst.elim Or.inl (fun h => Or.inr (Or.inl h))) hfresh hxl hx
    have hc'send : c'.send = c.send := by
      have fr := keep.frame
      unfold TcpLayerTopCloseArriveTextSpec.TailFrame at fr
      rw [fr]
    obtain ⟨-, est, wait⟩ := arrive_fin_unsent_state hxst hfresh hxl hx
      (by rw [hc'send]; exact hstate.2)
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hbytes
    obtain ⟨-, -, -, hlenx, -⟩ := hbytes
    refine ⟨by rw [hrf.1]; exact hlenx, Or.inr ⟨?_, hfin⟩⟩
    rcases hstate.1 with h | h
    · exact Or.inl ⟨h, est (hxs.trans h)⟩
    · exact Or.inr ⟨h, wait (hxs.trans h)⟩
  · exact ⟨hlen0, Or.inl ⟨hs0, hf0⟩⟩
  · obtain ⟨-, -, -, -, hs, -, hf, -, -⟩ := TcpLayerTopCloseArriveFinTake.finHeldBoard_frame iR iM eR eM lwE held
    refine ⟨?_, Or.inl ⟨hs.trans hs0, hf.trans hf0⟩⟩
    obtain ⟨ao, -, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ := held <;>
      exact hlen0

#print axioms fin_tail_row

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep) in
/-- **The delayed-ACK bookkeeping of the FIN step, from ESTABLISHED or
FIN-WAIT-1 with our FIN not sent** (the three arms `open_tail_shape_fin`
returns): at most one more segment not yet acknowledged, and the delayed-ACK
timer armed only over unacknowledged segments. The FIN-free row `c0` has both
(`arrive_text_unack_open`, `arrive_text_arm_open`); (A) the FIN taken on `c0`
up to its ACK bit, or on the text taken whole with the count raised by one
(`take_text_fin_split`), and `arrive_fin` keeps the count and the timer;
(B) and (C) keep `c0`'s receive side and timers. -/
theorem fin_tail_ack (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : (c.state = .Established ∨ c.state = .FinWait1) ∧
      (c.send.fin = .None ∨ c.send.fin = .Queued))
    (noKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun0 : arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0)
    (hpost0 : ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    c.recv.next.val ≤ c'.recv.next.val ∧
    c.recv.edge.val - c'.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    ((c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    ((c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      (c.ack_owed = true → c'.ack_owed = true) ∧
      (c'.ack_owed = true ∨
        ((c'.timers.ack = c.timers.ack ∨
            (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
              c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
          (c'.recv.next ≠ c.recv.next → c'.timers.ack ≠ c.timers.ack)))) := by
  have hp := hpost0
  dsimp only [ArriveTextOpenPost] at hp
  have heq0 := hp.1
  have take0 := hp.2.2.2.2.2.2.2
  have hn0 := take0.next_lower
  have hle0 := take0.next_upper
  have hlen0 := take0.length
  dsimp only at hn0 hle0 hlen0
  have room0 : c.recv.edge.val - c0.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c0.recv_buffer.len.val := by omega
  have hs0 : c0.state = c.state := by rw [heq0]
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 :=
    hstate.1.elim Or.inl (fun h => Or.inr (Or.inl h))
  have h0open : c0.state ≠ .Closed := by
    rw [hs0]; rcases hst3 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hfF := TcpLayerTopCloseArriveFinTake.finFree_fin sg
  have u0 : c0.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 :=
    TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open iR iM eR eM hst3 noKept hfF hrun0
      h0open
  have a0 : (c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      c0.timers.ack ≠ seq.FAR → 0 < c0.recv.unacknowledged.val := fun hU =>
    (TcpLayerTopDataGeneralGo.arrive_text_arm_open iR iM eR eM hst3 (Or.inl noKept) hfF hU hrun0
      h0open).2.2.2.2.1
  -- The ACK owed, or the delayed-ACK timer of the FIN-free row, for a row that is `c0`
  -- up to its ACK bit (raised only) and fields other than its timers and receive side.
  have held_arm : ∀ (y : conn.Conn B E) (ao : Bool), (c0.ack_owed = true → ao = true) →
      y.ack_owed = ao → y.timers = c0.timers → y.recv = c0.recv →
      (c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      (c.ack_owed = true → y.ack_owed = true) ∧
        (y.ack_owed = true ∨
          ((y.timers.ack = c.timers.ack ∨
              (c.timers.ack = seq.FAR ∧ y.timers.ack ≠ seq.FAR ∧
                y.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
            (y.recv.next ≠ c.recv.next → y.timers.ack ≠ c.timers.ack))) := by
    intro y ao hao hya hyt hyr hU
    obtain ⟨-, -, t3, t4, -, t6⟩ :=
      TcpLayerTopDataGeneralGo.arrive_text_arm_open iR iM eR eM hst3 (Or.inl noKept) hfF hU hrun0 h0open
    rw [hya, hyt, hyr]
    refine ⟨fun h => hao (t3 h), ?_⟩
    cases hb : ao
    · refine Or.inr ⟨t4, fun hn => ?_⟩
      rcases t6 hn with e | e
      · exact absurd (hao e) (by rw [hb]; exact Bool.false_ne_true)
      · exact e
    · exact Or.inl rfl
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, -, -, hxT, hxB, -, hshape⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (TcpLayerTopCloseArriveFinTake.textFrame_state hxT).2
    have hxst : x.state = .Established ∨
        (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)) := by
      rw [hxs, hxsend]; exact hstate.1.elim Or.inl (fun h => Or.inr ⟨h, hstate.2⟩)
    have hxl : x.recv.next.val < seq.LIMIT.val := by omega
    have hu : c'.recv.unacknowledged = x.recv.unacknowledged :=
      TcpLayerTopCloseArriveFinTake.arrive_fin_open_unack iR iM eR eM hxst hfresh hxl hx
    have ha : c'.timers.ack = x.timers.ack :=
      (TcpLayerTopCloseArriveFinTake.arrive_fin_open_keep iR iM eR eM hxst hfresh hxl hx).2.1
    have hn : c'.recv.next.val = x.recv.next.val + 1 := by
      have e := (TcpLayerArrive.arrive_fin_next iR iM eR eM x c' hx).1
      have f : x.incarnation.recv.fin = false := hfresh
      simp only [f, Bool.false_eq_true, ↓reduceIte] at e
      exact e
    unfold TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes at hxB
    obtain ⟨hxn, -, -, -, -, hxlen, -⟩ := hxB
    have hbuf : c'.recv_buffer = x.recv_buffer :=
      (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
        (hxst.elim Or.inl (fun h => Or.inr (Or.inl h.1))) hfresh hxl hx).1
    have howed : c'.ack_owed = true := TcpLayerArrive.arrive_fin_ack_owed iR iM eR eM x c' hx
    have hextra := fun (_ : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) =>
      (⟨fun _ => howed, Or.inl howed⟩ : (c.ack_owed = true → c'.ack_owed = true) ∧
        (c'.ack_owed = true ∨
          ((c'.timers.ack = c.timers.ack ∨
              (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
                c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
            (c'.recv.next ≠ c.recv.next → c'.timers.ack ≠ c.timers.ack))))
    refine ⟨by omega, by rw [hbuf]; omega, ?_, ?_, hextra⟩
    · rw [hu]
      rcases hshape with ⟨er, -⟩ | ⟨-, p1⟩
      · rw [er]; exact u0
      · exact p1
    · rw [hu, ha]
      rcases hshape with ⟨er, et⟩ | ⟨p0, -⟩
      · rw [er, et]; exact a0
      · exact fun _ _ => p0
  · exact ⟨hn0, room0, u0, a0, fun _ => ⟨fun _ => rfl, Or.inl rfl⟩⟩
  · obtain ⟨ao, hao, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ :=
      held <;> (refine ⟨hn0, room0, u0, a0, held_arm _ ao hao ?_ ?_ ?_⟩ <;> rfl)

#print axioms fin_tail_ack

end Tail

end TcpLayerTopHandshakeSynRecvGoTail

namespace TcpLayerTopCloseArrivePeerFinResidual

open TcpLayerTopDataGeneralGo (IdleClauses)

/-! ## Idle-timer helpers shared with the CLOSE-WAIT and CLOSING arms

Moved here from `TcpLayerTopCloseArrivePeerFinResidual` (same names) so that the
SYN-RECEIVED receive tail can use them. -/

/-- Helper: `IdleClauses` for a post-`arrive_fin` row in `CloseWait` or `Closing` when
`idle = .On` and `keep_alive_at`/`user_timeout_at`/`timers.idle` were recomputed via
`keepAliveVal`/`userTimeoutVal` after `heard` set `keep_alive_owed = .No`,
`keep_alive_from = c.now`, `last_heard = c.now`, `probes_unanswered = 0#u8`. -/
theorem idleClauses_of_rearm {B E : Type} (c' : conn.Conn B E)
    (hid : c'.idle = .On)
    (hfour : HasFourTuple c'.state)
    (hkam : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutm : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hkao : c'.keep_alive_owed = .No)
    (hpr0 : c'.probes_unanswered = 0#u8)
    (hkaf : c'.keep_alive_from = c'.now)
    (hos : c'.outstanding_since.val ≤ c'.now.val)
    (hiss : c'.send.iss.val ≤ c'.send.una.val)
    (hka_eq : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c')
    (hut_eq : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c')
    (hidl_eq : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val) :
    IdleClauses c' := by
  have hka_val : c'.keep_alive_at.val = keepAliveDeadline c' := by
    rw [hka_eq]; exact TcpLayerTopCloseArriveSpec.keepAliveVal_val_eq_keepAliveDeadline c'
  have hut_val : c'.user_timeout_at.val = userTimeoutDeadline c' := by
    rw [hut_eq]; exact TcpLayerTopCloseArriveSpec.userTimeoutVal_val_eq_userTimeoutDeadline c' hiss
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hut_valid : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val)) := by
    intro hne
    have hval_ne : userTimeoutDeadline c' ≠ seq.FAR.val := by
      rw [← hut_val]; exact fun e => hne (UScalar.eq_of_val_eq e)
    unfold userTimeoutDeadline at hval_ne
    by_cases hms : c'.user_timeout_ms = seq.FAR
    · simp [hms] at hval_ne
    · refine ⟨hms, hfour, ?_⟩
      by_cases hlt : c'.send.una.val < c'.send.max.val
      · exact Or.inl hlt
      · exfalso
        have hng : ¬ c'.send.max.val > c'.send.una.val := by omega
        have hpr2 : ¬ (2 ≤ c'.probes_unanswered.val) := by rw [hpr0]; decide
        cases hst : c'.state <;> cases hpa : c'.probe_answered <;>
          simp [hst, hpa, hms, hng, hpr2] at hval_ne
  refine ⟨hidl_eq, hka_val, hut_val, hut_valid, fun hne => ?_⟩
  have hka_or_ut : c'.keep_alive_at ≠ seq.FAR ∨ c'.user_timeout_at ≠ seq.FAR := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply UScalar.eq_of_val_eq
    rw [hidl_eq, hboth.1, hboth.2, Nat.min_self]
  have hlt_ka : c'.keep_alive_at ≠ seq.FAR →
      c'.keep_alive_ms ≠ seq.FAR ∧
      (c'.state = .Established ∨ c'.state = .CloseWait ∨ c'.state = .FinWait2) ∧
      c'.send.max = c'.send.una ∧
      c'.now.val < c'.keep_alive_at.val := by
    intro hka_ne
    have hv_ne : keepAliveDeadline c' ≠ seq.FAR.val := by
      rw [← hka_val]; exact fun e => hka_ne (UScalar.eq_of_val_eq e)
    unfold keepAliveDeadline at hv_ne
    by_cases hms : c'.keep_alive_ms = seq.FAR
    · simp [hms] at hv_ne
    · have hst_ok : c'.state = .Established ∨ c'.state = .CloseWait ∨ c'.state = .FinWait2 := by
        cases hst : c'.state <;> simp [hst, hkao] at hv_ne ⊢
      have hmx : c'.send.max = c'.send.una := by
        by_contra hne_mx
        rcases hst_ok with h0 | h0 | h0 <;> simp [h0, hkao, hms, hne_mx] at hv_ne
      have hms_lo : 1 ≤ c'.keep_alive_ms.val := by
        rcases hkam with h0 | h0
        · exact absurd h0 hms
        · exact h0.1
      have hnow_le : c'.now.val ≤ seq.FAR.val := by
        have := c'.now.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
      have hnow_lt : c'.now.val < seq.FAR.val := by
        by_contra hge
        have hnow_eq : c'.now.val = seq.FAR.val := by omega
        rcases hst_ok with h0 | h0 | h0 <;>
          simp [h0, hkao, hms, hmx, hkaf, hnow_eq, hpr0] at hv_ne
      refine ⟨hms, hst_ok, hmx, ?_⟩
      rw [hka_val]
      unfold keepAliveDeadline
      rcases hst_ok with h0 | h0 | h0 <;>
        (simp [h0, hkao, hms, hmx, hkaf, hpr0]; first | omega | (split_ifs <;> omega))
  have hlt_ut : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧
      ¬ (c'.send.window = 0#u64 ∧ c'.probe_answered = conn.Answered.Yes ∧
          c'.send.una ≠ c'.send.iss) ∧
      c'.send.una.val < c'.send.max.val ∧
      c'.outstanding_since.val < c'.user_timeout_at.val := by
    intro hut_ne
    obtain ⟨hms, _, hor⟩ := hut_valid hut_ne
    have hlt_um : c'.send.una.val < c'.send.max.val := by
      rcases hor with h0 | ⟨_, h2⟩
      · exact h0
      · rw [hpr0] at h2; change 2 ≤ 0 at h2; omega
    have hv_ne : userTimeoutDeadline c' ≠ seq.FAR.val := by
      rw [← hut_val]; exact fun e => hut_ne (UScalar.eq_of_val_eq e)
    have hnot_zwp : ¬ (c'.send.window = 0#u64 ∧ c'.probe_answered = conn.Answered.Yes ∧
        c'.send.una ≠ c'.send.iss) := by
      rintro ⟨hw0, hpa, hne_iss⟩
      unfold userTimeoutDeadline at hv_ne
      have hsynF : (c'.send.una == c'.send.iss) = false := beq_false_of_ne hne_iss
      cases hst : c'.state <;> simp [hst, hpa, hsynF, hw0, hms] at hv_ne
    have hms_lo : 1 ≤ c'.user_timeout_ms.val := by
      rcases hutm with h0 | h0
      · exact absurd h0 hms
      · exact h0.1
    have hntw' : c'.state ≠ .TimeWait := by
      intro htw; unfold userTimeoutDeadline at hv_ne; simp [htw] at hv_ne
    have hut_ge : min (c'.outstanding_since.val + c'.user_timeout_ms.val) seq.FAR.val ≤ c'.user_timeout_at.val := by
      rw [hut_val]
      unfold userTimeoutDeadline
      have hgt : c'.send.una.val < c'.send.max.val := hlt_um
      cases hst : c'.state <;> cases hpa : c'.probe_answered <;>
        simp [hst, hms, hgt, HasFourTuple, TcpEffect.halfOpenPassive, TcpEffect.inSynReceived] at hfour hntw' hv_ne ⊢
      all_goals (
        try (by_cases hw0 : c'.send.window = 0#u64
             · by_cases hsi : c'.send.una = c'.send.iss
               · simp [hw0, hsi] at hv_ne ⊢
                 split_ifs <;> omega
               · exfalso; exact hnot_zwp ⟨hw0, hpa, hsi⟩
             · simp [hw0] at hv_ne ⊢
               split_ifs <;> omega)
        try (split_ifs <;> omega))
    have hos_le : c'.outstanding_since.val ≤ seq.FAR.val := by
      have := c'.outstanding_since.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
    have hut_le : c'.user_timeout_at.val ≤ seq.FAR.val := by
      have := c'.user_timeout_at.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; rw [seq.FAR_val]; omega
    have hos_lt : c'.outstanding_since.val < seq.FAR.val := by
      by_contra hge
      have heq : c'.outstanding_since.val = seq.FAR.val := by omega
      exact hut_ne (UScalar.eq_of_val_eq (by omega))
    exact ⟨hms, hnot_zwp, hlt_um, by omega⟩
  refine ⟨⟨hid, ?_⟩, ?_⟩
  · rcases hka_or_ut with hka_ne | hut_ne
    · obtain ⟨hms, hst_ok, hmx, _⟩ := hlt_ka hka_ne
      exact Or.inl ⟨hka_ne, hms, hkao, hst_ok, hmx⟩
    · obtain ⟨hms, hnz, hlt_um, _⟩ := hlt_ut hut_ne
      exact Or.inr ⟨hut_ne, hms, hfour, hnz, Or.inl hlt_um⟩
  · by_cases hka_ne : c'.keep_alive_at ≠ seq.FAR
    · by_cases hut_ne : c'.user_timeout_at ≠ seq.FAR
      · obtain ⟨_, _, _, hka_gt⟩ := hlt_ka hka_ne
        obtain ⟨_, _, _, hut_gt⟩ := hlt_ut hut_ne
        exact ⟨c'.outstanding_since.val, hos, by rw [hidl_eq]; omega⟩
      · have hut_far : c'.user_timeout_at = seq.FAR := Classical.not_not.mp hut_ne
        obtain ⟨_, _, _, hka_gt⟩ := hlt_ka hka_ne
        have hka_le : c'.keep_alive_at.val ≤ seq.FAR.val := by
          have := c'.keep_alive_at.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
        exact ⟨c'.now.val, le_rfl, by rw [hidl_eq, hut_far]; omega⟩
    · have hka_far : c'.keep_alive_at = seq.FAR := Classical.not_not.mp hka_ne
      have hut_ne : c'.user_timeout_at ≠ seq.FAR := hka_or_ut.resolve_left hka_ne
      obtain ⟨_, _, _, hut_gt⟩ := hlt_ut hut_ne
      have hut_le : c'.user_timeout_at.val ≤ seq.FAR.val := by
        have := c'.user_timeout_at.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
      exact ⟨c'.outstanding_since.val, hos, by rw [hidl_eq, hka_far]; omega⟩

section Probes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem alive_heard_probes_unanswered {c c' : conn.Conn Bf Rn} {now : U64}
    (h : alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c now = ok c') :
    (c.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | off idleOn =>
    have hi := TcpLayerIdleOn.off_of_idle_on _ _ _ _ idleOn
    exact ⟨(fun h0 => by change c.incarnation.idle = .On at h0; rw [hi] at h0; cases h0), fun _ => rfl⟩
  | on idleOn h =>
    have hi := TcpLayerIdleOn.on_of_idle_on _ _ _ _ idleOn
    obtain ⟨_, _, _, harm, -⟩ := TcpLayerTopDataArriveAck.alive_arm_idle_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    rw [harm] at h
    obtain rfl := TcpLayerArrive.ok_inj h
    exact ⟨fun _ => rfl, (fun h0 => by change c.incarnation.idle = .Off at h0; rw [hi] at h0; cases h0)⟩

end Probes
end TcpLayerTopCloseArrivePeerFinResidual
