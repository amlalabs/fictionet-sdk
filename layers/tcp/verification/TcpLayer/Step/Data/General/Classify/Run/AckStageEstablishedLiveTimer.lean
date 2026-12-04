import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseArriveAckSpec (AckRtoArmed)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralClassifyRun

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The actual advancing ACK continuation retains its timer up to text processing. -/
theorem ack_stage_text_retransmit_with_frame
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val) :
    ∃ textInput textOutput,
      arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      AckRtoArmed c textInput ∧
      final.timers.retransmit = textOutput.timers.retransmit ∧
      final.now = textOutput.now ∧ final.rtt = textOutput.rtt ∧
      textInput.recv = afterAck.recv ∧ textInput.state = afterAck.state ∧
      final.state = textOutput.state ∧
      textInput.recv_buffer = afterAck.recv_buffer ∧ textInput.early = afterAck.early ∧
      textInput.recv_cold.early_fin = afterAck.recv_cold.early_fin ∧
      (ColdMaskSound afterAck → ColdMaskSound textInput) ∧
      textInput.reopen.from_tw = afterAck.reopen.from_tw ∧
      final.ecn.timer_hold = textOutput.ecn.timer_hold := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go
    iR iM eR eM c afterAck sg sack sack_len advanced
  obtain ⟨step, row, actual, _, continued⟩ :=
    aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce reply final c
      run notReset hunsent notMissing passed ⟨notSyn, rfl⟩ hasAck
  rw [advanced] at actual
  obtain ⟨rfl, rfl⟩ := ok_pair_inj actual
  obtain ⟨textInput, textOutput, textRun, timer, clock, rtt, entered, finalState, _, _, _, _, _, _, _, _, finalHold⟩ :=
    (continued rfl).2.2
  have armed := retained ack .Go afterAck advanced lifted increased notFull notClosed notWait
  obtain ⟨inputTimer, inputClock, inputRtt, inputRecv, inputState, inputRing, inputEarly, inputCold,
    _, inputSound, inputHold, inputReopen⟩ := entered bounded
  have inputFin := congrArg (fun fields => fields.1.1) inputCold
  refine ⟨textInput, textOutput, textRun, ?_, timer, clock, rtt, inputRecv, inputState, finalState,
    inputRing, inputEarly, inputFin, inputSound, inputReopen, finalHold⟩
  unfold AckRtoArmed
  rw [inputTimer, inputClock, inputRtt, inputHold]
  exact armed

theorem ack_stage_text_retransmit
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val) :
    ∃ textInput textOutput,
      arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      AckRtoArmed c textInput ∧
      final.timers.retransmit = textOutput.timers.retransmit ∧
      final.now = textOutput.now ∧ final.rtt = textOutput.rtt := by
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, _⟩ :=
    ack_stage_text_retransmit_with_frame retained run notReset notMissing passed notSyn hasAck advanced lifted increased notFull notClosed notWait bounded
  exact ⟨textInput, textOutput, textRun, armed, timer, clock, rtt⟩

theorem ack_stage_post_fin_retransmit
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val)
    (state : afterAck.state = .CloseWait ∨ afterAck.state = .Closing ∨ afterAck.state = .LastAck)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) :
    AckRtoArmed c final := by
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, inputRecv, inputState,
    _, _, _, _, _, _, hold⟩ :=
    ack_stage_text_retransmit_with_frame retained run notReset notMissing passed notSyn hasAck advanced lifted increased notFull notClosed notWait bounded
  have idle := TcpLayerTopDataProcText.arrive_text_nofin_after_fin_spec
    iR iM eR eM textInput sg bytes
    (by
      rw [inputState]
      rcases state with same | same | same
      · exact Or.inl same
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr (Or.inl same)))
    noFin (by rw [inputRecv]; exact bounded)
  rw [textRun] at idle
  obtain rfl := TcpLayerArrive.ok_inj idle
  unfold AckRtoArmed
  rw [timer, clock, rtt, hold]
  exact armed

/-- A supplied actual open-text postcondition carries the armed timer to its output. -/
theorem text_open_post_retransmit
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {textInput textOutput : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (text : arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE textInput textOutput sg bytes)
    (armed : textInput.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ textInput.now.val + max 1000 textInput.rtt.rto.val) :
    textOutput.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ textOutput.now.val + max 1000 textOutput.rtt.rto.val := by
  obtain ⟨shape, _, _, _, _, _, _, taken⟩ := text.2
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at taken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, timer, _⟩ := taken
  have clock : textOutput.now = textInput.now := by rw [shape]
  have rtt : textOutput.rtt = textInput.rtt := by rw [shape]
  rw [timer, clock, rtt]
  exact armed

section ActualReceiver

open TcpProtoSpec.HostForm

variable {M Rw Ow : Type} {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M B E Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "rR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "rM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- An actual established receive slot supplies the text phase's physical bounds. -/
private theorem receiver_inputs {c : conn.Conn B E}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (established : c.state = .Established) :
    RingWf (bufLaw laws) c.recv_buffer ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))) ∧
    c.recv.next.val ≤ c.recv.edge.val ∧ c.recv.edge.val < seq.LIMIT.val := by
  have ring := (rows.slot_wf at_ c slot).recv_ring
  have early := (rows.slot_wf at_ c slot).early_runs
  have live := (rows.slot_wf at_ c slot).connected
  have four : HasFourTuple c.state := by rw [established]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nextEdge, _, _, edgeLimit, _⟩ := live four
  exact ⟨ring, early, nextEdge, by omega⟩

/-- An advancing partial ACK stays armed through the actual full text continuation,
with intentional CLOSE and TIME-WAIT clearing retained as separate alternatives. -/
theorem ack_stage_established_timer
    {c afterAck final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (established : c.state = .Established) (_fresh : c.recv.fin = false)
    (run : arrive.Conn.arrive_open_general_with bR bM rR rM c sg bytes sack sack_len ce = ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false) (passed : ChecksPass bR bM rR rM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (fits : sg.at.val + sg.text.val ≤ bytes.length)
    (noReopen : afterAck.reopen.from_tw = false) :
    AckRtoArmed c final ∨
    (final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) ∨
    (final.state = .Closed ∧ final.timers.retransmit = seq.FAR) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨selected, step, actual, ackRun, ackLift, _, inside, armedAfter, _, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec
      bR bM rR rM (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (by have := env.max_lim; omega)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [advanced] at ackRun
  obtain ⟨rfl, rfl⟩ := ok_pair_inj ackRun
  rw [lifted] at ackLift
  obtain rfl := TcpLayerArrive.ok_inj ackLift
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by omega
  obtain ⟨afterSound, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRecv,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, transitions⟩ := inside range
  have afterState : afterAck.state = .Established := by
    let done : Bool := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
    change (done = false → _) ∧ (done = true → _) at transitions
    cases hd : done with
    | false => exact (transitions.1 hd).2.1.trans established
    | true =>
      have other := (transitions.2 hd).2.2.2
      exact (other (by rw [established]; intro impossible; cases impossible) (by rw [established]; intro impossible; cases impossible)
        (by rw [established]; intro impossible; cases impossible)).2.1.trans established
  have bound : afterAck.recv.next.val < seq.LIMIT.val := by rw [afterRecv]; exact env.next_lim
  have retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row := by
    intro selected chosen row chosenRun chosenLift
    rw [advanced] at chosenRun
    obtain ⟨rfl, rfl⟩ := ok_pair_inj chosenRun
    rw [lifted] at chosenLift
    obtain rfl := TcpLayerArrive.ok_inj chosenLift
    exact armedAfter
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, inputRecv, inputState,
    finalState, inputRing, inputEarly, _, inputSound, inputReopen, finalHold⟩ := ack_stage_text_retransmit_with_frame retained run notReset notMissing
      passed notSyn hasAck advanced lifted increased notFull
      (by rw [afterState]; intro impossible; cases impossible) (by rw [afterState]; intro impossible; cases impossible) bound
  obtain ⟨afterRing, afterEarly⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage
    bR bM rR rM c afterAck sg sack sack_len advanced
  have ringFrame := inputRing.trans afterRing
  have earlyFrame := inputEarly.trans afterEarly
  obtain ⟨ring, early, nextEdge, edgeLimit⟩ := receiver_inputs rows slot established
  have recv : textInput.recv = c.recv := inputRecv.trans afterRecv
  obtain ⟨textClock, textRtt, _, effect⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame
      bR bM rR rM (bufLaw laws) (runsLaw laws) (Or.inl (inputState.trans afterState)) (inputSound afterSound)
      (by rw [ringFrame]; exact ring) (by rw [recv, ringFrame, earlyFrame]; exact early)
      (by rw [recv]; exact nextEdge) (by rw [recv]; exact edgeLimit) fits textRun
  rw [finalState]
  rcases effect with same | cleared
  · left
    have textHold := congrArg conn.EcnState.timer_hold
      (TcpLayerSackEcn.arrive_text_ecn_eq bR bM rR rM textInput textOutput sg bytes
        (inputReopen.trans noReopen) textRun)
    unfold AckRtoArmed
    rw [timer, clock, rtt, same, textClock, textRtt, finalHold, textHold]
    exact armed
  · exact absurd (inputState.trans afterState) cleared.1

/-- A live output outside TIME-WAIT retains an armed retransmission timer. -/
theorem ack_stage_established_live_timer
    {c afterAck final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (established : c.state = .Established) (fresh : c.recv.fin = false)
    (run : arrive.Conn.arrive_open_general_with bR bM rR rM c sg bytes sack sack_len ce = ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false) (passed : ChecksPass bR bM rR rM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (fits : sg.at.val + sg.text.val ≤ bytes.length)
    (noReopen : afterAck.reopen.from_tw = false)
    (live : final.state ≠ .Closed) (notTimeWait : final.state ≠ .TimeWait) :
    AckRtoArmed c final := by
  rcases ack_stage_established_timer rows slot env established fresh run notReset notMissing passed
      notSyn hasAck advanced lifted increased notFull fits noReopen with armed | ⟨waiting, _⟩ | ⟨closed, _⟩
  · exact armed
  · exact False.elim (notTimeWait waiting)
  · exact False.elim (live closed)

end ActualReceiver

#print axioms ack_stage_established_live_timer
#print axioms ack_stage_established_timer
#print axioms ack_stage_text_retransmit_with_frame
#print axioms ack_stage_post_fin_retransmit
#print axioms text_open_post_retransmit
#print axioms ack_stage_text_retransmit
end TcpLayerTopDataGeneralClassifyRun
