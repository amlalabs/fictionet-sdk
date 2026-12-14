import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.SynRecvGoStepOf
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.CrossingTaken
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Backoff
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Idle
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2.Listen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Reads
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Recovery
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Rows
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Awaited
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.SynRecvArmProcessTakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.SynRecvSentQuietRoute
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.DefQuiet.SynRecvUnsentDeferredWaitingCarriedOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.R2
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

/-! # The carried SYN-RECEIVED arrival

`synRecv_matched_plus`: the matched `SYN-RECEIVED` transport arrival over the carried
relation (`ArriveOblPlus`), composed from one lemma per route of
`TcpLayerTopAssemblyDischarges.connected_synRecv_crossing_plus_joined`, plus the records
of the processed row (`SynRecvGoRowRecords`, `TcpLayerTopRowsInvPlusArriveSynRecvGoRows`).

Route split (as in `connected_synRecv_crossing_plus_joined`):
* SYN,ACK unsent (`SND.MAX <= ISS`), wake due: `paced`, `held_future`, `r2`,
  `deferred_waiting`, `calm`; wake not due: `unsent_quiet`.
* SYN,ACK sent, wake due: the branches of `Tcp.tick_row_for_take`
  (`synRecv_due_tick_plus`; route 9, the return to a saved TIME-WAIT, is gone with the
  same-slot reopen): idle close, R2 passive return to LISTEN, R2 active abort,
  RTO backoff, calm.
* SYN,ACK sent, wake not due (`synRecv_dispatch_crossing`): `quiet` (crossing not
  awaited), `crossing` (awaited).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **The records of the processed SYN-RECEIVED row.** The premises of
`TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep`; given the `ProcOut` its producer
returns, the processed row meets `RowRecords` against the record's new last incarnation
(as `TcpLayerTopRowsInvPlusArriveOpenData.OpenGoRowRecords` for an open row). -/
def SynRecvGoRowRecords (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce
      (TcpEffect.rowSynOffer row sg) = ok (reply, c') →
    -- The run as the classifier read it: `arrive_open_general_with` with the decoded SACK
    -- blocks and the CE bit it honors (`arrive_open_with_synReceived_spec`).
    (ce' = true → ce = true) →
    (row.incarnation.agreed.ecn = .On → ce' = ce) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go) →
    reply = .None →
    -- the segment as the row reads it
    TcpLayerTopDataGeneralRxBridge.SegRel sg seg →
    ∀ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (rest : List (CallsEv Msg))
      (inc' : Inc Msg) (urg : Option Nat),
    ProcOut mem laws config key cookieKey deviceMtu
      ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed })
      cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ row c' init inc
      (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .process ceHon q samp) segIn.ip rest inc' urg →
    RowRecords deviceMtu (runsLaw laws) c' inc'

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute` over the carried relation: every
matched `SYN-RECEIVED` transport arrival whose row meets `cond` meets `ArriveOblPlus`. -/
def SynRecvRoutePlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (cond : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived → cond row →
    TcpEffect.V6Device net deviceMtu →
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

/-- The prepare totality every route reads (`prepareTotalPlus` of the top theorem). -/
abbrev PrepareTotalPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
    ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')

/-! ## The processed row's records -/

/-- Route 1: the records of the processed SYN-RECEIVED row (`TcpLayerTopRowsInvPlusArriveSynRecvGoRows`). -/
theorem synRecvGoRowRecords : (SynRecvGoRowRecords cookieKey deviceMtu) :=
  TcpLayerTopRowsInvPlusArriveSynRecvGoRows.goRowRecords_of
    TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery.goRowRecovery
    TcpLayerTopRowsInvPlusArriveSynRecvGoReads.goRowReads

/-! ## SYN,ACK unsent (`SND.MAX <= ISS`) -/

/-- A selected SYN-RECEIVED row holds no ECN pacing timer (`RowReads.syn_recv_unheld`). -/
theorem synRecv_selected_unheld {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {slot : Usize}
    {row : conn.Conn Bf Rn} (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) : row.ecn.timer_hold = false := by
  obtain ⟨_, _, rowsP, _, _⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have bounds := (rowsP.1.slot_wf slot row selected).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, last, _⟩ := bounds four
  exact (rowsP.reads selected last).syn_recv_unheld state

/-- The wake of a selected SYN-RECEIVED row is its retransmission or user-timeout deadline:
no delayed ACK, persist or 2 MSL timer runs (`RowReads.syn_timers_quiet`,
`NotBeforeInv.time_wait_only`) and the keep-alive deadline is FAR outside ESTABLISHED,
CLOSE-WAIT and FIN-WAIT-2 (`NotBeforeInv.idle_deadlines_exact`). Before the SYN,ACK goes
(SND.MAX <= ISS) the user timeout is FAR too: nothing is outstanding and no probe is
unanswered. -/
theorem synRecv_selected_wake {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {slot : Usize}
    {row : conn.Conn Bf Rn} (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) :
    row.timers.wake.val = min row.timers.retransmit.val (min seq.FAR.val row.user_timeout_at.val) ∧
      (row.send.max.val ≤ row.send.iss.val → row.user_timeout_at.val = seq.FAR.val) := by
  obtain ⟨_, _, rowsP, hNB, _⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have bounds := (rowsP.1.slot_wf slot row selected).connected
  have hwf := bounds four
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, last, _⟩ := id hwf
  obtain ⟨ack, per, prb⟩ := (rowsP.reads selected last).syn_timers_quiet (Or.inr state)
  have tw := (hNB.time_wait_only slot row selected (by simp [ClosingTimerInactive, state])).1
  have wk := hNB.timers_wake_eq slot row selected
  have d := hNB.idle_deadlines_exact slot row selected
  have kaFar : row.keep_alive_at.val = seq.FAR.val := by
    cases hI : row.idle
    · rw [(d.2.2.1 hI).1]
    · rw [(d.2.2.2.1 hI).1]; unfold keepAliveDeadline; simp [state]
  rw [ack, per, tw, d.1, kaFar] at wk
  refine ⟨by omega, fun unsent => ?_⟩
  cases hI : row.idle
  · rw [(d.2.2.1 hI).2.1]
  · rw [(d.2.2.2.1 hI).2]
    have h1 := hwf.iss_le_una; have h2 := hwf.una_le_next; have h3 := hwf.next_le_max
    have hu : ¬ row.send.una.val < row.send.max.val := by omega
    unfold userTimeoutDeadline
    simp [state, hu]
    intro _ _ _ h2
    rw [prb] at h2
    simp at h2

/-- Route 2 (unsent, paced): never reached, a SYN-RECEIVED row holds no pacing timer. -/
theorem synRecv_unsent_paced_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .None) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond v6ev
  have clear := synRecv_selected_unheld H selected state
  rw [cond.2.2.2.1] at clear
  cases clear

/-- Route 3 (unsent, held future): never reached, a SYN-RECEIVED row holds no pacing timer. -/
theorem synRecv_unsent_held_future_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond v6ev
  have clear := synRecv_selected_unheld H selected state
  rw [cond.2.2.2.1] at clear
  cases clear

/-- Route 4 (unsent, R2): the retry limit is reached
(`TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.synRecv_unsent_r2_plus`). -/
theorem synRecv_unsent_r2_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock)) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
        (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)) :=
  TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.synRecv_unsent_r2_plus H prepareTotal unheld heldExpiry

/-- Route 5 (unsent, deferred waiting): a retry below the limit
(`synRecv_unsent_deferred_waiting_carried_of`). -/
theorem synRecv_unsent_deferred_waiting_carried {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
        ¬ (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)) := by
  have prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) := fun positive =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel positive
      (prepareTotal now H)
  exact TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet.synRecv_unsent_deferred_waiting_carried_of
    H prepare prepareTotal deferred

/-- Route 6 (unsent, calm): the retransmission timer is not due
(`arrive_synRecv_unsent_calm_plus`). -/
theorem synRecv_unsent_calm_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond v6ev
  obtain ⟨unsent, ⟨due, finite⟩, calm⟩ := cond
  obtain ⟨wake, ut⟩ := synRecv_selected_wake H selected state
  have ut' := ut unsent
  have fin : row.timers.wake.val < seq.FAR.val := finite
  exact absurd ⟨by omega, by omega⟩ calm

/-- Route 7 (unsent, wake not due): no tick (`synRecv_unsent_quiet_selected_plus`). -/
theorem synRecv_unsent_quiet_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state quiet v6ev
  have prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) := fun positive =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel positive
      (prepareTotal now H)
  exact (TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet.synRecv_unsent_quiet_selected_plus H prepare
    proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast syns ignore
    find selected state quiet).elim TcpLayerTopRowsInvPlusArriveSynRecv.TakenArriveOblPlus.toArriveOblPlus
    (fun offered => offered.2.2.2)

/-! ## SYN,ACK sent, wake due: the branches of `Tcp.tick_row_for_take` -/

/-- The tick's idle / user-timeout close test at `eff` (`synRecv_due_tick_plus`, branch 1). -/
def IdleCloseDue (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
    TcpLayerTopTimersTickRow.idleUtAtFar row eff

/-- The tick's retransmission-timer test at `eff`. -/
def RetransmitDue (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val

/-- A sent `SYN-RECEIVED` row whose wake is due. -/
def SentDue (s : Tcp M Bf Rn Rw Ow) (now : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val < row.send.max.val ∧
    (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)

/-- Route 8 (sent, due, branch 1): idle / user-timeout close. -/
theorem synRecv_due_idle_close_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ IdleCloseDue row (effNow s now)) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueIdle.synRecv_due_idle_close_plus H prepareTotal

/-- Route 10 (sent, due, branch 3): R2 passive return to LISTEN. -/
theorem synRecv_due_r2_listen_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now) ∧
        TcpLayerReturnsToListen.returnsToListen row = true) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen.synRecv_due_r2_listen_plus H prepareTotal

/-- Route 11 (sent, due, branch 4): R2 abort of a row that does not go back to LISTEN. -/
theorem synRecv_due_r2_abort_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now) ∧
        ¬ TcpLayerReturnsToListen.returnsToListen row = true) :=
  TcpLayerTopRowsInvPlusArriveSynRecvDueR2.synRecv_due_r2_abort_plus H prepareTotal

/-- The classifier's outcome on a sent row the run did not mark, over the carried relation:
the arms of `TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_of_outcome_plus`, the processed
ACK through `SynRecvGoRowRecords`. -/
theorem outcomeTakenPlus (goRecords : (SynRecvGoRowRecords cookieKey deviceMtu)) :
    (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus cookieKey deviceMtu) := by
  unfold TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hseg_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hsegrel hopen hce' hceOn
    hgen hO hsent hnotCross hdisc
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 :=
    (hRowsPlus.reads hslot hlastR).synrecv_max hsr
  exact TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_of_outcome_plus F H hR hRowsPlus hNB
    hDue hslot hsr sendMax hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast hseg_hdr
    hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hsegrel hopen hce' hceOn hgen hO
    (TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of
      TcpLayerTopHandshakeSynRecvDuePlus.synRecvGoStepSyn_discharge)
    goRecords hsent hnotCross hdisc

/-- The marked crossing SYN,ACK over the carried relation
(`TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.crossingTakenPlus`). -/
theorem crossingTakenPlus : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus cookieKey deviceMtu) :=
  TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.crossingTakenPlus

/-- Route 12 (sent, due, branch 5): RTO backoff; the row stays SYN-RECEIVED and the
arrival is dispatched as on a row not due (`synRecv_due_backoff_route`). -/
theorem synRecv_due_backoff_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (SynRecvGoRowRecords cookieKey deviceMtu)) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        RetransmitDue row (effNow s now) ∧
        ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr cond v6ev
  obtain ⟨⟨hsent, hwake_le, hwake_lt⟩, hidle, hret, hr2⟩ := cond
  exact TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.synRecv_due_backoff_route H prepareTotal
    (outcomeTakenPlus goRecords) crossingTakenPlus proto dg src dst net bytes decoded sy slot row
    haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr hsent hwake_le hwake_lt hidle hret hr2

/-- Route 13 (sent, due, branch 6): calm tick; the row stays SYN-RECEIVED and the arrival
is processed. -/
theorem synRecv_due_calm_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (_prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (_goRecords : (SynRecvGoRowRecords cookieKey deviceMtu)) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => SentDue s now row ∧ ¬ IdleCloseDue row (effNow s now) ∧
        ¬ RetransmitDue row (effNow s now)) := by
  intro _ _ _ _ _ _ _ _ slot row _ _ _ _ _ _ _ _ selected state cond v6ev
  obtain ⟨⟨_, due, finite⟩, idle, calm⟩ := cond
  obtain ⟨wake, -⟩ := synRecv_selected_wake H selected state
  have fin : row.timers.wake.val < seq.FAR.val := finite
  have eff := TcpLayerStepClock.effNow_val s now
  unfold IdleCloseDue at idle
  unfold RetransmitDue at calm
  rw [eff] at idle calm
  by_cases hr : row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · exact absurd hr calm
  · exact absurd (Or.inl ⟨by omega, by omega⟩) idle

/-! ## SYN,ACK sent, wake not due (`synRecv_dispatch_crossing`) -/

/-- Route 14 (sent, quiet): no crossing SYN,ACK awaited; the classifier's outcome
(`synRecv_of_outcome`), the processed ACK through `SynRecvGoRowRecords`. -/
theorem synRecv_sent_quiet_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (SynRecvGoRowRecords cookieKey deviceMtu)) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        row.incarnation.send_cold.crossing ≠ .Awaited) :=
  fun proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond _ =>
    TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_sent_quiet_route H prepareTotal
      goRecords proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond

/-- Route 15 (sent, crossing): a crossing SYN,ACK awaited (`crossing_syn_ack`: marked,
`crossingTakenPlus`; not marked, `outcomeTakenPlus`). -/
theorem synRecv_sent_crossing_carried {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (goRecords : (SynRecvGoRowRecords cookieKey deviceMtu)) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        row.incarnation.send_cold.crossing = .Awaited) :=
  fun proto dg src dst net bytes decoded sy slot row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond _ =>
    TcpLayerTopRowsInvPlusArriveSynRecvSentAwaited.synRecv_sent_awaited_route H prepareTotal
      (outcomeTakenPlus goRecords) crossingTakenPlus proto dg src dst net bytes decoded sy slot row
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 cond

/-! ## The composition -/

/-- **The matched `SYN-RECEIVED` arrival over the carried relation.** The route split of
`connected_synRecv_crossing_plus_joined`, each route its carried lemma. -/
theorem synRecv_matched_plus
    (prepareTotal : PrepareTotalPlus mem laws config key cookieKey deviceMtu)
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    SynRecvRoutePlus mem laws config key cookieKey deviceMtu s l h now (fun _ => True) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state _ v6ev
  have goRecords : (SynRecvGoRowRecords cookieKey deviceMtu) := (synRecvGoRowRecords (cookieKey := cookieKey) (deviceMtu := deviceMtu))
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    have unsent : row.send.max.val ≤ row.send.iss.val := Nat.le_of_not_gt sent
    by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
    case neg =>
      exact synRecv_unsent_quiet_carried H prepareTotal proto dg src dst net bytes decoded sy slot
        row addresses network datagram decode unicast syns ignore find selected state
        ⟨unsent, wake⟩ v6ev
    by_cases retry : row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    case neg =>
      exact synRecv_unsent_calm_carried H prepareTotal proto dg src dst net bytes decoded sy slot
        row addresses network datagram decode unicast syns ignore find selected state
        ⟨unsent, wake, retry⟩ v6ev
    by_cases held : row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧
          ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))
    · obtain ⟨hold, noHandoff | future⟩ := held
      · exact synRecv_unsent_paced_carried H prepareTotal proto dg src dst net bytes decoded sy
          slot row addresses network datagram decode unicast syns ignore find selected state
          ⟨unsent, wake, retry, hold, noHandoff⟩ v6ev
      · exact synRecv_unsent_held_future_carried H prepareTotal proto dg src dst net bytes decoded
          sy slot row addresses network datagram decode unicast syns ignore find selected state
          ⟨unsent, wake, retry, hold, future⟩ v6ev
    by_cases retryLimit : 3 ≤ row.retrans.retransmissions.val ∧
        row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val
    · exact synRecv_unsent_r2_carried H prepareTotal unheld heldExpiry proto dg src dst net bytes
        decoded sy slot row addresses network datagram decode unicast syns ignore find selected
        state ⟨unsent, wake, retry, held, retryLimit⟩ v6ev
    · exact synRecv_unsent_deferred_waiting_carried H prepareTotal deferred proto dg src dst net
        bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨unsent, wake, retry, held, retryLimit⟩ v6ev
  by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
  case neg =>
    by_cases crossing : row.incarnation.send_cold.crossing = .Awaited
    · exact synRecv_sent_crossing_carried H prepareTotal goRecords proto dg src dst
        net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨sent, wake, crossing⟩ v6ev
    · exact synRecv_sent_quiet_carried H prepareTotal goRecords proto dg src dst
        net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
        selected state ⟨sent, wake, crossing⟩ v6ev
  have due : SentDue s now row := ⟨sent, wake⟩
  by_cases idle : IdleCloseDue row (effNow s now)
  · exact synRecv_due_idle_close_carried H prepareTotal proto dg src dst net bytes decoded sy slot
      row addresses network datagram decode unicast syns ignore find selected state ⟨due, idle⟩ v6ev
  by_cases ret : RetransmitDue row (effNow s now)
  case neg =>
    exact synRecv_due_calm_carried H prepareTotal goRecords proto dg src dst net
      bytes decoded sy slot row addresses network datagram decode unicast syns ignore find selected
      state ⟨due, idle, ret⟩ v6ev
  by_cases r2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now)
  case neg =>
    exact synRecv_due_backoff_carried H prepareTotal goRecords proto dg src dst
      net bytes decoded sy slot row addresses network datagram decode unicast syns ignore find
      selected state ⟨due, idle, ret, r2⟩ v6ev
  by_cases passive : TcpLayerReturnsToListen.returnsToListen row = true
  · exact synRecv_due_r2_listen_carried H prepareTotal proto dg src dst net bytes decoded sy slot
      row addresses network datagram decode unicast syns ignore find selected state
      ⟨due, idle, ret, r2, passive⟩ v6ev
  · exact synRecv_due_r2_abort_carried H prepareTotal proto dg src dst net bytes decoded sy slot
      row addresses network datagram decode unicast syns ignore find selected state
      ⟨due, idle, ret, r2, passive⟩ v6ev

end TcpLayerTopRowsInvPlusArriveSynRecvJoin
