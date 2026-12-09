import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.TakeGeneral.SameStep
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.FinishListenerAccept
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.ArrivePhase3TimeWaitLiveRecords
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Room
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenTick.Records
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Rel.TickReturnListenRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ReturnsToListen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends below_transport_eq find_for_congr_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

open TcpLayerArrive (ok_inj)


variable {M Bf Rn Rw Ow : Type}

private theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-- Generalization of `TcpLayerTopCloseArriveDue.time_wait_next_listener` to any
4-tuple connection state (including `SYN-RECEIVED`): a second `find_for` match
after the selected slot closes must be a listener in a different slot. -/
theorem synRecv_next_listener
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i j : Usize} {old closed listener : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (rows : RowsInv mem laws config key s cs l) (frame : TickFrame mem s after i)
    (oldSlot : SlotSome mem s i old) (oldFour : HasFourTuple old.state)
    (closedSlot : SlotSome mem after i closed) (closedState : closed.state = .Closed)
    (nextSlot : SlotSome mem after j listener)
    (before : Tcp.find_for mem s net source destination = ok (some i))
    (next : Tcp.find_for mem after net source destination = ok (some j)) :
    j ≠ i ∧ listener.state = .Listen := by
  obtain ⟨count, countRead, inside, oldRead⟩ := oldSlot
  have oldSlot' : SlotSome mem s i old := ⟨count, countRead, inside, oldRead⟩
  obtain ⟨afterCount, afterRead, afterInside, closedRead⟩ := closedSlot
  have closedSlot' : SlotSome mem after i closed := ⟨afterCount, afterRead, afterInside, closedRead⟩
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net source destination
  rw [before] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨first, firstSlot, firstMatch⟩ := found i rfl
  have firstEq := slot_row_eq firstSlot oldSlot'
  subst first
  have oldMatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn old net source destination := by
    rcases firstMatch with connection | listen
    · exact connection
    · have st := listen.1.1
      rw [st] at oldFour
      exact False.elim oldFour
  obtain ⟨r, read, found, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after afterCount afterRead
      net source destination
  rw [next] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨second, secondSlot, secondMatch⟩ := found j rfl
  have secondEq := slot_row_eq secondSlot nextSlot
  subst second
  have different : j ≠ i := by
    intro equal
    subst j
    have same := slot_row_eq closedSlot' nextSlot
    subst listener
    rcases secondMatch with connection | listen
    · have four := connection.1
      rw [closedState] at four
      exact four
    · have st := listen.1.1
      rw [closedState] at st
      cases st
  refine ⟨different, ?_⟩
  rcases secondMatch with connection | listen
  · have matchedEnds : ∀ row : conn.Conn Bf Rn,
        TcpLayerTopHandshakeSpecs.MatchesPeerConn row net source destination →
        ends_of net source destination = ok row.ends := by
      intro row matched
      obtain ⟨_, localPort, remotePort, sameNetwork⟩ := matched
      apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ remotePort.symm localPort.symm
      cases rowsNet : row.ends.network <;> cases net <;> simp only [rowsNet, NetMatches] at sameNetwork ⊢
      all_goals exact ⟨sameNetwork.2.symm, sameNetwork.1.symm⟩
    have endsOld := matchedEnds old oldMatch
    have endsNext := matchedEnds listener connection
    rw [endsOld] at endsNext
    exact False.elim (rows.unique_tcb i j old listener (Ne.symm different) oldSlot'
      ((frame.slotSome_iff_of_ne different).mp nextSlot) oldMatch.1 connection.1
      (Result.ok_injective endsNext))
  · exact listen.1.1

/-- If a tick leaves slot `slot` in a 4-tuple state (`SynReceived` or `TimeWait`)
with the same `ends`, `find_for` on `after` still selects `slot`. -/
theorem find_for_after_same_ends
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (rowsAfter : RowsInv mem laws config key after cs' l')
    (oldSlot : SlotSome mem s slot row) (oldFour : HasFourTuple row.state)
    (newSlot : SlotSome mem after slot current) (newFour : HasFourTuple current.state)
    (sameEnds : current.ends = row.ends)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    Tcp.find_for mem after net sp dp = ok (some slot) := by
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  have hmc1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn current net sp dp :=
    ⟨newFour, by rw [sameEnds]; exact hmc0.2.1, by rw [sameEnds]; exact hmc0.2.2.1,
      by rw [sameEnds]; exact hmc0.2.2.2⟩
  have newSlot' := newSlot
  obtain ⟨count', countRead', _, _⟩ := newSlot'
  obtain ⟨res1, hres1, hsome1, hnone1⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count' countRead' net sp dp
  cases res1 with
  | none =>
    exact False.elim ((hnone1 rfl slot current newSlot).1 hmc1)
  | some j =>
    by_cases hji : j = slot
    · subst hji; exact hres1
    · exfalso
      obtain ⟨rj, hsj, hmj⟩ := hsome1 j rfl
      rcases hmj with hcj | hlj
      · exact rowsAfter.unique_tcb j slot rj current hji hsj newSlot hcj.1 newFour
          (matched_conn_ends_eq hcj hmc1)
      · exact hlj.2 slot current newSlot hmc1

private def BoundMatches (b : conn.Bound) (net : fictionet_proto_tcp.segment.Network) : Prop :=
  match b, net with
  | .Any, _ => True
  | .V4 a, .V4 _ d => a = d
  | .V6 a, .V6 _ d => a = d
  | _, _ => False

private theorem bound_matches_net_of_local {B E : Type} {row : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {netI : TcpProtoSpec.Network}
    (hbl : ∀ a, boundToAddr row.bound = some a → netI.localAddress = a)
    (hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv))
    (hnetM : match row.ends.network, net with
      | .V4 l r, .V4 s d => l = d ∧ r = s
      | .V6 l r, .V6 s d => l = d ∧ r = s
      | _, _ => False) :
    BoundMatches row.bound net := by
  unfold BoundMatches
  cases hb : row.bound with
  | Any => trivial
  | V4 a =>
    have ha : netI.localAddress = .v4 a.bv := hbl (.v4 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv32_inj l a).mp hbv
      cases net with
      | V4 src dst => exact hl.symm.trans hnetM.1
      | V6 _ _ => exact False.elim hnetM
    | V6 _ _ => rw [hrn] at ha; cases ha
  | V6 a =>
    have ha : netI.localAddress = .v6 a.bv := hbl (.v6 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 _ _ => rw [hrn] at ha; cases ha
    | V6 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv128_inj l a).mp hbv
      cases net with
      | V4 _ _ => exact False.elim hnetM
      | V6 src dst => exact hl.symm.trans hnetM.1

/-- If an R2 passive return leaves slot `slot` in `LISTEN` (with the same
`local_port` and `bound`), its row takes the segment on `after`: it listens on the
segment's port and binding, and no row holds the segment's connection. (Another
row may listen on the port too; `take_general` keeps the selected slot when the
tick leaves it open.) -/
theorem listenerTakes_after_return_listen
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (readsBefore : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsBefore : RowsInv mem laws config key s cs l)
    (frame : TickFrame mem s after slot)
    (oldSlot : SlotSome mem s slot row)
    (oldSr : row.state = .SynReceived) (oldPassive : row.opened = conn.Opened.Passive)
    (newSlot : SlotSome mem after slot current) (newListen : current.state = .Listen)
    (samePort : current.ends.local_port = row.ends.local_port)
    (sameBound : current.bound = row.bound)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    TcpLayerTopHandshakeSpecs.ListenerTakes mem after current net sp dp := by
  have oldFour : HasFourTuple row.state := by rw [oldSr]; trivial
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  obtain ⟨inc, hlast, hrm, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsBefore oldSlot oldFour
  have hmem : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? hlast
  obtain ⟨netI, hnetI, _, htrace⟩ :=
    (readsBefore.1 (slotRecordId slot row) hrm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hopen := TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htrace
  have hbl := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hrm oldSr oldPassive
    netI (entries inc.log) (List.Sublist.refl _) hopen
  have hpairEq := hrm.pair_eq oldFour
  have hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv) := by
    rw [← hpairEq] at hnetI
    unfold endsToPair at hnetI
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
    | V6 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
  have hbm : BoundMatches current.bound net := by
    rw [sameBound]
    exact bound_matches_net_of_local hbl hloc hmc0.2.2.2
  have hml1 : TcpLayerTopHandshakeSpecs.MatchesPeerListen current net dp :=
    ⟨newListen, by rw [samePort]; exact hmc0.2.1, hbm⟩
  refine ⟨hml1, fun j other hsj hcj => ?_⟩
  by_cases hji : j = slot
  · subst hji
    obtain rfl := slot_row_eq hsj newSlot
    have four := hcj.1
    rw [newListen] at four
    exact four
  · have hsj_before : SlotSome mem s j other := (frame.slotSome_iff_of_ne hji).mp hsj
    exact rowsBefore.unique_tcb j slot other row hji hsj_before oldSlot hcj.1 oldFour
      (matched_conn_ends_eq hcj hmc0)

/-- Helper: from `¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)`, recover
`t = seq.FAR ∨ eff.val < t.val`. -/
private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

/-- Invert `(tcpTakes mem).arrive` on a decoded unicast transport segment
targeting a non-`Established` row to recover `a = .Done` and `Tcp.take_general`. -/
theorem arrive_take_unicast_inv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after final_after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn} {a : fictionet_core.layer.Arrival Ab Rf}
    (hRel : TcpTopRel mem laws config key after l' h)
    (hclk : after.clock = eff)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hfind : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem after slot current) (hnotEst : current.state ≠ .Established)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (harr : (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) = ok (a, final_after)) :
    a = .Done ∧ ∃ res after0, TcpRowsEquiv mem after0 after ∧
      Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after) := by
  obtain ⟨facts, addressGroup⟩ := Bool.or_eq_false_iff.mp hunicast
  obtain ⟨directed, _⟩ := Bool.or_eq_false_iff.mp facts
  have link : dg.link = .Unicast := by cases hl : dg.link <;> simp [hl] at hunicast ⊢
  have readSource : (if dg.source_directed_broadcast || dg.source_anycast
      then ok Syns.Ignored else ok Syns.Taken) = ok sy := by
    rw [TcpLayerHost.syns_of_eq dg, link, directed] at hsy
    by_cases invalid : (dg.source_directed_broadcast || dg.source_anycast) = true <;>
      simpa [invalid] using hsy
  have same : { dg with link := .Unicast } = dg := by rw [← link]
  have htake_eq :
      (tcpTakes mem).arrive after eff (.Upward (.Transport proto dg)) =
        ((if ce then Tcp.take_with_ce mem after net bytes sy true eff
          else Tcp.take mem after net bytes sy eff) >>= fun p => ok (.Done, p.2)) := by
    change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem after eff (.Upward (.Transport proto dg)) = _
    simp only [TcpEffect.Tcp.takes_arrive_eq]
    rw [TcpLayerHost.transport_network_readback dg src dst net haddr hnet]
    split
    · exfalso
      rename_i hlg
      split at hlg
      · rename_i ht; cases net <;> exact Bool.noConfusion (ht.symm.trans addressGroup)
      · cases hlg
    · rename_i net1 hlg
      split at hlg
      · cases hlg
      · obtain rfl := Option.some.inj hlg
        rw [link]; dsimp only
        rw [bind_ok, uncurry_apply_pair]
        rw [same, directed]
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
        rw [readSource, bind_ok, hce, bind_ok]
        cases ce with
        | true =>
          simp only [↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hbytes, bind_ok]
          congr 1
  have htake : a = .Done ∧ ∃ res,
      (if ce then Tcp.take_with_ce mem after net bytes sy true eff
       else Tcp.take mem after net bytes sy eff) = ok (res, final_after) := by
    rw [htake_eq] at harr
    obtain ⟨⟨r, s'⟩, htk, hok⟩ := bind_ok_inv harr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hok)
    exact ⟨rfl, r, htk⟩
  obtain ⟨ha, res, htk⟩ := htake
  obtain ⟨eff', after0, hstep', heq0, htg_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 eff net bytes sy ce decoded seg hRel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj
        obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        exact hnotEst)
      hrec_raw hseg_hdr
  have hstep_self : Tcp.step_clock mem after eff = ok (eff, after) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk
  rw [hstep_self] at hstep'
  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstep')
  have hclkEq : ({ after with clock := eff } : Tcp M Bf Rn Rw Ow) = after := by
    have hclk' : after.clock = eff := hclk
    cases after; simp only [Tcp.mk.injEq, true_and]; exact hclk'.symm
  rw [hclkEq] at heq0
  rw [htg_eq] at htk
  exact ⟨ha, res, after0, heq0, htk⟩

/-! ## Section 3: Universal open-tick lifters (`TakenArriveObl` and `0 < owed_len`) -/

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨final_after, suffix, harr_after, hRel_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv hobs_final hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rw [hclkAfter] at hAt_suf hOT_suf
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
    harr_s (by simpa only [answer] using hRel_s) hAt_suf hOT_suf

/-- When `0 < s.owed_len.val`, lift ANY `ArriveObl` (both `Taken` and `Offered`)
on the open-ticked host `after` back to `ArriveObl` on `s` when control-only
classification for a refused segment carries back to the original log. -/
theorem arriveObl_of_open_tick_owed_pos
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hcontrol :
      (tcpHostForm config.receive_bytes key).controlOnly (l ++ events)
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hobl : ArriveObl mem laws config key after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rcases hbranch with ⟨suffix, hRel_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, hctrl, suffix, hRel_off, hAt_off, hOT_off⟩
  · have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
      harr_s (by simpa only [answer] using hRel_s') hAt_suf hOT_suf
  · have hRel_s' := tcpTopRel_of_rowsEquiv hobs_final hRel_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hcontrol hctrl,
      events ++ suffix, by simpa only [← List.append_assoc] using hRel_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t ht
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t ht
      · exact hAt_off ev h2 t ht
    · rw [← heff_clk]
      intro hrec
      simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨r1, deadlines, rfl, rearmed⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change deadlines.user_timeout_at.val = row.user_timeout_at.val
    rw [rearmed.user_timeout_val, hUtExact rearmed.idle_on]
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> simp only [userTimeoutDeadline, TcpEffect.owedAckRow, hout, ↓reduceIte]

private theorem r1Marked_now {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.now = rowI.now := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem r1Marked_bound {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.bound = rowI.bound := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem runPre_of_slotInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  have hfr := hinv.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := (span_of_room a6)
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem synRecv_idle_not_due_after
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hsr1 : row1.state = .SynReceived)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4, -⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hsr1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

/-- Dispatch the five reachable branches of `Tcp.tick_row_for_take` on a
clock-stepped host `s0` holding a sent `SYN-RECEIVED` row with a due timer at
`eff = s0.clock` (`TickRecordInputsCs` form). Never touches `TickDeferredReceipt` or `TickEcnRelease`. -/
theorem synRecv_arrival_due_tick_cs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current := by
  subst hclk
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (hsr.symm.trans waiting))
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨hcl_true, out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw,
          noOrphan, Or.inl hidle⟩)) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads', rows',
      nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x),
        TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible hNB hslot
          (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from hsr])⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : TcpLayerTopTimersTickRtoShape.RtoR2Hit row s0.clock
      · have hretDue : TcpLayerTopTimersTickReturnRun.ReturnDue row s0.clock :=
          { syn_received := hsr, wake_due := ⟨hwake.1, hwake.2⟩, idle_kept := hnoIdle,
            retransmit_due := hret, outstanding := houtstanding, r2_hit := hr2 }
        by_cases hpassive : TcpLayerReturnsToListen.returnsToListen row = true
        · -- Branch 2: R2 passive return to LISTEN (keeps `.Listen` or closes on conflict).
          obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
            TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
              hRel hR hRows hNB hDue rfl hslot ⟨hretDue, hpassive⟩ (hinputs.2.1 hft houtstanding hr2).1 htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
          have hp := fun hft' hsyn => TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
          obtain ⟨_, _, _, _, _, hends, hstCases, cur', hslot', _, hkeep, _, _⟩ :=
            TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hpassive⟩
              (hinputs.2.1 hft houtstanding hr2).1 htick hp
          obtain rfl := (slot_row_eq hslot' currentSlot).symm
          cases hcl : closed with
          | true =>
            rw [hcl] at htick
            have hclSt := closedIff.mp hcl
            exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
              rows', nb', due', atNow, onTime', .closed cur hclSt⟩
          | false =>
            rw [hcl] at htick
            have hcurEq : cur = row1 := hkeep hcl
            have hlis : cur.state = .Listen := by rw [hcurEq]; exact hstCases
            have hwakeFar : cur.timers.wake = seq.FAR :=
              ((rows'.slot_wf slot cur currentSlot).listener hlis).1
            obtain ⟨rowI, rowR1, hk, hmark, hla⟩ :=
              TcpLayerTopTimersTickReturnRun.tick_return_listen_run
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row row1 s0.clock hle_now hpre ⟨hretDue, hpassive⟩ hrun0
            obtain ⟨_, row', _, hla', hrow', _, _, hfromTw, _⟩ :=
              TcpLayerTopTimersTickRto.passive_back_to_listen_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                rowR1
            have hr1eq : row1 = row' := ok_inj (hla.symm.trans hla')
            have hnowEq : cur.now = s0.clock := by
              rw [hcurEq, hr1eq, hrow']
              change rowR1.now = s0.clock
              rw [r1Marked_now hmark, idleKept_now hk]
            have hportEq : cur.ends.local_port = row.ends.local_port := by
              rw [hcurEq, hends]
            have hboundEq : cur.bound = row.bound := by
              rw [hcurEq, hr1eq, hrow']
              change rowR1.bound = row.bound
              rw [r1Marked_bound hmark]
              exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).bound
            exact ⟨false, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
              rows', nb', due', atNow, onTime',
              .listen cur hlis hnowEq hwakeFar hportEq hboundEq
                ((TcpLayerReturnsToListen.returnsToListen_iff row).mp hpassive).1
                (by rw [hcurEq, hr1eq, hrow']; exact hfromTw)⟩
        · -- Branch 3: R2 active abort (`closed = true`).
          have hnsr : ¬ (row.state = .SynReceived ∧
              TcpLayerReturnsToListen.returnsToListen row = true) := by
            rintro ⟨_, hsp⟩; exact hpassive hsp
          obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime'⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
              hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩ hret houtstanding hr2
              (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
          obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩
              hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
          have hcl_true : closed = true := by
            rw [hdirect.1, hrow1Cl]; rfl
          have hstCl : cur.state = .Closed := closedIff.mp hcl_true
          subst hcl_true
          exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, kept, reads',
            rows', nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 4: RTO backoff (stays `.SynReceived`).
        have hbranch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff row s0.clock :=
          { time_wait_not_due := hnotTw, wake_due := ⟨hwake.1, hwake.2⟩, idle_kept := hnoIdle,
            retransmit_due := hret, outstanding := houtstanding, r2_not_hit := hr2,
            orphan_not_due := noOrphan }
        obtain ⟨inc, hlast, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨out, _, _, _, currentSlot, kept, atNow, _, frame, onTime', cs', reads', rows',
          nb', due', _⟩ :=
          TcpLayerTopTimersTickRtoOk.tick_row_out_backoff hRel hR hRows hNB hDue hslot hmut hcs_last
            hbranch hrun0 htick (hinputs.1 hbranch init inc hcs_last).1
            (hinputs.1 hbranch init inc hcs_last).2
        obtain ⟨_, _, _, _, _, _, cur', currentSlot', closedIff, _⟩ := out
        obtain rfl := (slot_row_eq currentSlot' currentSlot).symm
        obtain ⟨backoffValues, backoffRun⟩ :=
          TcpLayerTopTimersTickRtoShape.tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hk := backoffRun.idle.kept
        have hut_r1 := backoffRun.idle.user_timeout_at
        have hack_s := backoffRun.ack_settled
        have hpers_s := backoffRun.persist_settled
        have hrow1_tail := backoffRun.result_row
        have hrt_val := backoffRun.effects.retry_deadline
        have hrto_val := backoffRun.effects.rto_doubled
        have fields := backoffRun.effects.host
        have keptParts := backoffRun.effects.preserved
        have hstSr : row1.state = .SynReceived := (keptParts .state (by decide)).trans hsr
        have hclosedF : closed = false := by
          cases closed with
          | false => rfl
          | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
        subst hclosedF
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = backoffValues.ack_at := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = backoffValues.persist_at := by rw [hrow1_tail]
          have hr2st : backoffValues.retransmit_row.state = .SynReceived := by
            have : row1.state = backoffValues.retransmit_row.state := by rw [hrow1_tail]
            rw [← this, hstSr]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inr hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).2
          rw [htf] at hf; cases hf.2
        exact ⟨false, after, row1, _, cs', htick, frame, currentSlot, kept, reads', rows',
          nb', due', atNow, onTime',
          .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩
    · -- Branch 5: Calm tick (stays `.SynReceived`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        exact ⟨hnotTw, (fun _ => ⟨hnoIdle.1, hnoIdle.2.1, hnoIdle.2.2, hret⟩), noOrphan⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, _, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hafterEq := hdirect.2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSr : row1.state = .SynReceived := hstEq.trans hsr
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
      subst hclosedF
      -- Extract `row1` shape from `output_tick_spec`.
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS.2
        ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl ⟨hwake.1, hwake.2⟩), hnotTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [keptIdleFields.timers_retransmit]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact keptIdleFields.send
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact keptIdleFields.timers_retransmit
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynReceived := keptIdleFields.state.trans hsr
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inr hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).2
        rw [htf] at hf; cases hf.2
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot,
        by simpa only [List.append_nil] using kept,
        by simpa only [List.append_nil] using hR,
        by simpa only [List.append_nil] using rows',
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩

/-! ## Section 5: Case A — Post-tick closed row (`closed = true`) -/

/-- Case A (`closed = true`): after the due `SYN-RECEIVED` tick closes `slot`,
dispatch either to the CLOSED-port path or to a redispatched listener. -/
theorem finish_synRecv_due_closed_case_of_control
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsr : row.state = .SynReceived)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hnow_le : callTime now ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key s0 cs0 (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_clk_now : Tcp.step_clock mem s0 now = ok (eff, s0) := by
    rw [TcpLayerStepClock.step_clock_of_le mem s0 now (by rw [hs0_clk_eq]; exact hnow_le), hs0_clk_eq]
  have hpublic_now : ∀ r final, Tcp.take_general mem s0 net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact hpublic r final (TcpLayerTakeGeneral.of_same_step mem hs0_clk_now hs0_clk htg)
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by rw [← heff_clk]; exact hOT
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    have hfour : HasFourTuple row.state := by rw [hsr]; trivial
    obtain ⟨_, listening⟩ := synRecv_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
        (seg.flags &&& arrive.ACK) = 0#u8 ∧
        ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))
    · exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now eff proto dg
        haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
        listenerSlot listening ignore hafter_clk heff_clk hRel_after hAt hOT hpublic_now
    · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := not_not.mp (fun h0 => ignore (.inl h0))
      have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨
          ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8) := by
        by_contra hnone
        simp only [not_or, not_and, not_not] at hnone
        by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
        · exact ignore (.inr ⟨noRst, hnone.1, .inl hsyn⟩)
        · exact ignore (.inr ⟨noRst, hnone.1, .inr (hnone.2 hsyn)⟩)
      have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index =
          ok (some listener) := by obtain ⟨_, _, _, r⟩ := listenerSlot; exact r
      have wouldReset : Tcp.row_would_owe_reset mem after index seg =
          ok ((seg.flags &&& arrive.ACK) != 0#u8) :=
        TcpLayerRowWouldOweReset.listen_eq mem readRow listening noRst
      have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
        decoded.options.mss readRow listening
      let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        decoded.options.mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin
      by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
          (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
      · obtain ⟨ends, readEnds, _, _, _⟩ :=
          TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port
            decoded.fields.destination_port
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
        rw [readRow] at readAgain
        obtain rfl := Result.ok_injective readAgain
        have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
          s0 net bytes sy ce eff eff decoded seg slot index s0 after listener back ends present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick found mutate readEnds
          ((seg.flags &&& arrive.ACK) != 0#u8) open_
          (fun _ => wouldReset) (fun _ => opening)).1 offered
        have control := hcontrol (by simp [noRst])
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s
          (fullBefore offered.1) hprepare control (hpublic _ _ take) hRel_after hAt' hOT'
      · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
            after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply offered
            refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
            rw [Slice.len_val]; exact same
          omega
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now eff proto dg
            haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
            listenerSlot listening noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
            hafter_clk heff_clk hRel_after hAt hOT hpublic_now
        · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
          have ⟨synSet, noFin⟩ : (seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8 := by
            rcases flagged with h1 | h2
            · exact absurd h1 ackSet
            · exact h2
          obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
            TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg hseg
          have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
            rw [stamps, Option.isSome_map]
          by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
          · exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet noFin usable hafter_clk heff_clk hRel_after
              hAt hOT hpublic_now
          · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
              have test := TcpLayerArrive.has_rst seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
              have test := TcpLayerArrive.has_syn seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have finBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
              have test := TcpLayerArrive.has_fin seg.flags
              rw [TcpLayerHas.has_eq] at test
              exact (Result.ok_injective test).symm
            have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
                TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
              rw [stampsPresent]
              unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
              by_contra no; exact usable (Bool.eq_false_iff.mpr no)
            have opens : open_ = true := by
              simp only [open_, resetBit, synBit, finBit, noRst, noFin, small, bne_iff_ne.mpr synSet]; rfl
            exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now eff proto dg
              haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk_now hfind_s0 htick found
              listenerSlot listening noRst noAck synSet noFin usable (roomOf (by rw [opens, Bool.or_true]))
              hafter_clk heff_clk hRel_after hAt hOT hpublic_now
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws s0 s0 after net bytes sy ce eff eff decoded seg slot present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick unmatched).1 full resetFlag
        have control := hcontrol resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ hRel_s (fullBefore full)
          hprepare control (hpublic .Untaken after untaken) hRel_after hAt' hOT'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
            full (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same))
          omega
        have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) :=
          TcpLayerStepClock.step_clock_at_clock mem hafter_clk
        have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk stepAfter hdec hseg
          hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now eff proto dg haddr hnet
          hbytes hdec hsy hce hign hunicast unmatched roomAfter hafter_clk heff_clk hRel_after
          hAt hOT (fun r next run => hpublic r next (hrestart.trans run))
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      have arrived := hpublic .Closed { after with owed := owed' } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        arrive_transport_setup mem proto dg h
      rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [hnet] at network''; obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [hbytes] at data''; obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨rawSeg, readSeg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hseg] at readSeg; obtain rfl := Result.ok_injective readSeg
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset eff proto dg hRel_after
          hafter_clk view hnet unmatched wire (by rw [header]) (by rw [header]) wireRst
          inputBytes inputLocal (broadcast.trans hunicast) pairNet below
      exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt hOT
        arrived related later timed

/-! ## Section 6: Case B — Post-tick open LISTEN row (`closed = false`) -/

/-- Case B (`closed = false`, `current.state = .Listen`): after an R2 passive
return keeps slot `slot` in `LISTEN`, the listener takes the segment
(`listen_tick_records` at the witness of `after`, through all five listener outcomes).
The relation before the tick, the Timestamp-offer reading and the ring before the tick are
not needed: `after` carries the ring length and its rows' readings. -/
theorem finish_synRecv_due_listen_case_of_control
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed_len : s0.owed_len = s.owed_len)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hframe : TickFrame mem s0 after slot)
    (htakes_after : TcpLayerTopHandshakeSpecs.ListenerTakes mem after current net
      decoded.fields.source_port decoded.fields.destination_port)
    (hslot_after : SlotSome mem after slot current)
    (hlistens : current.state = .Listen)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hRel_after : TcpTopRel mem laws config key after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads0, rows0, nb0, due0⟩ := hRel_after.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => related.1)
    (TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_records hprepare haddr hnet hbytes hdec hseg
      hsy hign hign_seg hunicast hcontrol hs0_clk_eq (hframe.owed_len.trans hs0_owed_len) hfind_s0
      htick htakes_after hslot_after hlistens hafter_clk heff_clk hRel_after reads0 rows0 nb0 due0
      hAt hOT hpublic)

/-! ## Section 8: The post-tick inputs of a due sent `SYN-RECEIVED` arrival -/

/-- Named post-tick continuations of a due sent `SYN-RECEIVED` arrival — collecting the
observer reads and open arms that the four post-tick branches read on the ticked
host `after`. -/
structure SynRecvDueInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- `awaited` arm (`crossing = .Awaited`, taken) on a ticked `SYN-RECEIVED` row. -/
  awaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing = .Awaited →
      TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- `synRecv_dispatch`'s `CrossingOffers` premise on a ticked `SYN-RECEIVED` row. -/
  hco : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' →
    RowsInv mem laws config key after cs' l' →
    SlotSome mem after slot current → current.state = .SynReceived →
    (cs' (slotRecordId slot current)).getLast? = some inc →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers current inc.agreed inc.proto
  /-- `synRecv_dispatch`'s `hnc` premise on a ticked `SYN-RECEIVED` row. -/
  hnc : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.incarnation.send_cold.crossing ≠ .Awaited →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true
  /-- `synRecv_dispatch`'s challenge-ACK observer facts on a ticked `SYN-RECEIVED` row. -/
  hchallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row. -/
  hprocTaken : SynRecvProcArmTaken
  /-- The selected row still has only its SYN,ACK in flight after the tick. -/
  sendMax : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn},
    TcpTopRel mem laws config key after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.send.max.val ≤ current.send.iss.val + 1

#print axioms synRecv_next_listener
#print axioms find_for_after_same_ends
#print axioms listenerTakes_after_return_listen
#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos
#print axioms synRecv_arrival_due_tick_cs
end TcpLayerTopHandshakeSynRecvDue
