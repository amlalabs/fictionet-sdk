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
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag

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

variable {cookieKey : Option TcpCookieKey}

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
    (rows : RowsInv mem laws config key cookieKey s cs l) (frame : TickFrame mem s after i)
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
    (rowsAfter : RowsInv mem laws config key cookieKey after cs' l')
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
    (readsBefore : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsBefore : RowsInv mem laws config key cookieKey s cs l)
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
    (hRel : TcpTopRel mem laws config key cookieKey after l' h)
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
    cases after; simp only [Tcp.mk.injEq, true_and, and_true]; exact hclk'.symm
  rw [hclkEq] at heq0
  rw [htg_eq] at htk
  exact ⟨ha, res, after0, heq0, htk⟩

/-! ## Section 3: Universal open-tick lifters (`TakenArriveObl` and `0 < owed_len`) -/

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken [noCookie : NoCookieKey cookieKey]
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
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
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
    (hRel_after : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key cookieKey after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
    take_general_obsEq_of_open_tick (read := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r)
      (quiet := TcpLayerCookieQuiet.quiet_of_no_key ((TcpLayerCookie.tick_row_for_take_cookies mem htick_s0).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel_after.clock_inv rfl :)))
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv hobs_final hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rw [hclkAfter] at hAt_suf hOT_suf
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
    harr_s (by simpa only [answer] using hRel_s) hAt_suf hOT_suf

/-- When `0 < s.owed_len.val`, lift ANY `ArriveObl` (both `Taken` and `Offered`)
on the open-ticked host `after` back to `ArriveObl` on `s` when control-only
classification for a refused segment carries back to the original log. -/
theorem arriveObl_of_open_tick_owed_pos [noCookie : NoCookieKey cookieKey]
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
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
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
    (hRel_after : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hcontrol :
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly (l ++ events)
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hobl : ArriveObl mem laws config key cookieKey after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
    take_general_obsEq_of_open_tick (read := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r)
      (quiet := TcpLayerCookieQuiet.quiet_of_no_key ((TcpLayerCookie.tick_row_for_take_cookies mem htick_s0).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel_after.clock_inv rfl :)))
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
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

/-! ## Section 5: Case A — Post-tick closed row (`closed = true`) -/

/-- Case A (`closed = true`): after the due `SYN-RECEIVED` tick closes `slot`,
dispatch either to the CLOSED-port path or to a redispatched listener. -/
theorem finish_synRecv_due_closed_case_of_control [noCookie : NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key cookieKey s l h)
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
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hnow_le : callTime now ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key cookieKey s0 cs0 (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hRel_after : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
  have hAt' : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l events
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) := by rw [← heff_clk]; exact hOT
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
        have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec (quiet := TcpLayerCookieQuiet.quiet_of_no_key ((TcpLayerCookie.tick_row_for_take_cookies mem htick).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel_after.clock_inv rfl :))) mem laws
          s0 net bytes sy ce eff eff decoded seg slot index s0 after listener back ends present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick found mutate
          (fun tw => by cases listening.symm.trans tw) readEnds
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
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec (noKey := (TcpLayerCookie.tick_row_for_take_cookies mem htick).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel_after.clock_inv rfl :))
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
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec (noKey := (TcpLayerCookie.tick_row_for_take_cookies mem htick).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel_after.clock_inv rfl :))
          mem laws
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
theorem finish_synRecv_due_listen_case_of_control [noCookie : NoCookieKey cookieKey]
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
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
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
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hRel_after : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, reads0, rows0, nb0, due0⟩ := hRel_after.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => related.1)
    (TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_records hprepare haddr hnet hbytes hdec hseg
      hsy hign hign_seg hunicast hcontrol hs0_clk_eq (hframe.owed_len.trans hs0_owed_len) hfind_s0
      htick htakes_after hslot_after hlistens hafter_clk heff_clk hRel_after reads0 rows0 nb0 due0
      hAt hOT hpublic)

#print axioms synRecv_next_listener
#print axioms find_for_after_same_ends
#print axioms listenerTakes_after_return_listen
#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos
end TcpLayerTopHandshakeSynRecvDue
