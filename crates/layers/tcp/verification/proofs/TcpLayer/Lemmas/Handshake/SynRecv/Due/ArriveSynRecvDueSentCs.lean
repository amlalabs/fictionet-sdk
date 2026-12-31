import TcpLayer.Lemmas.Close.Arrive.Tw.Leaves.DispatchListenerAfterTimeout
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynRoute
import TcpLayer.Step.Handshake.Arrive.Cookie.AfterTickSeated
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTakeUnicastInvMtu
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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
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
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRow
import TcpLayer.Effect.Tcp.TransportNetwork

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

/-- If a tick leaves slot `slot` in a 4-tuple state (`SynReceived` or `TimeWait`)
with the same `ends`, `find_for` on `after` still selects `slot`. -/
theorem find_for_after_same_ends
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (rowsAfter : RowsInv mem laws config key cookieKey deviceMtu after cs' l')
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
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (readsBefore : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsBefore : RowsInv mem laws config key cookieKey deviceMtu s cs l)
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

/-! ## Section 3: Universal open-tick lifters (`TakenArriveObl` and `0 < owed_len`) -/

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : TcpEffect.dgCe dg = ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (_hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (_hseg_hdr : seg.header =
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
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨final_after, suffix, harr_after, hRel_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, sgA, hobs0, htg_after0, hfinA⟩ :=
    arrive_take_unicast_inv_mtu hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hdec harr_after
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
    take_general_obsEq_of_open_tick
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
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
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : TcpEffect.dgCe dg = ce)
    (hign : syn_ignored sg.flags sy net = ok false)
    (_hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (_hseg_hdr : seg.header =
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
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hcontrol :
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) (l ++ events)
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hobl : ArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, sgA, hobs0, htg_after0, hfinA⟩ :=
    arrive_take_unicast_inv_mtu hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hdec harr_after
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
    take_general_obsEq_of_open_tick
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rcases hbranch with ⟨suffix, hRel_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, hctrl, suffix, hRel_off, hAt_off, hOT_off⟩
  · have hRel_s' := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
      harr_s (by simpa only [answer] using hRel_s') hAt_suf hOT_suf
  · have hRel_s' := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_off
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

/-! ## Section 6: Case B — Post-tick open LISTEN row (`closed = false`) -/

#print axioms find_for_after_same_ends
#print axioms listenerTakes_after_return_listen
#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos
end TcpLayerTopHandshakeSynRecvDue
