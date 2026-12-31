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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.RecordOwes
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Row.Recovery.TimerRuns
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopAssembly
open TcpLayerStepClock
open TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingDueClose TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDeferredControl

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Core `controlOnly` builder for any four-tuple row with a witnessed `HostReads`
and `(earliestRtoPosition ...).isSome = true`. -/
private theorem fourTuple_deferred_controlOnly_core
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (rtoPos : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  intro proto dg net bytes decoded seg hb hdata hdec hseg hnoRst
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, _, hb0, haddr0, hnet0, hdata0,
    hdec0, _, _, hfind0, hslot0, _⟩ := target
  cases hb0.symm.trans hb
  obtain rfl := Result.ok_injective (hdata0.symm.trans hdata)
  obtain ⟨sourcePort, destinationPort, _⟩ := TcpLayerTopCloseArriveCommon.header_of_decoded hdec0
  exact TcpLayerTopCloseArriveCommon.mayOweReset_of_mayEnd reads rows haddr0 hnet0 hdata0 sourcePort destinationPort
    (TcpLayerTopCloseArriveCommon.noReset_of_decoded hdec hseg hnoRst) hfind0 hslot0 four
    fun inc last matched => .inr (.inl (rtoPos inc last matched))

/-- The retransmission timer of a row with a due deferred first send runs: the held arm carries
`first_handoff = .Deferred`, the unheld arm gets it from the deferred-origin invariant. -/
private theorem rtoPos_of_deferredDue {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {eff : U64}
    (four : HasFourTuple row.state)
    (unaLeMax : row.send.una.val ≤ row.send.max.val)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc)
    (unheldDeferred : HasFourTuple row.state → row.send.una = row.send.max →
      row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
      row.retrans.first_handoff = .Deferred)
    (defDue : ClosingDeferredDue row eff) :
    (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
  refine recovery.timer_runs four unaLeMax (or_iff_not_imp_left.mpr fun flight => ?_)
  rcases defDue with unheld | ⟨held, _⟩
  · have armed : row.timers.retransmit ≠ seq.FAR := by
      intro far
      have below := unheld.retransmit_due.2
      rw [far] at below
      exact Nat.lt_irrefl _ below
    exact unheldDeferred four (UScalar.eq_of_val_eq (by omega)) armed unheld.timer_unheld
  · exact held.2

/-- A put-off first segment supplies the arrival's control position through its row record. -/
theorem fourTuple_handoff_controlOnly
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (deferred : row.retrans.first_handoff = .Deferred) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have slot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  have connected := (rowsPlus.rows.slot_wf i row slot).connected four
  refine fourTuple_deferred_controlOnly_core reads rowsPlus.rows target four (fun inc last _ => ?_)
  exact (rowsPlus.recovery slot last).timer_runs four
    (connected.una_le_next.trans connected.next_le_max) (.inr deferred)

/-- A due deferred RTO supplies the pre-arrival control position for a segment
targeting a four-tuple row. The unheld case reads the deferred first handoff
from the same incarnation that supplies row recovery. -/
theorem fourTuple_deferred_controlOnly_of_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {eff : U64}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (unheldDeferred : SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      HasFourTuple row.state → row.send.una = row.send.max →
      row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
      row.retrans.first_handoff = .Deferred)
    (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state)
    (defDue : ClosingDeferredDue row eff) :
    ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  have slot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  have unaLeMax : row.send.una.val ≤ row.send.max.val := by
    have unaNxt := ((rowsPlus.1.slot_wf i row slot).connected four).una_le_next
    have nxtMax := ((rowsPlus.1.slot_wf i row slot).connected four).next_le_max
    exact Nat.le_trans unaNxt nxtMax
  refine fourTuple_deferred_controlOnly_core reads rowsPlus.1 target four (fun inc last _ => ?_)
  exact rtoPos_of_deferredDue four unaLeMax (rowsPlus.recovery slot last)
    (unheldDeferred slot inc last) defDue

#print axioms fourTuple_deferred_controlOnly_of_plus

end TcpLayerTopCloseArriveDeferredControl
