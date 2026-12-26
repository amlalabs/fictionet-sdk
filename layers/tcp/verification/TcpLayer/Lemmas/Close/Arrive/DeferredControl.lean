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
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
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
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  intro proto dg net bytes decoded seg hb hdata hdec hseg hnoRst
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, _, hb0, haddr0, hnet0, hdata0,
    hdec0, _, _, hfind0, hslot0, _⟩ := target
  have hsameB := hb0.symm.trans hb
  cases hsameB
  rw [hdata0] at hdata
  obtain rfl := (Result.ok_injective hdata).symm
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row hslot0).connected four).matched
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net0 decoded0.fields.source_port decoded0.fields.destination_port
      i row hfind0 hslot0 four
  have reversed : NetMatches net0 row.ends.network := by
    cases netEq : net0 <;> cases rowNet : row.ends.network <;>
      rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [haddr0] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [hnet0] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec0, received0, header0, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net0 bytes (.Ok decoded0) hdec0
  have wire0 : Received (TcpSegmentRfc.netOf net0) (tcpOcts bytes.val) (.accept spec0) := by
    cases net0 <;> exact received0
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [hseg] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, hnoRst] at nativeRst
  have rstFalse : spec.header.flags.rst = false := by
    rw [header, ← flags]
    exact (Result.ok_injective nativeRst).symm
  have wireSwap0 := TcpLayerTopCloseArriveCommon.received_netSwap wire0
  have sameHdr : spec0.header = spec.header :=
    wire0.2.2.2.2.2.1.trans wire.2.2.2.2.2.1.symm
  have rstFalse0 : spec0.header.flags.rst = false := by
    rw [sameHdr]
    exact rstFalse
  obtain ⟨input, belowEq, dataRead, _⟩ :=
    TcpLayerTopCloseArriveUntaken.below_transport_eq h proto dg haddr0 hnet0 hdata0
  have headerEq : parseHeader input.bytes = spec0.header := by
    rw [dataRead]
    exact wireSwap0.2.2.2.2.2.1.symm
  let nm := slotRecordId i row
  have readers := reads.1 nm matched.in_names
  have currentRow : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have total : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm) := by
      simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length readers.2.2.2.2.2.1
    rw [total, split, TcpLayerTopHandshakeHostLog.current_end]
    rfl
  have hrto : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true :=
    rtoPos inc last matched
  rw [belowEq]
  exact ⟨cs, reads, Or.inr (Or.inr ⟨by rw [headerEq]; exact rstFalse0,
    nm, matched.in_names, inc, inc.log, currentRow, matched.not_ended,
    pair ▸ local_, pair ▸ remote,
    by rw [headerEq, ← pair, header0]; unfold endsToPair; rw [localPort],
    by rw [headerEq, ← pair, header0]; unfold endsToPair; rw [remotePort],
    Or.inr (Or.inr (Or.inl hrto))⟩)⟩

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
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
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
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {eff : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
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
