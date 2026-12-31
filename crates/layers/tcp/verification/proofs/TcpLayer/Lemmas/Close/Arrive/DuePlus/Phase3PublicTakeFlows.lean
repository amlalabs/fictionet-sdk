import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeRouteRows
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpSegmentRfc.Constants

/-! # A phase-3 arrival's public take, up to flows (`phase3_public_take_flows`)

The phase-3 arrival (`CLOSING`, `LAST-ACK`, `TIME-WAIT`, or an open data state
with FIN) on a host with the carried relation: the arrival answers what
`takeGeneral` at the device MTU answers on the host with its rows observed, up
to the flow table and the row table's representation. On a pure ACK to a
`CLOSING` or `LAST-ACK` row with no timer due, `take` runs
`take_predicted_state_ack` and files the row (`take_route_rows`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken (SameRows)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataGeneralDefs (TcpObsEq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem phase3_public_take_flows
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy traffic rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      SameRows mem rows s.rows ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
      NotBeforeInv deviceMtu mem laws start cs l ∧
      DueInv deviceMtu mem laws start cs l ∧ SameRows mem rows s.rows ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ dg.traffic_class = traffic) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, TcpEffect.takeGeneral mem start net bytes sy traffic now deviceMtu = ok (r, after) →
        ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧
          TcpObsEq mem { sf with flows := after.flows } after := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  obtain ⟨traffic, readCe⟩ : ∃ traffic, dg.traffic_class = traffic := ⟨_, rfl⟩
  have uni := unicast _ _ _ _ _ input addresses network
  obtain ⟨rows, same, fold⟩ :=
    TcpLayerTopCloseArriveUntaken.take_route_rows rowsPlus.1 notBefore rel.host_queue net bytes sy traffic now decoded decode
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have hobs : TcpObsEq mem start s := ⟨rfl, same.1, same.2⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs rel reads rowsPlus.1
      notBefore dueBefore
  have startRec : RecordsInv deviceMtu laws start cs :=
    recordsInv_of_rows rowsPlus.2 same.1 same.2
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, traffic, rows, startRel, same, ⟨startRows, startRec⟩, startNb, startDue, same,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after taken
  rw [TcpLayerTakeGeneral.take_general_step mem start net bytes sy traffic now] at taken
  obtain ⟨sf, native, obs⟩ := fold r after taken
  refine ⟨sf, ?_, obs⟩
  rw [input]
  exact TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s sf now proto dg addresses network datagram syns readCe
    rel.clock_inv.device_mtu_eq native uni

#print axioms phase3_public_take_flows

end TcpLayerTopCloseArriveDuePlus
