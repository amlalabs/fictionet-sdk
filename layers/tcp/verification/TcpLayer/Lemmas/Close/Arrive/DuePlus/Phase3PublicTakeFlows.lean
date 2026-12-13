import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCeRoute
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # A phase-3 arrival's public take, up to flows (`phase3_public_take_flows`)

The phase-3 arrival (`CLOSING`, `LAST-ACK`, `TIME-WAIT`, or an open data state
with FIN) on a host with the carried relation: the arrival's public `take`
answers what `take_general` answers on the host with its rows observed, up to
the flow table and the row table's representation. On a pure ACK to a
`CLOSING` or `LAST-ACK` row with no timer due, `take` runs
`take_predicted_state_ack` and files the row (`take_with_ce_route`); everywhere
else the two hosts are equal. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataGeneralDefs (TcpObsEq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem phase3_public_take_flows
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
      NotBeforeInv deviceMtu mem laws start cs l ∧
      DueInv deviceMtu mem laws start cs l ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧
          TcpObsEq mem { sf with flows := after.flows } after := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : TcpEffect.dgCe dg = ce := ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, fold⟩ :=
    TcpLayerTopCloseArriveUntaken.take_with_ce_route rowsPlus.1 notBefore rel.host_queue net bytes sy ce
      now decoded decode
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
  refine ⟨net, bytes, sy, ce, rows, startRel, ⟨startRows, startRec⟩, startNb, startDue,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun := TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now
  rw [rerun] at run
  obtain ⟨sf, taken, obs⟩ := fold r after run
  refine ⟨sf, ?_, obs⟩
  rw [input]
  exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s sf now proto dg addresses
    network datagram syns readCe taken (unicast _ _ _ _ _ input addresses network)

#print axioms phase3_public_take_flows

end TcpLayerTopCloseArriveDuePlus
