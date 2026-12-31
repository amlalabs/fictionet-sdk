import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Tcp.Take
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A TIME-WAIT row bypasses prediction: the arrival is the general path at
the device MTU on a host whose rows read as the arrival's. -/
theorem time_wait_public_take_general
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b) :
    ∃ net bytes sy traffic rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      SameRows mem start.rows s.rows ∧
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
        Tcp.arrive_ready mem s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  obtain ⟨traffic, readCe⟩ : ∃ traffic, dg.traffic_class = traffic := ⟨_, rfl⟩
  have uni := unicast _ _ _ _ _ input addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rw [state]; trivial)
  obtain ⟨rows, same, raw⟩ :=
    take_phase3_to_general mem laws s net bytes sy traffic now decode find slot fin
      closing (fun h _ => by rcases h with h | h <;> rw [state] at h <;> cases h)
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have started : TcpTopRel mem laws config key cookieKey deviceMtu start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv (s0 := start) (s := s)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl, rfl⟩ rel
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, traffic, rows, started, same,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after taken
  rw [input]
  exact arrive_ready_of_take mem s after now proto dg addresses network datagram syns readCe
    rel.clock_inv.device_mtu_eq
    (raw.trans ((TcpLayerTakeGeneral.take_general_step mem start net bytes sy traffic now).symm.trans taken)) uni

end TcpLayerTopCloseArriveDue
