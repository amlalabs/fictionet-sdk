import TcpLayerTopHandshakeArriveBase

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTopHandshakeArrivalRoute

/-- The actual slot found by a decoded transport arrival in the handshake
phase. A closed port is represented by a failed lookup. -/
inductive TransportTarget {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop where
  | closedPort (find : Tcp.find_for mem host net sp dp = ok none)
  | listen (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .Listen)
  | synSent (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynSent)
  | synReceived (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynReceived)

/-- The native lookup of a decoded and admitted handshake segment can find a
listener or one of the two handshake states. The phase premise rules out the
actual selected slot being a data or closing row. -/
theorem phase_one_transport_target {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (syns : Syns)
    (rel : TcpTopRel mem laws config key host log events)
    (phase : IsPhase1Arrival mem host (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (readSyns : syns_of dg = ok syns)
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false) :
    TransportTarget mem host net decoded.fields.source_port decoded.fields.destination_port := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, countRead, _⟩ := rows.count_ok
  obtain ⟨found, find, selected, _⟩ := find_for_spec laws.rows host count countRead
    net decoded.fields.source_port decoded.fields.destination_port
  cases found with
  | none => exact .closedPort find
  | some slot =>
    obtain ⟨row, atSlot, matching⟩ := selected slot rfl
    let fin := (decoded.fields.flags.val &&& arrive.FIN.val) != 0
    have target : TargetsRow mem host (.Upward (.Transport proto dg)) slot row fin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, syns, rfl, addresses, network, datagram,
        decode, readSyns, admitSyn, find, atSlot, rfl⟩
    have notData : ¬ IsOpenDataState row.state := by
      intro isData
      cases flag : fin <;> rw [flag] at target
      · exact phase.1 ⟨slot, row, target, isData⟩
      · exact phase.2 ⟨slot, row, true, target, Or.inr ⟨isData, rfl⟩⟩
    have notClosing : ¬ IsClosingState row.state := fun isClosing =>
      phase.2 ⟨slot, row, fin, target, Or.inl isClosing⟩
    cases state : row.state with
    | Closed =>
      rcases matching with connection | ⟨listener, _⟩
      · exact False.elim (by simpa [state, HasFourTuple] using connection.1)
      · exact False.elim (by simpa [state] using listener.1)
    | Listen => exact .listen slot row find atSlot state
    | SynSent => exact .synSent slot row find atSlot state
    | SynReceived => exact .synReceived slot row find atSlot state
    | Established | FinWait1 | FinWait2 | CloseWait =>
      exact False.elim (notData (by simp [state, IsOpenDataState]))
    | Closing | LastAck | TimeWait =>
      exact False.elim (notClosing (by simp [state, IsClosingState]))

#print axioms phase_one_transport_target

end TcpLayerTopHandshakeArrivalRoute
