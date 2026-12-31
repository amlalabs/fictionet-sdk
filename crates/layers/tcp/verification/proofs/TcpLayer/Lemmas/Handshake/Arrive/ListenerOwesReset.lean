import RfcFormTcpReading
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules

/-! # An acknowledgment for a listener may be answered with a reset

RFC 9293 3.10.7.2: "An acceptable reset segment should be formed for any arriving ACK-bearing segment." -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveDispatch

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}

theorem mayOweReset_of_listenerTakes {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {source destination : U16} {segment : SegmentIn}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (network : network_of src dst = ok (some net))
    (sourcePort : UInt16.ofNat source.val = (parseHeader segment.bytes).srcPort)
    (destinationPort : UInt16.ofNat destination.val = (parseHeader segment.bytes).dstPort)
    (noReset : (parseHeader segment.bytes).flags.rst = false) (ack : (parseHeader segment.bytes).flags.ack = true)
    (slot : SlotSome mem s i row) (takes : ListenerTakes mem s row net source destination) :
    MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (.host (.segment (tcpToAddr src) (tcpToAddr dst) segment)) := by
  obtain ⟨listens, alone⟩ := takes
  refine ⟨cs, reads, .inr (.inl (.inl ⟨noReset, ack, ?_, ?_⟩))⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ held ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨j, other, there, four, pair⟩ := (mem_held_tcbs_iff reads rows _).mp held
    exact alone j other there ((matchesPeerConn_iff_endsToPair other src dst net _ _ network).mpr
      ⟨four, by rw [pair, sourcePort, destinationPort]⟩)
  · refine ⟨_, (mem_held_listening_iff reads rows _).mpr ⟨i, row, slot, listens.1, rfl⟩, ?_, ?_⟩
    · rw [← destinationPort, listens.2.1]
    · have bound := ((matchesPeerListen_iff_takes row src dst net source destination network).mp listens).2.2.1
      cases is : boundToAddr row.bound with
      | none => exact .inl rfl
      | some a => exact .inr (congrArg some (bound a is))

end TcpLayerTopHandshakeArriveDispatch
