import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED continuation of the Phase 1 arrival (`TcpLayerTopHandshakeSynRecvConnected`)

`SynRecvRoute`: the shape of a route for a decoded unicast transport segment
that `find_for` sends to a SYN-RECEIVED row, with a side condition on that
row (the `unsent`, `due` and `awaited` routes of
`TcpLayerTopAssemblyDischarges.connected_synRecv_crossing_plus_joined`).

`ipVersion`: the datagram's version nibble names the network `network_of`
reads off its addresses, so the reading's CE bit equals `ce_of`'s.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvConnected

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- A decoded unicast transport segment selected to a SYN-RECEIVED row, with
a side condition `cond` on that row: the shape of the `unsent` and `due`
routes. -/
def SynRecvRoute (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (cond : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived → cond row →
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))

/-- The datagram's IP version nibble names the network `network_of` reads off
its addresses (`dg_addresses_spec`: the native header guard picks the address
family). -/
theorem ipVersion (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net)) :
    ((dg.packet.val.headD 0#u8).val / 16 = 6) ↔
      (match (generalizing := false) net with | .V6 _ _ => True | .V4 _ _ => False) := by
  obtain ⟨src0, dst0, net0, addr0, net0Read, _, _, family⟩ :=
    TcpLayerTopDataArrivePrep.dg_addresses_spec dg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addr0.symm.trans addresses))
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (net0Read.symm.trans network))
  rcases family with ⟨v4, a, b, -, -, rfl⟩ | ⟨v6, a, b, -, -, rfl⟩
  · exact ⟨fun six => absurd six v4, fun no => no.elim⟩
  · exact ⟨fun _ => trivial, fun _ => v6⟩


end TcpLayerTopHandshakeSynRecvConnected
