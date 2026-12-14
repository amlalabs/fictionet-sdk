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
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvConnected

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A decoded unicast transport segment selected to a SYN-RECEIVED row, with
a side condition `cond` on that row: the shape of the `unsent` and `due`
routes. -/
def SynRecvRoute (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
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
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived → cond row →
    TcpEffect.V6Device net deviceMtu →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

end TcpLayerTopHandshakeSynRecvConnected
