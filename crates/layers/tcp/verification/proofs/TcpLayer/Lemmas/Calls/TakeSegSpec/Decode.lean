import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.FindEstablishedEnds
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Dispatch.MatchesPeer
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Lemmas.Cookie.OverflowUntaken
import TcpLayer.Lemmas.Handshake.Cookie.Path2.AtRowAfterConfirm
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAckDeclined
import TcpLayer.Lemmas.Calls.TakePredictedStateAckSome
import TcpLayer.Effect.Tcp.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

local notation "RFCERR " e:max => (match e with
  | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
  | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
  | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
  | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
  | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
  | user.CallError.ConnectionReset => TcpProtoSpec.CallError.connectionReset
  | user.CallError.ConnectionRefused => TcpProtoSpec.CallError.connectionRefused
  | user.CallError.ConnectionTimedOut => TcpProtoSpec.CallError.connectionTimedOut
  | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists)

local notation "LIVE " a:max tr:max =>
  TcpProtoSpec.connectionLive a tr = true

local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "inPair(" n ", " seg ")" =>
  ({ localSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := (TcpProtoSpec.Segment.header seg).dstPort },
     remoteSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := (TcpProtoSpec.Segment.header seg).srcPort } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

local notation "inArrival(" d ", " n ", " seg ")" =>
  ({ segment := seg,
     broadcastDestination :=
       ((match (generalizing := false) fictionet_interface_datagrams.Datagram.delivery d with | .Unicast => false | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class d with | .Broadcast | .Anycast => false | _ => true) &&
       !(TcpProtoSpec.Network.remoteGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))),
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (match (generalizing := false) n with
       | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
       | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv) } :
    TcpProtoSpec.Arrival)

/-! # Host-level ingress dispatch and egress reset pipeline against `rfc/tcp`

Composes the per-function TCP proofs (`TcpLayerUser`, `TcpLayerHost`,
`TcpLayerDispatch`, `TcpSegmentRfc`, `TcpLayerQueue`) over the whole host `Tcp`:

* `take_dispatch_rfc`: the whole-host ingress `Tcp.take` composes queue
  backpressure (`Untaken`), wire decoding (`Received ... (.drop e)`),
  MUST-57/63 SYN discard (`Lookup.Dispatch ... .ignored`), and TCB / listener /
  CLOSED lookup (`Lookup.Dispatch`).
* `prepare_emit_reset_rfc`: the `Layer` trait's `wake`, `prepare`, and `emit`
  on a host with a queued reset wake immediately (`0#u64`), prepare a 20-byte
  TCP datagram (`protocol = 6`), and emit an encoded segment meeting
  `TcpProtoSpec.RstFormOk` (RFC 9293 §3.5.2). -/

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/


export TcpSegmentRfc
  (decode_received_rfc_detailed decode_received_rfc_with_options decode_received_total_rfc)

namespace TakeSegSpecInternal

/-- The destination admission shared by the ordinary and predicted receive paths. -/
def UnicastDestination (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) : Prop :=
  ((match d.delivery with | .Unicast => false | _ => true) ||
    (match network with
      | .V4 src dst => TcpProtoSpec.Network.ipv4 dst.bv src.bv
      | .V6 src dst => TcpProtoSpec.Network.ipv6 dst.bv src.bv).localGroup) = false

theorem ingress_of_unicast (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment)
    (admitted : UnicastDestination d network) :
    TcpProtoSpec.Lookup.discardsIngress inArrival(d, network, seg) =
      TcpProtoSpec.discardsSyn inArrival(d, network, seg) := by
  unfold TcpProtoSpec.Lookup.discardsIngress TcpProtoSpec.discardsBroadcast
  have hg : (inArrival(d, network, seg)).broadcastDestination = false := admitted
  rw [hg, Bool.false_or]

theorem syn_ignored_clean (dgram : fictionet_interface_datagrams.Datagram (Slice U8))
    (network : fictionet_proto_tcp.segment.Network) (f : U8) (seg : TcpProtoSpec.Segment)
    (hf : seg.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    ∃ syns, syns_of dgram = ok syns ∧
      syn_ignored f syns network = ok (TcpProtoSpec.discardsSyn inArrival(dgram, network, seg)) := by
  cases network with
  | V4 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V4 ns nd) f seg hf
  | V6 ns nd => exact TcpLayerHost.syn_ignored_rfc dgram (.V6 ns nd) f seg hf


end TakeSegSpecInternal

end TcpLayerCalls
