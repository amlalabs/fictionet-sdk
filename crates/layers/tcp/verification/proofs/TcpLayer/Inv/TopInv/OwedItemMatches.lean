import FictionetLayerTcp
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpProtoSpec.WireRoundTrip
import TcpLayer.Lemmas.Queue.OwedOptions

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Native owed state and the corresponding closed or listening reply, which has
the Diffserv field `diffserv`. -/
structure OwedReplyMatches (o : Owed) (ends : conn.Ends)
    (src dst : AddressesRoutes.Address) (net : Network)
    (arrivalSource arrivalDestination : AddressesRoutes.Address) (diffserv : Nat)
    (seg : Segment) (bs : Bytes) : Prop where
  destination : arrivalDestination = src
  source : arrivalSource = dst
  tos : o.tos.val = 4 * diffserv
  no_hop_limit : o.hop_limit = none
  source_port : seg.header.srcPort = UInt16.ofNat ends.local_port.val
  destination_port : seg.header.dstPort = UInt16.ofNat ends.remote_port.val
  sequence : seg.header.seq = UInt32.ofNat o.seq.val
  acknowledgment : seg.header.ack = UInt32.ofNat o.ack.val
  flags : seg.header.flags = Flags.ofNat o.flags.val
  window : seg.header.window = 0
  urgent : seg.header.urgent = 0
  payload : seg.data = []
  /-- The options `write_reset` writes: Timestamps, or the MSS option of a
  cookie <SYN,ACK> (`Owed::syn_mss` not zero), or none (`owedOptions`). -/
  options : seg.options = owedOptions o
  bytes : bs = TcpProtoSpec.WireRoundTrip.encode net seg
  encodes : Encodes net seg bs

/-- Native owed state and the corresponding connection-level reset. -/
structure OwedConnMatches (o : Owed) (ends : conn.Ends)
    (src dst : AddressesRoutes.Address) (net : Network)
    (src' dst' : AddressesRoutes.Address) (seg : Segment) (bs : Bytes)
    (dontFragment ectMarked : Bool) (replyDiffserv replyTtl : Nat) : Prop where
  source : src' = src
  destination : dst' = dst
  tos : o.tos.val = 4 * replyDiffserv
  ttl : ∀ v, o.hop_limit = some v → v.val = replyTtl
  source_port : seg.header.srcPort = UInt16.ofNat ends.local_port.val
  destination_port : seg.header.dstPort = UInt16.ofNat ends.remote_port.val
  sequence : seg.header.seq = UInt32.ofNat o.seq.val
  acknowledgment : seg.header.ack = UInt32.ofNat o.ack.val
  flags : seg.header.flags = Flags.ofNat o.flags.val
  window : seg.header.window = 0
  urgent : seg.header.urgent = 0
  payload : seg.data = []
  options : seg.options = (if o.ts_present then
      [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
    else [])
  bytes : bs = TcpProtoSpec.WireRoundTrip.encode net seg
  dont_fragment : dontFragment = true
  ect : ectMarked = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1))
  encodes : Encodes net seg bs
  /-- A connection-level reset carries no MSS option (`Owed::syn_mss` is 0). -/
  reset_item : o.syn_mss = 0#u16 := by first | rfl | assumption

/-- Row's `Owed` entry matches a queued `HostCalls.QueuedReply` entry. -/
def OwedItemMatches (o : Owed) (entry : QueuedReply) : Prop :=
  let src := match o.ends.network with
    | .V4 l _ => AddressesRoutes.Address.v4 l.bv
    | .V6 l _ => AddressesRoutes.Address.v6 l.bv
  let dst := match o.ends.network with
    | .V4 _ r => AddressesRoutes.Address.v4 r.bv
    | .V6 _ r => AddressesRoutes.Address.v6 r.bv
  let net := match o.ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
  match entry with
  | .reply a diffserv seg bs => OwedReplyMatches o o.ends src dst net a.source a.destination diffserv seg bs
  | .conn src' dst' tx more => OwedConnMatches o o.ends src dst net src' dst' tx.seg tx.bytes
      tx.dontFragment tx.ect more.diffserv more.ttl

end TcpLayerTopInv
