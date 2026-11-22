import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Endpoint
import FictionetInterfaceDatagrams
import FictionetInterfaceStreams
import FictionetEngineTcp

/-! # The model's sides: the shared records, with packet contents as octets

The model takes and gives exactly the records the Rust TCP host takes and
gives (`engines/tcp/src/lib.rs` and `host/upper.rs`), read through their
Aeneas translations:

* below, the datagrams interface: `Up (Datagram P) (Errored P)` from IP and
  `Request (Datagram P) P` to IP (the Rust's `IpUp<M>` and `IpRequest<M>`);
* above, the many-streams interface: `Opening Endpoint F` and
  `Command H SendParams Changes` from the application, and
  `Event H SocketPair F Status Fact CallError` to it (the host's
  `Opening<M>`, `Command<M>` and `Event<M>`).

The Rust's memory types are instantiated here with their contents: a
packet `P` is its octets (`Octets`), a buffer `F` is its octets (its length
is its size), and a slot's handle `H` is a `Std.Usize`. The TCP-specific
parameter records (`Endpoint`, `SendParams`, `Changes`, `SocketPair`,
`Status`, `Fact`, `CallError`, `Report`) are the Rust's own, from the
translation of `engines/tcp`.

A segment's octets are read and written with `rfc/tcp`'s own wire format
(`TcpProtoSpec.decode`, `TcpProtoSpec.encode`). -/

open Aeneas Aeneas.Std

namespace TcpModel

/-- Octets, as `rfc/tcp` reads them. -/
abbrev Octets := TcpProtoSpec.Bytes

/-- A packet, as its octets (the Rust's `M::Packet`). -/
abbrev Packet := Octets

/-- A buffer an opener lends its connection, as its octets (the Rust's
`M::Buffer`). Its length is its size. -/
abbrev Buffer := Octets

/-- A slot's name (the Rust's `M::Handle`). -/
abbrev Handle := Std.Usize

abbrev Address := fictionet_core.addresses.Address
abbrev Datagram := fictionet_interface_datagrams.Datagram Packet
abbrev Errored := fictionet_interface_datagrams.Errored Packet
/-- What IP hands TCP (the Rust's `IpUp<M>`). -/
abbrev IpUp := fictionet_interface_datagrams.Up Datagram Errored
/-- What TCP asks of IP (the Rust's `IpRequest<M>`). -/
abbrev IpRequest := fictionet_interface_datagrams.Request Datagram Packet
abbrev IpSend := fictionet_interface_datagrams.IpSend Packet fictionet_interface_datagrams.Leading
abbrev Endpoint := fictionet_engine_tcp.types.Endpoint
abbrev Socket := fictionet_engine_tcp.types.Socket
abbrev SocketPair := fictionet_engine_tcp.types.SocketPair
abbrev SendParams := fictionet_engine_tcp.types.SendParams
abbrev Changes := fictionet_engine_tcp.types.Changes
abbrev Status := fictionet_engine_tcp.types.Status
abbrev Report := fictionet_engine_tcp.types.Report
abbrev Fact := fictionet_engine_tcp.host.upper.Fact
abbrev CallError := fictionet_engine_tcp.types.CallError
abbrev State := fictionet_engine_tcp.types.State
/-- An OPEN from above (the host's `Opening<M>`). -/
abbrev Opening := fictionet_interface_streams.Opening Endpoint Buffer
/-- A command from above (the host's `Command<M>`). -/
abbrev Command := fictionet_interface_streams.Command Handle SendParams Changes
abbrev Call := fictionet_interface_streams.Call SendParams
/-- What the host tells above (the host's `Event<M>`). -/
abbrev Event := fictionet_interface_streams.Event Handle SocketPair Buffer Status Fact CallError
abbrev Notice := fictionet_interface_streams.Notice Fact CallError

/-- The ICMP message IP passes up with an error (the datagrams interface's
`IcmpMessage`), the `Message` of `rfc/tcp`'s endpoint log. -/
abbrev Message := fictionet_interface_datagrams.IcmpMessage

/-- One connection's RFC log: `rfc/tcp`'s endpoint log (`Entry`). -/
abbrev Log := List (TcpProtoSpec.Entry Message)

/-- What comes from above: an OPEN or a command, the host's two inputs from
above (`SM<Down<Opening<M>>>` and `SM<Down<Command<M>>>`), each the shared
record as it is. -/
inductive FromApp where
  | opening (o : Opening)
  | command (c : Command)

/-! ## Scalars -/

/-- `n` as an `n`-bit scalar, wrapping. -/
def u8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩
def u16 (n : Nat) : Std.U16 := ⟨BitVec.ofNat 16 n⟩
def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩
def usize (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

/-! ## Addresses -/

/-- The octets of an address, in network order. -/
def addrOctets : Address → List Nat
  | .V4 a => a.val.map (·.val)
  | .V6 a => a.val.map (·.val)

/-- An address as one big-endian number. -/
def addrNat (a : Address) : Nat := (addrOctets a).foldl (fun acc b => acc * 256 + b) 0

def addrV6 : Address → Bool
  | .V4 _ => false
  | .V6 _ => true

/-- A multicast or broadcast address (the Rust's `Address::is_group`,
`core/src/endpoints.rs`): IPv4 class D or 255.255.255.255, IPv6 ff00::/8. -/
def addrGroup (a : Address) : Bool :=
  if addrV6 a then addrNat a / 2 ^ 120 == 255
  else addrNat a / 2 ^ 28 == 14 || addrNat a == 2 ^ 32 - 1

/-- `k` octets of `p` from `at'`, zero past its end. -/
def octetsAt (p : Octets) (at' k : Nat) : List Std.U8 :=
  (List.range k).map fun i => u8 (p.getD (at' + i) 0).toNat

theorem octetsAt_length (p : Octets) (at' k : Nat) : (octetsAt p at' k).length = k := by
  simp [octetsAt]

/-- An IPv4 address from the octets of `p` at `at'`. -/
def v4At (p : Octets) (at' : Nat) : Address :=
  .V4 (Aeneas.Std.Array.from (octetsAt p at' 4) (octetsAt_length p at' 4))

/-- An IPv6 address from the octets of `p` at `at'`. -/
def v6At (p : Octets) (at' : Nat) : Address :=
  .V6 (Aeneas.Std.Array.from (octetsAt p at' 16) (octetsAt_length p at' 16))

/-- An IPv4 address from its four octets. -/
def v4 (a b c d : Nat) : Address :=
  .V4 (Aeneas.Std.Array.from [u8 a, u8 b, u8 c, u8 d] rfl)

/-- The network the pseudo-header of a segment from `src` to `dst` is
computed over (RFC 9293 §3.1). -/
def network (src dst : Address) : TcpProtoSpec.Network :=
  if addrV6 src || addrV6 dst then .ipv6 (BitVec.ofNat 128 (addrNat src)) (BitVec.ofNat 128 (addrNat dst))
  else .ipv4 (BitVec.ofNat 32 (addrNat src)) (BitVec.ofNat 32 (addrNat dst))

/-! ## A datagram from IP

The Rust's `Datagram::bytes`, `source` and `destination`
(`interfaces/datagrams/src/lib.rs`), on the packet's octets. -/

/-- `p[start..end]`, or nothing when the range is not in the packet
(the Rust's `within`). -/
def within (p : Octets) (start end' : Nat) : Octets :=
  if start > end' || end' > p.length then [] else (p.drop start).take (end' - start)

def dgIpv6 (d : Datagram) : Bool := (d.packet.getD 0 0).toNat / 16 == 6

def dgBytes (d : Datagram) : Octets := within d.packet d.start.val d.end.val

def dgSource (d : Datagram) : Address :=
  if dgIpv6 d then v6At d.packet 8 else v4At d.packet 12

def dgDestination (d : Datagram) : Address :=
  if dgIpv6 d then v6At d.packet 24 else v4At d.packet 16

/-- IP's verdicts on a datagram, as `rfc/tcp` reads them with a segment
(`StackBoundary.Arrival`): addressed to a broadcast or multicast address
(MUST-57: the destination is a group address, IP found it a directed
broadcast, or the link frame was not unicast), and from a valid source
(MUST-63: not a directed broadcast, anycast or group source). -/
def dgArrival (d : Datagram) (seg : TcpProtoSpec.Segment) : TcpProtoSpec.Arrival :=
  { segment := seg
    broadcastDestination :=
      d.directed_broadcast || addrGroup (dgDestination d) ||
        (match d.link with
          | .Unicast => false
          | _ => true)
    sourceValid := !d.source_directed_broadcast && !d.source_anycast && !addrGroup (dgSource d) }

/-! ## A segment to IP -/

/-- The SEND of `seg` from `src` to `dst` (RFC 9293 §3.9.2: IP's SEND
call): the segment's octets as `rfc/tcp` encodes them, no IP options. -/
def sendOf (src dst : Address) (seg : TcpProtoSpec.Segment) (tos : Nat) (ttl : Option Nat) :
    IpRequest :=
  .Send
    { source := src
      destination := dst
      protocol := u8 6
      tos := u8 tos
      hop_limit := ttl.map u8
      dont_fragment := true
      options := { len := u8 0 }
      payload := TcpProtoSpec.WireRoundTrip.encode (network src dst) seg
      receiver_limit := none
      initializing := false }

end TcpModel

