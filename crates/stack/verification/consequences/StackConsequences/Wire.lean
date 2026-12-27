import StackConsequences.Seen
import Link.Facts.Core
import Ip.Facts.ProtoSpec
import Udp.Facts.ProtoSpec

/-! # Reading frames by the RFC specs' own codecs

Every frame in the consequences is read by the codecs of `rfc/link`,
`rfc/ip`, `rfc/tcp` and `rfc/udp`: the Ethernet frame (`Link.Eth.decode`,
`Link.Eth.Frame.client`), the ARP packet (`Link.Arp.decode`), the IPv4
datagram (`FictionetSpec.Ip.ipv4Meaning`, with its header checksum), the TCP
segment (`TcpProtoSpec.decode`, which checks the checksum over the
pseudo-header), the UDP header (`Udp.parseHeader`), the ICMP message
(`FictionetSpec.Ip.icmp4Meaning`, with its checksum), the IPv6 packet
(`FictionetSpec.Ip.ipv6Meaning`) and the ND message (`Link.Nd.decodeFields`,
with `Link.Nd.checksumValid`). Nothing here restates a codec.

The two hosts are A, the stack under test, and B, its peer on the same
Ethernet:

| | A | B |
| --- | --- | --- |
| MAC | 02:00:00:00:00:0a | 02:00:00:00:00:0b |
| IPv4 | 10.0.0.1/24 | 10.0.0.2/24 |
| IPv6 | fe80::a | fe80::b |

The frames B sends that do not depend on what A sent are written out as
octets (`arpReplyB` and the others, below). Their checksums were computed by
a separate program and each folds to 0xFFFF. -/

namespace StackConsequences

/-! ## The two hosts -/

def macA : Link.Eth.Mac := #v[0x02, 0, 0, 0, 0, 0x0a]
def macB : Link.Eth.Mac := #v[0x02, 0, 0, 0, 0, 0x0b]
def ipA : BitVec 32 := 0x0A000001#32
def ipB : BitVec 32 := 0x0A000002#32
def ipAOctets : Bytes := [10, 0, 0, 1]
def ipBOctets : Bytes := [10, 0, 0, 2]
def ip6A : Link.Nd.Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x0a]
def ip6B : Link.Nd.Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x0b]
def ip6Bv : BitVec 128 := 0xFE80000000000000000000000000000B#128

/-- What the consequences need of a stack's configuration: its hardware
address, its IPv4 address and prefix, its IPv6 address, the MTU of its link,
the floor of its retransmission timeout (RFC 6298 (2.4)), and R2 for data
and for a SYN, in milliseconds (RFC 9293 3.8.3 (c), MUST-23). -/
structure Host where
  mac : Link.Eth.Mac
  ip4 : BitVec 32
  prefix4 : Nat
  ip6 : Link.Nd.Ip6
  mtu : Nat
  rtoFloorMs : Nat
  r2Ms : Nat

/-- A: the stack under test. R2 is the configuration's default, 180 s for
data and for a SYN (`DEFAULT_R2_MS`, `MIN_R2_SYN_MS`,
`crates/layers/tcp/src/conn.rs`). -/
def hostA : Host := ⟨macA, ipA, 24, ip6A, 1500, 1000, 180000⟩

/-- B, when it is a stack too (D12). -/
def hostB : Host := ⟨macB, ipB, 24, ip6B, 1500, 1000, 180000⟩

/-! ## Reading a frame -/

/-- The Ethernet frame. -/
def ethOf (f : Bytes) : Option Link.Eth.Frame :=
  match Link.Eth.decode f with
  | .ok e => some e
  | .error _ => none

/-- The ARP packet a frame carries (RFC 826, EtherType 0x0806). -/
def arpOf (f : Bytes) : Option Link.Arp.Packet :=
  match ethOf f with
  | some e =>
    match Link.Arp.ofFrame e with
    | some (.ok p) => some p
    | _ => none
  | none => none

/-- The IPv4 header checksum holds (RFC 791 3.1). -/
def v4HeaderSumOk (d : Bytes) : Prop :=
  Wire.onesSum (FictionetSpec.Ip.toWire
    (FictionetSpec.Ip.slice d 0 (FictionetSpec.Ip.v4HeaderLen d))) = 65535

instance (d : Bytes) : Decidable (v4HeaderSumOk d) := by
  unfold v4HeaderSumOk; exact inferInstance

/-- A frame with an IPv4 datagram. -/
structure V4 where
  eth : Link.Eth.Frame
  ip : FictionetSpec.Ip.Ipv4Datagram

/-- The IPv4 datagram a frame carries: EtherType 0x0800, version 4, a header
checksum that holds, and `ipv4Meaning`. -/
def v4Of (f : Bytes) : Option V4 :=
  match ethOf f with
  | some e =>
    match e.client with
    | some (et, d) =>
      if et = Link.Eth.etherTypeIPv4 ∧ FictionetSpec.Ip.v4Version d = 4 ∧ v4HeaderSumOk d then
        match FictionetSpec.Ip.ipv4Meaning d with
        | some ip => some ⟨e, ip⟩
        | none => none
      else none
    | none => none
  | none => none

/-- A whole datagram of protocol `p`: not a fragment. -/
def V4.whole (x : V4) (p : BitVec 8) : Prop :=
  x.ip.header.protocol = p ∧ x.ip.header.mf = false ∧ x.ip.header.fragmentOffset = 0

instance (x : V4) (p : BitVec 8) : Decidable (x.whole p) := by
  unfold V4.whole; exact inferInstance

/-- A frame with a TCP segment over IPv4. -/
structure Tcp4 where
  eth : Link.Eth.Frame
  ip : FictionetSpec.Ip.Ipv4Datagram
  seg : TcpProtoSpec.Segment

/-- The TCP segment a frame carries: a whole IPv4 datagram of protocol 6 whose
data `TcpProtoSpec.decode` reads under its addresses. -/
def tcp4Of (f : Bytes) : Option Tcp4 :=
  match v4Of f with
  | some x =>
    if x.whole 6 then
      match TcpProtoSpec.decode (.ipv4 x.ip.header.src x.ip.header.dst) x.ip.payload with
      | .ok s => some ⟨x.eth, x.ip, s⟩
      | .error _ => none
    else none
  | none => none

/-- A frame with a UDP datagram over IPv4. -/
structure Udp4 where
  eth : Link.Eth.Frame
  ip : FictionetSpec.Ip.Ipv4Datagram
  hdr : Udp.Header
  data : Bytes

/-- The UDP datagram a frame carries: a whole IPv4 datagram of protocol 17
whose data is exactly one UDP datagram (its Length is the data's length). -/
def udp4Of (f : Bytes) : Option Udp4 :=
  match v4Of f with
  | some x =>
    if x.whole 17 then
      match Udp.parseHeader x.ip.payload with
      | some h =>
        if h.length = x.ip.payload.length then some ⟨x.eth, x.ip, h, Udp.datagramData x.ip.payload h⟩
        else none
      | none => none
    else none
  | none => none

/-- The UDP checksum over A's and B's IPv4 addresses (RFC 768). -/
def addrsAB : Udp.IpAddrs := .v4 ipAOctets ipBOctets rfl rfl

/-- A frame with an ICMP message over IPv4. -/
structure Icmp4 where
  eth : Link.Eth.Frame
  ip : FictionetSpec.Ip.Ipv4Datagram
  msg : FictionetSpec.Ip.Icmp4Message

/-- The ICMP message a frame carries: a whole IPv4 datagram of protocol 1
whose ICMP checksum holds (RFC 792), read by `icmp4Meaning`. -/
def icmp4Of (f : Bytes) : Option Icmp4 :=
  match v4Of f with
  | some x =>
    if x.whole 1 ∧ Wire.onesSum (FictionetSpec.Ip.toWire x.ip.payload) = 65535 then
      match FictionetSpec.Ip.icmp4Meaning x.ip.payload with
      | some m => some ⟨x.eth, x.ip, m⟩
      | none => none
    else none
  | none => none

/-- The upper layers the IPv6 reading recognizes: TCP, UDP and ICMPv6. -/
def cfg6 : FictionetSpec.Ip.Ipv6Config where
  recognizesOption _ := false
  recognizesUpper n := n = 6 || n = 17 || n = 58
  upperHeaderLen _ := 0

/-- A frame with an ND message over IPv6. -/
structure Nd6 where
  eth : Link.Eth.Frame
  pkt : FictionetSpec.Ip.Ipv6Packet
  ip : Link.Nd.IpFields
  msg : Link.Nd.Message

/-- The ND message a frame carries: EtherType 0x86DD, an IPv6 packet whose
upper layer is ICMPv6 (58), an ICMPv6 checksum that holds over the
pseudo-header (RFC 4443 2.3), an ND type, read by `Link.Nd.decodeFields`. -/
def ndOf (f : Bytes) : Option Nd6 :=
  match ethOf f with
  | some e =>
    match e.client with
    | some (et, d) =>
      if et = Link.Eth.etherTypeIPv6 then
        match FictionetSpec.Ip.ipv6Meaning cfg6 d with
        | some p =>
          match p.tail with
          | .upper 58 _ =>
            let ip : Link.Nd.IpFields :=
              { src := Link.Nd.ip6At d 8, dst := Link.Nd.ip6At d 24, hopLimit := p.header.hopLimit.toNat }
            if Link.Nd.checksumValid ip p.body then
              match Link.Nd.kindOf (Link.byteAt p.body 0) with
              | some k =>
                match Link.Nd.decodeFields k p.body with
                | some m => some ⟨e, p, ip, m⟩
                | none => none
              | none => none
            else none
          | _ => none
        | none => none
      else none
    | none => none
  | none => none

/-! ## The frames B sends that do not depend on A -/

/-- B's ARP reply to A: 10.0.0.2 is at 02:00:00:00:00:0b (RFC 826 op 2), to A's MAC, padded. 60 octets. -/
def arpReplyB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 6, 0, 1, 8, 0, 6, 4, 0, 2, 2, 0, 0, 0, 0, 11, 10, 0, 0, 2, 2, 0, 0, 0, 0, 10, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- B's ARP request for 10.0.0.1 (RFC 826 op 1), broadcast, sender 02:00:00:00:00:0b and 10.0.0.2. 60 octets. -/
def arpRequestB : Bytes :=
  [255, 255, 255, 255, 255, 255, 2, 0, 0, 0, 0, 11, 8, 6, 0, 1, 8, 0, 6, 4, 0, 1, 2, 0, 0, 0, 0, 11, 10, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- B's SYN to A's port 80: 10.0.0.2:40000 to 10.0.0.1:80, SEQ 1000, window 64240, MSS 1460. 60 octets. -/
def synB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 44, 0, 1, 64, 0, 64, 6, 38, 201, 10, 0, 0, 2, 10, 0, 0, 1, 156, 64, 0, 80, 0, 0, 3, 232, 0, 0, 0, 0, 96, 2, 250, 240, 232, 186, 0, 0, 2, 4, 5, 180, 0, 0]

/-- A segment for no connection: 10.0.0.2:40001 to 10.0.0.1:81, ACK, SEQ 7000, ACK 9000. 60 octets. -/
def ackNoConnB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 40, 0, 1, 64, 0, 64, 6, 38, 205, 10, 0, 0, 2, 10, 0, 0, 1, 156, 65, 0, 81, 0, 0, 27, 88, 0, 0, 35, 40, 80, 16, 3, 232, 188, 215, 0, 0, 0, 0, 0, 0, 0, 0]

/-- B's reset of the connection to 49152: 10.0.0.2:80 to 10.0.0.1:49152, RST, SEQ 5001. 60 octets. -/
def rstB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 40, 0, 1, 64, 0, 64, 6, 38, 205, 10, 0, 0, 2, 10, 0, 0, 1, 0, 80, 192, 0, 0, 0, 19, 137, 0, 0, 0, 0, 80, 4, 0, 0, 200, 4, 0, 0, 0, 0, 0, 0, 0, 0]

/-- B's UDP datagram "pong" from 10.0.0.2:7001 to 10.0.0.1:7000. 60 octets. -/
def udpToA : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 32, 0, 1, 64, 0, 64, 17, 38, 202, 10, 0, 0, 2, 10, 0, 0, 1, 27, 89, 27, 88, 0, 12, 214, 75, 112, 111, 110, 103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- B's UDP datagram "ping" from 10.0.0.2:7001 to 10.0.0.1:7999, a port nothing is bound to. 60 octets. -/
def udpNoPortB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 32, 0, 1, 64, 0, 64, 17, 38, 202, 10, 0, 0, 2, 10, 0, 0, 1, 27, 89, 31, 63, 0, 12, 210, 106, 112, 105, 110, 103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- First fragment (offset 0, MF) of B's IPv4 UDP datagram 7001 to 7000 with the 24 octets `data4`, Identification 0x4242. 60 octets. -/
def frag4a : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 36, 66, 66, 32, 0, 64, 17, 4, 133, 10, 0, 0, 2, 10, 0, 0, 1, 27, 89, 27, 88, 0, 32, 148, 233, 114, 101, 97, 115, 115, 101, 109, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Last fragment (offset 2, that is 16 octets) of the same datagram. 60 octets. -/
def frag4b : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 36, 66, 66, 0, 2, 64, 17, 36, 131, 10, 0, 0, 2, 10, 0, 0, 1, 108, 101, 100, 32, 111, 118, 101, 114, 32, 73, 80, 118, 52, 33, 33, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- First fragment (offset 0, M) of B's IPv6 UDP datagram fe80::b:7001 to fe80::a:7000 with the 24 octets `data6`, Identification 0x1234. 78 octets. -/
def frag6a : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 24, 44, 64, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 0, 0, 1, 0, 0, 18, 52, 27, 89, 27, 88, 0, 32, 169, 213, 114, 101, 97, 115, 115, 101, 109, 98]

/-- Last fragment (offset 16 octets) of the same datagram. 78 octets. -/
def frag6b : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 24, 44, 64, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 0, 0, 16, 0, 0, 18, 52, 108, 101, 100, 32, 111, 118, 101, 114, 32, 73, 80, 118, 54, 33, 33, 33]

/-- First fragment of a second IPv6 datagram (Identification 0x5678, data `late6`). 78 octets. -/
def frag6lateA : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 24, 44, 64, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 0, 0, 1, 0, 0, 86, 120, 27, 89, 27, 88, 0, 32, 178, 20, 97, 98, 97, 110, 100, 111, 110, 101]

/-- Last fragment of that second datagram. 78 octets. -/
def frag6lateB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 24, 44, 64, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 17, 0, 0, 16, 0, 0, 86, 120, 100, 32, 97, 102, 116, 101, 114, 32, 115, 105, 120, 116, 121, 32, 115, 33]

/-- B's ICMP Echo to 10.0.0.1: Identifier 0x1234, Sequence Number 1, data "fictionet ping". 60 octets. -/
def echoRequestB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 8, 0, 69, 0, 0, 42, 0, 1, 64, 0, 64, 1, 38, 208, 10, 0, 0, 2, 10, 0, 0, 1, 8, 0, 241, 38, 18, 52, 0, 1, 102, 105, 99, 116, 105, 111, 110, 101, 116, 32, 112, 105, 110, 103, 0, 0, 0, 0]

/-- B's solicited Neighbor Advertisement to fe80::a: target fe80::b, S and O set, Target Link-Layer Address 02:00:00:00:00:0b, hop limit 255. 86 octets. -/
def naB : Bytes :=
  [2, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 32, 58, 255, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 136, 0, 23, 246, 96, 0, 0, 0, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 2, 1, 2, 0, 0, 0, 0, 11]

/-- B's Neighbor Solicitation for fe80::a from fe80::b, to the solicited-node address ff02::1:ff00:a, with B's Source Link-Layer Address, hop limit 255. 86 octets. -/
def nsB : Bytes :=
  [51, 51, 255, 0, 0, 10, 2, 0, 0, 0, 0, 11, 134, 221, 96, 0, 0, 0, 0, 32, 58, 255, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255, 0, 0, 10, 135, 0, 122, 115, 0, 0, 0, 0, 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 1, 2, 0, 0, 0, 0, 11]

/-- The data of B's fragmented IPv4 datagram: "reassembled over IPv4!!!". -/
def data4 : Bytes := [114, 101, 97, 115, 115, 101, 109, 98, 108, 101, 100, 32, 111, 118, 101, 114, 32, 73, 80, 118, 52, 33, 33, 33]

/-- The data of B's fragmented IPv6 datagram: "reassembled over IPv6!!!". -/
def data6 : Bytes := [114, 101, 97, 115, 115, 101, 109, 98, 108, 101, 100, 32, 111, 118, 101, 114, 32, 73, 80, 118, 54, 33, 33, 33]

/-- The data of B's IPv6 datagram whose last fragment comes too late: "abandoned after sixty s!". -/
def late6 : Bytes := [97, 98, 97, 110, 100, 111, 110, 101, 100, 32, 97, 102, 116, 101, 114, 32, 115, 105, 120, 116, 121, 32, 115, 33]

/-- What A's user sends on the connection (D4, D12): "hello, world". -/
def hello : Bytes := [104, 101, 108, 108, 111, 44, 32, 119, 111, 114, 108, 100]

/-- What A's user sends before CLOSE (D6): "bye". -/
def bye : Bytes := [98, 121, 101]

/-- What B sends A on the connection (D4): "fictionet". -/
def fictionet : Bytes := [102, 105, 99, 116, 105, 111, 110, 101, 116]

/-- What A's user sends by UDP (D8): "ping". -/
def ping : Bytes := [112, 105, 110, 103]

/-- What B sends A by UDP (D8): "pong". -/
def pong : Bytes := [112, 111, 110, 103]

/-- The data of B's Echo (D10): "fictionet ping". -/
def pingData : Bytes := [102, 105, 99, 116, 105, 111, 110, 101, 116, 32, 112, 105, 110, 103]

end StackConsequences
