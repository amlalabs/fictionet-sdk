import StackConsequences.Consequences

/-! # B's frames read by the RFC codecs

Each frame B sends in the scenarios is written out as octets in `Wire.lean`.
Here the codecs of `rfc/link`, `rfc/ip`, `rfc/tcp` and `rfc/udp` read each of
them as the scenario says it is, checked by the kernel (`decide +kernel`): so
a consequence about B's SYN is about a frame those codecs read as that SYN,
and not about octets they reject. -/

namespace StackConsequences

/-- The UDP checksum over B's and A's IPv4 addresses (RFC 768). -/
def addrsBA : Udp.IpAddrs := .v4 ipBOctets ipAOctets rfl rfl

/-- The UDP checksum over fe80::b and fe80::a (RFC 8200 8.1). -/
def addrs6BA : Udp.IpAddrs := .v6 ip6B.toList ip6A.toList (by simp) (by simp)

/-- A TCP segment B sends to A, from `sp` to `dp`, with SEQ `seq`, ACK field
`ack` and these control bits, as `BtoA` and `BCtl` have it. -/
def tcpFromB (f : Bytes) (sp dp : UInt16) (syn ack psh rst fin : Bool) (seq ackNo : UInt32)
    (opts : List TcpProtoSpec.TcpOption) (data : Bytes) : Bool :=
  (tcp4Of f).any fun x => decide (
    x.eth.src = macB ∧ x.eth.dst = macA ∧ x.eth.tag = none ∧ x.ip.header.src = ipB ∧
    x.ip.header.dst = ipA ∧ x.ip.header.options = [] ∧ x.ip.header.tos = 0 ∧
    x.seg.header.srcPort = sp ∧ x.seg.header.dstPort = dp ∧
    x.seg.header.flags.cwr = false ∧ x.seg.header.flags.ece = false ∧ x.seg.header.flags.urg = false ∧
    x.seg.header.flags.psh = psh ∧ x.seg.header.flags.syn = syn ∧ x.seg.header.flags.ack = ack ∧
    x.seg.header.flags.rst = rst ∧ x.seg.header.flags.fin = fin ∧
    x.seg.header.seq = seq ∧ x.seg.header.ack = ackNo ∧ x.seg.options = opts ∧ x.seg.data = data)

theorem synB_reads :
    tcpFromB synB 40000 80 true false false false false 1000 0 [.mss 1460] [] = true := by
  decide +kernel

theorem synB_window : (tcp4Of synB).any (fun x => decide (x.seg.header.window = 64240)) = true := by
  decide +kernel

theorem ackNoConnB_reads :
    tcpFromB ackNoConnB 40001 81 false true false false false 7000 9000 [] [] = true := by
  decide +kernel

theorem rstB_reads : tcpFromB rstB 80 49152 false false false true false 5001 0 [] [] = true := by
  decide +kernel

theorem arpReplyB_reads :
    (arpOf arpReplyB).any (fun p => decide (p.hrd = Link.Arp.hrdEthernet ∧
      p.pro = Link.Eth.etherTypeIPv4 ∧ p.op = Link.Arp.opReply ∧ p.sha = macB.toList ∧
      p.spa = ipBOctets ∧ p.tha = macA.toList ∧ p.tpa = ipAOctets)) = true ∧
    (ethOf arpReplyB).any (fun e => decide (e.src = macB ∧ e.dst = macA)) = true := by
  decide +kernel

theorem arpRequestB_reads :
    (arpOf arpRequestB).any (fun p => decide (p.hrd = Link.Arp.hrdEthernet ∧
      p.pro = Link.Eth.etherTypeIPv4 ∧ p.op = Link.Arp.opRequest ∧ p.sha = macB.toList ∧
      p.spa = ipBOctets ∧ p.tpa = ipAOctets)) = true ∧
    (ethOf arpRequestB).any (fun e => decide (e.src = macB ∧ e.dst = Link.Eth.broadcast)) = true := by
  decide +kernel

/-- A UDP datagram B sends to A over IPv4, with the RFC 768 checksum. -/
def udpFromB (f : Bytes) (sp dp : Nat) (data : Bytes) : Bool :=
  (udp4Of f).any fun x => decide (
    x.eth.src = macB ∧ x.eth.dst = macA ∧ x.ip.header.src = ipB ∧ x.ip.header.dst = ipA ∧
    x.hdr.srcPort = sp ∧ x.hdr.dstPort = dp ∧ x.data = data ∧
    x.hdr.checksum = Udp.transmittedChecksum (Udp.computedChecksum addrsBA x.ip.payload))

theorem udpToA_reads : udpFromB udpToA 7001 7000 pong = true := by decide +kernel

theorem udpNoPortB_reads : udpFromB udpNoPortB 7001 7999 ping = true := by decide +kernel

/-- The two IPv4 fragments: Identification 0x4242, protocol 17, offsets 0 and
2 (16 octets), More Fragments on the first only; their data together is one
UDP datagram from 7001 to 7000 with the RFC 768 checksum and the data
`data4`. -/
theorem frag4_reads :
    (v4Of frag4a).any (fun a => (v4Of frag4b).any fun b => decide (
      a.ip.header.identification = 0x4242 ∧ b.ip.header.identification = 0x4242 ∧
      a.ip.header.protocol = 17 ∧ b.ip.header.protocol = 17 ∧
      a.ip.header.src = ipB ∧ a.ip.header.dst = ipA ∧ b.ip.header.src = ipB ∧ b.ip.header.dst = ipA ∧
      a.ip.header.mf = true ∧ a.ip.header.fragmentOffset = 0 ∧
      b.ip.header.mf = false ∧ b.ip.header.fragmentOffset = 2 ∧ a.ip.payload.length = 16 ∧
      (Udp.parseHeader (a.ip.payload ++ b.ip.payload)).any (fun h =>
        h.srcPort == 7001 && h.dstPort == 7000 && h.length == 32 &&
        Udp.datagramData (a.ip.payload ++ b.ip.payload) h == data4 &&
        h.checksum == Udp.transmittedChecksum
          (Udp.computedChecksum addrsBA (a.ip.payload ++ b.ip.payload))) = true)) = true := by
  decide +kernel

/-- The IPv6 packet a frame carries, with its fragment data. -/
def frag6Of (f : Bytes) : Option FictionetSpec.Ip.Ipv6Packet :=
  match ethOf f with
  | some e =>
    match e.client with
    | some (et, d) => if et = Link.Eth.etherTypeIPv6 then FictionetSpec.Ip.ipv6Meaning cfg6 d else none
    | none => none
  | none => none

/-- Whether an IPv6 packet ends in fragment data. -/
instance (t : FictionetSpec.Ip.Ipv6Tail) : Decidable (∃ o, t = .fragmentData o) := by
  cases t <;> first
    | exact isTrue ⟨_, rfl⟩
    | exact isFalse (by rintro ⟨_, h⟩; cases h)

/-- Two IPv6 fragments from fe80::b to fe80::a whose data together is one UDP
datagram from 7001 to 7000 with the RFC 8200 8.1 checksum and the data `d`. -/
def frags6 (x y : Bytes) (d : Bytes) : Bool :=
  (frag6Of x).any fun a => (frag6Of y).any fun b => decide (
    a.header.src = ip6Bv ∧ b.header.src = ip6Bv ∧ a.body.length = 16 ∧
    (∃ o, a.tail = .fragmentData o) ∧ (∃ o, b.tail = .fragmentData o) ∧
    (Udp.parseHeader (a.body ++ b.body)).any (fun h =>
      h.srcPort == 7001 && h.dstPort == 7000 && h.length == 32 &&
      Udp.datagramData (a.body ++ b.body) h == d &&
      h.checksum == Udp.transmittedChecksum (Udp.computedChecksum addrs6BA (a.body ++ b.body))) = true)

theorem frag6_reads : frags6 frag6a frag6b data6 = true := by decide +kernel

theorem frag6late_reads : frags6 frag6lateA frag6lateB late6 = true := by decide +kernel

theorem echoRequestB_reads :
    (icmp4Of echoRequestB).any (fun x => decide (x.eth.src = macB ∧ x.eth.dst = macA ∧
      x.ip.header.src = ipB ∧ x.ip.header.dst = ipA ∧
      x.msg = .echo 0#8 0x1234#16 1#16 pingData)) = true := by
  decide +kernel

theorem nsB_reads :
    (ndOf nsB).any (fun x => decide (x.eth.src = macB ∧ x.ip.src = ip6B ∧
      x.ip.dst = Link.Nd.solicitedNode ip6A ∧ x.ip.hopLimit = 255 ∧ x.msg.body = .ns ip6A ∧
      Link.Nd.Option'.sourceLinkAddr macB.toList ∈ x.msg.options)) = true := by
  decide +kernel

theorem naB_reads :
    (ndOf naB).any (fun x => decide (x.eth.src = macB ∧ x.eth.dst = macA ∧ x.ip.src = ip6B ∧
      x.ip.dst = ip6A ∧ x.ip.hopLimit = 255 ∧ x.msg.body = .na false true true ip6B ∧
      Link.Nd.Option'.targetLinkAddr macB.toList ∈ x.msg.options)) = true := by
  decide +kernel

end StackConsequences
