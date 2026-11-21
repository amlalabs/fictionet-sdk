import QuicConnection
import UdpWireProofs
import IpHostPaths

/-!
# QUIC on UDP

What the QUIC rules of `rfc/quic` take from below, against what the UDP rules
of `rfc/udp` give, in UDP's own definitions (`Udp.Encodes`, `Udp.Receive`,
`Udp.maxLength`, `Udp.headerLen`). Both specs write bytes as `List UInt8`.

* RFC 9000 14: "The datagram size refers to the total UDP payload size of a
  single UDP datagram carrying QUIC packets." The bytes a QUIC endpoint
  sends as a datagram (`DatagramSendOk`'s `dg`) are the data of one UDP
  datagram; the bytes it receives as a datagram (the `wire` of
  `CoalescedRecvAllowed`, whose length is `RecvConn.datagramLen`) are the
  data UDP delivers. `carried`: a datagram QUIC sends arrives as the same
  bytes.
* RFC 9000 18.2: "The default for this parameter is the maximum permitted
  UDP payload of 65527." `max_payload_agrees`: that is RFC 768's largest
  Length minus the header; `delivered_fits`: no datagram UDP delivers is
  larger.
* RFC 9000 14: "UDP datagrams MUST NOT be fragmented at the IP layer. In
  IPv4 [IPv4], the Don't Fragment (DF) bit MUST be set if possible". Over
  IPv4 the rule is on the SEND request QUIC gives IP (`IpSendOk`); then an
  IPv4 host that sends the datagram sends it whole, as one unfragmented IP
  datagram (`ipv4_unfragmented`, against rfc/ip's `Ipv4Send`). Over IPv6
  only the source can fragment, so the rule is on the packet it sends: no
  Fragment header (`Ipv6PacketOk`, with rfc/ip's `chainHasFragment`).
* RFC 9000 14.1: the 1200 bytes a client pads its Initial datagrams to are
  UDP payload bytes, and the server's discard of an Initial "carried in a UDP
  datagram with a payload that is smaller than ... 1200 bytes" reads the
  same count: `padded_initial_not_discarded`.
-/

namespace QuicSpec.OnUdp

open QuicSpec

/- RFC 9000 §18.2, verbatim:

   max_udp_payload_size (0x03):  The maximum UDP payload size parameter
      is an integer value that limits the size of UDP payloads that the
      endpoint is willing to receive.  UDP datagrams with payloads
      larger than this limit are not likely to be processed by the
      receiver.

      The default for this parameter is the maximum permitted UDP
      payload of 65527.  Values below 1200 are invalid.
-/
/- RFC 768, verbatim:

Length  is the length  in octets  of this user datagram  including  this
header  and the data.   (This  means  the minimum value of the length is
eight.)
-/
/-- RFC 9000 18.2 and RFC 768: QUIC's "maximum permitted UDP payload of
65527" is the largest UDP Length (16 bits, `Udp.maxLength`) less the 8-octet
header. -/
theorem max_payload_agrees :
    Connection.parameterDefault Connection.maxUdpPayloadSize = Udp.maxLength - Udp.headerLen := by
  decide

/-- RFC 768: no datagram UDP delivers carries more than 65527 octets of
data, QUIC's default maximum UDP payload. -/
theorem delivered_fits {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered}
    (h : Udp.Receive ctx b (.accept d)) :
    d.data.length ≤ Connection.parameterDefault Connection.maxUdpPayloadSize := by
  obtain ⟨hdr, hp, -, -, -, -, -, hdata, -⟩ := h
  rw [max_payload_agrees, hdata]
  match b, hp with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, hp =>
    simp only [Udp.parseHeader, Option.some.injEq] at hp
    subst hp
    have := Udp.be16_lt b4 b5
    simp only [Udp.datagramData, Udp.datagramBytes, List.length_drop, List.length_take,
      Udp.maxLength, Udp.headerLen]
    omega

/-- The UDP octets for QUIC datagram `dg` between ports `src` and `dst`, with
the checksum computed (RFC 768; RFC 8200 8.1). -/
def wire (sctx : Udp.SendCtx) (src dst : Nat) (dg : Bytes) : Udp.Bytes :=
  Udp.layout ⟨src, dst, dg⟩
    (Udp.transmittedChecksum (Udp.computedChecksum sctx.checksumAddrs (Udp.layout ⟨src, dst, dg⟩ 0)))

/-- The Checksum field of a laid out datagram is the one it was laid out
with. -/
theorem layout_checksum {d : Udp.Datagram} {x y : Nat} (hs : d.srcPort < 65536)
    (hd : d.dstPort < 65536) (hl : Udp.headerLen + d.data.length ≤ Udp.maxLength)
    (hx : x < 65536) (hy : y < 65536) (e : Udp.layout d x = Udp.layout d y) : x = y := by
  have w : ∀ z, z < 65536 →
      Udp.Header.Writable ⟨d.srcPort, d.dstPort, Udp.headerLen + d.data.length, z⟩ :=
    fun z hz => ⟨hs, hd, by simp [Udp.headerLen], by unfold Udp.maxLength at hl; dsimp only; omega, hz⟩
  have px := Udp.parseHeader_headerBytes _ (w x hx) d.data
  have py := Udp.parseHeader_headerBytes _ (w y hy) d.data
  rw [← Udp.layout_eq] at px py
  rw [e, py] at px
  simp only [Option.some.injEq, Udp.Header.mk.injEq] at px
  exact px.2.2.2.symm

/- RFC 9000 §14, verbatim:

   A UDP datagram can include one or more QUIC packets.  The datagram
   size refers to the total UDP payload size of a single UDP datagram
   carrying QUIC packets.  The datagram size includes one or more QUIC
   packet headers and protected payloads, but not the UDP or IP headers.
-/
/-- RFC 9000 14 and RFC 768: a QUIC datagram of at most 65527 bytes is the
data of a UDP datagram the UDP sender rules allow (`Udp.Encodes`), and a
receiver whose IP addresses are the ones the checksum covered accepts it
and delivers exactly those bytes, so the QUIC receiver reads the datagram
the QUIC sender wrote. -/
theorem carried (sctx : Udp.SendCtx) {src dst : Nat} {dg : Bytes} (hs : src < 65536)
    (hd : dst < 65536) (hl : dg.length ≤ Connection.parameterDefault Connection.maxUdpPayloadSize)
    (ctx : Udp.RecvCtx) (haddrs : ctx.addrs = sctx.checksumAddrs)
    (hsrc : ctx.sourceInvalid = false) (hi : Udp.SpecificDestinationValid ctx) :
    Udp.Encodes sctx ⟨src, dst, dg⟩ (wire sctx src dst dg) ∧
      ∃ c, Udp.Receive ctx (wire sctx src dst dg)
        (.accept ⟨Udp.replyPort src, dst, dg, ctx.addrs, c, ctx.specificDestination⟩) := by
  rw [max_payload_agrees] at hl
  have hlen : Udp.headerLen + dg.length ≤ Udp.maxLength := by
    simp only [Udp.maxLength, Udp.headerLen] at hl ⊢
    omega
  have enc : Udp.Encodes sctx ⟨src, dst, dg⟩ (wire sctx src dst dg) :=
    ⟨hs, hd, hlen, _, rfl, .inl rfl⟩
  refine ⟨enc, Udp.encodes_accepted sctx _ _ enc ctx haddrs hsrc hi fun e => ?_⟩
  exfalso
  have small : ∀ l, Udp.transmittedChecksum (Udp.computedChecksum sctx.checksumAddrs l) < 65536 := by
    intro l
    unfold Udp.transmittedChecksum Udp.computedChecksum Wire.internetChecksum
    split <;> omega
  have := layout_checksum hs hd hlen (small _) (by decide) e
  exact Udp.transmittedChecksum_ne_zero _ this

/- RFC 9000 §14.1, verbatim:

   A client MUST expand the payload of all UDP datagrams carrying
   Initial packets to at least the smallest allowed maximum datagram
   size of 1200 bytes by adding PADDING frames to the Initial packet or
   by coalescing the Initial packet; see Section 12.2.

   A server MUST discard an Initial packet that is carried in a UDP
   datagram with a payload that is smaller than the smallest allowed
   maximum datagram size of 1200 bytes.
-/
/-- RFC 9000 14.1: the 1200 bytes the client pads to and the 1200 bytes the
server's discard reads are the same count of UDP payload bytes. A client
datagram with an Initial packet that meets `DatagramSendOk`, carried by UDP,
is delivered with at least 1200 bytes of data, so the server's receive rule
for that datagram (`RecvConn.datagramLen`, which `CoalescedRecvAllowed`
sets to the length of the delivered bytes) does not discard the Initial for
its size. -/
theorem padded_initial_not_discarded {c : DatagramSendCtx} {pkts : List SentPacket} {dg : Bytes}
    (h : DatagramSendOk c pkts dg) (client : c.role = .client) (init : ∃ p ∈ pkts, p.isInitial)
    {d : Udp.Delivered} (delivered : d.data = dg) (rc : RecvConn)
    (len : rc.datagramLen = d.data.length) : ¬ rc.datagramLen < 1200 := by
  have := h.2.2.2.2.2.1 client init
  rw [len, delivered]
  omega

/- RFC 9000 §14, verbatim:

   UDP datagrams MUST NOT be fragmented at the IP layer.  In IPv4
   [IPv4], the Don't Fragment (DF) bit MUST be set if possible, to
   prevent fragmentation on the path.
-/
/- RFC 1122 §3.4, verbatim (the SEND call of the IP interface carries DF):

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )
-/
/-- RFC 9000 14: the request QUIC gives IP to send a datagram sets Don't
Fragment over IPv4. It is always possible: the IP interface takes DF (RFC
1122 3.4, `Send.dontFragment`). -/
def IpSendOk (r : FictionetSpec.Ip.Host.Send) : Prop := r.ipv6 = false → r.dontFragment = true

/- RFC 791 §3.2, verbatim:

  If the Don't Fragment flag (DF) bit is set, then internet
  fragmentation of this datagram is NOT permitted, although it may be
  discarded.
-/
/-- RFC 9000 14 against rfc/ip: an IPv4 host sends a QUIC datagram whose
request sets Don't Fragment as one IP datagram that is not a fragment (More
Fragments clear, Fragment Offset 0) and carries DF, so no router fragments
it either (RFC 791 3.2). -/
theorem ipv4_unfragmented {cfg : FictionetSpec.Ip.Host.HostConfig} {st st' : FictionetSpec.Ip.Host.HostPaths}
    {now clockMs : Nat} {r : FictionetSpec.Ip.Host.Send} {hop : List UInt8}
    {wire : List FictionetSpec.Ip.Ipv4Datagram} (ok : IpSendOk r)
    (h : FictionetSpec.Ip.Host.Ipv4Send cfg st now clockMs r (.sent hop wire) st') :
    ∃ d, wire = [d] ∧ d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 := by
  obtain ⟨d, ⟨built, -, -, -⟩, how⟩ := h
  have df : d.header.df = true := by
    rw [built.2.2.2.2.2.2.2.2.1]
    exact ok built.1
  have mf := built.2.2.2.2.2.2.2.2.2.1
  have off := built.2.2.2.2.2.2.2.2.2.2.1
  rcases how with ⟨-, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨-, frag⟩
  · exact ⟨d, rfl, df, mf, off⟩
  · exact ⟨d, rfl, df, mf, off⟩
  · rw [frag.1] at df
    cases df

/- RFC 8200 §4.5, verbatim:

   The Fragment header is used by an IPv6 source to send a packet larger
   than would fit in the path MTU to its destination.  (Note: unlike
   IPv4, fragmentation in IPv6 is performed only by source nodes, not by
   routers along a packet's delivery path -- see Section 5.)  The
   Fragment header is identified by a Next Header value of 44 in the
   immediately preceding header and has the following format:
-/
/-- RFC 9000 14 over IPv6: the IPv6 packet that carries a QUIC datagram has
no Fragment header in its extension header chain (rfc/ip's
`chainHasFragment`, read from the Next Header field, byte 6, and the
headers after the 40-byte fixed header). -/
def Ipv6PacketOk (packet : List UInt8) : Prop :=
  FictionetSpec.Ip.chainHasFragment (FictionetSpec.Ip.byteAt packet 6) (packet.drop 40) = false

/-- An IPv6 packet whose Next Header is UDP (17) meets the rule; one whose
Next Header is a Fragment header (44) does not. -/
theorem ipv6_examples :
    Ipv6PacketOk (List.replicate 6 0 ++ [17] ++ List.replicate 41 0) ∧
      ¬ Ipv6PacketOk (List.replicate 6 0 ++ [44] ++ List.replicate 49 0) := by
  constructor <;> unfold Ipv6PacketOk <;> rw [FictionetSpec.Ip.chainHasFragment] <;>
    simp [FictionetSpec.Ip.byteAt, FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhHopByHop,
      FictionetSpec.Ip.nhRouting, FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhAuth]

#print axioms ipv4_unfragmented
#print axioms ipv6_examples

end QuicSpec.OnUdp
