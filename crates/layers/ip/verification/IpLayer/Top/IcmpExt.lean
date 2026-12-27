import Ip.Witnesses.Icmp6Report
import Ip.Witnesses.WireSpec
import IpLayer.Lemmas.V4.Base.Quoted
import IpLayer.Lemmas.V6.Icmp.V6BuildEchoReplyWitness

/-! # The IP layer hands an ICMP error with an RFC 4884 extension to UDP

The two Time Exceeded messages of `IpIcmpExtRecvWitnesses` (a length
attribute, the original datagram padded to 128 octets, an extension
structure), each in the datagram a router sends to the original sender:
`v4.quoted` and `v6.quoted`, which pick the transport of an ICMP error, pass
each up as an error for protocol 17 (UDP), with the record RECV_ICMP gives
(`error4`, `error6`). The record's original header is exactly the quoted IPv4
or IPv6 header, and its quoted upper-layer octets start with the original UDP
header, ports 1234 and 53: the extension structure after the padded original
datagram changes neither which transport gets the error nor where the
original header ends.

Before `quoted`, `v4.icmp` checks only the message checksum, its length and
its type (3, 11 or 12), and `v6.icmp` the decode, checksum and type
(`v6_message_of_spec`, `IcmpExtRecv.read_v6_time_exceeded_ext` in
`crates/protocols/ip`); the extension octets are covered by the checksum and read by
neither. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.IcmpExtRecv
set_option autoImplicit false

namespace IpLayerIcmpExt

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv4 datagram carrying `timeExceeded4`: from the router 203.0.113.1
to the original sender 192.0.2.1, Total Length 168, protocol 1, with its
header checksum. -/
def errorDatagram4 : List UInt8 :=
  [69, 0, 0, 168, 0, 0, 64, 0, 64, 1, 60, 82, 203, 0, 113, 1, 192, 0, 2, 1] ++ timeExceeded4

/-- The IPv6 packet carrying `timeExceeded6`: from the router 2001:db8::ff to
the original sender 2001:db8::1, Payload Length 148, Next Header 58. -/
def errorPacket6 : List UInt8 :=
  [96, 0, 0, 0, 0, 148, 58, 64,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ++ timeExceeded6

/-- The quote of `timeExceeded4`, the octets after its 8-octet header. -/
theorem quote4 : (payload4 errorDatagram4).drop 8 =
    original4 ++ List.replicate 100 0 ++ extensionStructure := by
  decide +kernel

/-- What `v4.quoted` gives on `errorDatagram4`: the error for protocol 17 (`pr8`) with the errored datagram
`te`, read as the record `r` (`error4`, its destination read as `spec`), whose original header is the
quoted IPv4 header and whose quoted octets start with the UDP header. -/
structure V4TimeExceededExt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8) : Type where
  pr8 : U8
  te : fictionet_interface_datagrams.Errored (Slice U8)
  spec : Option (List UInt8)
  r : FictionetSpec.Ip.Host.Error
  protocol_val : pr8.val = 17
  quoted_eq : v4.quoted mem host h arrived d = ok (some (.Upward (.Error pr8 te)))
  read : ReadError4 te r
  dest : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 errorDatagram4) spec
  record_eq : r = error4 errorDatagram4 spec (original4 ++ List.replicate 100 0 ++ extensionStructure)
  record_protocol : r.protocol = 17
  original_header : r.originalHeader = original4.take 20
  udp_header : r.quoted.take 8 = udpHeader4

/-- RFC 1122 3.2.2 with RFC 4884: on any host whose configuration accepts the
datagram (the hypotheses are those of `quoted_spec`), `v4.quoted` on
`errorDatagram4` hands the error up for protocol 17 with the record
`error4`, whose original header is the quoted 20-octet IPv4 header and whose
quoted upper-layer octets start with the UDP header of ports 1234 and 53. -/
theorem v4_quoted_time_exceeded_ext
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (hd : wire d.val = errorDatagram4)
    (hhl : h.header_len.val = v4HeaderLen errorDatagram4)
    (htl : h.total_len.val = v4TotalLength errorDatagram4)
    (httl : h.ttl.val = v4Ttl errorDatagram4)
    (hsrc : h.source.val = v4Src errorDatagram4)
    (hdst : h.destination.val = v4Dst errorDatagram4)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) errorDatagram4 (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6 g4 g6) errorDatagram4 (castOf arrived.link) ∧
        IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6 g4 g6) errorDatagram4 (castOf arrived.link) ∧
        IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    Nonempty (V4TimeExceededExt mem c e4 e6 g4 g6 host h arrived d) := by
  have hw : WellFormed4 errorDatagram4 := by
    unfold WellFormed4 ChecksumVerifies; decide +kernel
  have h8 : 8 ≤ (payload4 errorDatagram4).length := by decide +kernel
  have hq := quoted_spec mem c e4 e6 g4 g6 hok host h arrived d (fun _ => ⟨s4, hs4, hs4le, hs4eq⟩) errorDatagram4
    hd.symm hw hhl htl httl hsrc hdst h8 hcast_ne haddr hours hbc
  obtain ⟨ou, hou, hm⟩ := ok_of_spec hq
  rw [quote4] at hm
  have hp0 : quotedProtocol (original4 ++ List.replicate 100 0 ++ extensionStructure) = some 17 := by
    have := timeExceeded4_protocol
    rwa [show timeExceeded4.drop 8 = original4 ++ List.replicate 100 0 ++ extensionStructure by
      decide +kernel] at this
  have hp : deliveredQuotedProtocol4 (original4 ++ List.replicate 100 0 ++ extensionStructure) = some 17 := by
    unfold deliveredQuotedProtocol4; rw [hp0]; simp [Option.filter, quotedTransportEligible]
  cases ou with
  | none =>
    have := hm 17 hp
    omega
  | some up =>
    obtain ⟨pr, spec, te, hpr, -, hspec, ⟨pr8, hpr8, rfl⟩, hread⟩ := hm
    rw [hp, Option.some.injEq] at hpr
    subst hpr
    obtain ⟨hv, hre⟩ := hread
    refine ⟨{
      pr8 := pr8, te := te, spec := spec, r := _, protocol_val := hpr8, quoted_eq := hou,
      read := hre, dest := hspec, record_eq := rfl, record_protocol := ?_, original_header := ?_,
      udp_header := ?_ }⟩ <;>
      simp only [error4] <;> decide +kernel

/-- The invoking packet of `timeExceeded6`, the octets after its 8-octet
header. -/
theorem quote6 : (slice errorPacket6 40 (limit6 errorPacket6 - 40)).drop 8 =
    original6 ++ List.replicate 80 0 ++ extensionStructure := by
  decide +kernel

/-- What `v6.quoted` gives on `errorPacket6`: the record handed up `u`, read as the error for protocol 17
with the record `r`, whose original header is the quoted IPv6 header and whose quoted octets start with
the UDP header. -/
structure V6TimeExceededExt (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (r : FictionetSpec.Ip.Host.Error) : Prop where
  quoted_eq : v6.quoted h at_ false d = ok (some u)
  read : ReadUp6 u (.upward (.error 17 r))
  record_protocol : r.protocol = 17
  original_header : r.originalHeader = original6.take 40
  udp_header : r.quoted.take 8 = udpHeader6

/-- RFC 4443 2.4 (d) with RFC 4884: for the `ICMPv6` header at offset 40 of
`errorPacket6` (as the decoder finds it: `h.end` is the packet's end),
`v6.quoted` hands the error up for protocol 17 with the record `error6`,
whose original header is the quoted 40-octet IPv6 header and whose quoted
upper-layer octets start with the UDP header of ports 1234 and 53. -/
theorem v6_quoted_time_exceeded_ext (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (d : Slice U8) (hd : wire d.val = errorPacket6) (hat : at_.val = 40)
    (hsrc : h.source.val = v6Src errorPacket6) (hdst : h.destination.val = v6Dst errorPacket6)

    (hend : h.end.val = 188) :
    ∃ u r, V6TimeExceededExt h at_ d u r := by
  have hdl : d.length = 188 := by
    have := congrArg List.length hd
    simp only [wire, List.length_map] at this
    rw [show d.length = d.val.length from rfl, this]; decide +kernel
  have hq := v6_quoted_spec h at_ false d (by omega) (by rw [hd]; decide +kernel) (by omega)
    (by omega) (by omega) (by rw [hend]; scalar_tac)
    (by rw [hd, hend]; decide +kernel) (by rw [hd]; exact hsrc) (by rw [hd]; exact hdst)
  obtain ⟨ou, hou, hm⟩ := hq
  simp only [hd, hat] at hm
  rw [quote6] at hm
  have hip : invokingProtocol (original6 ++ List.replicate 80 0 ++ extensionStructure) = some 17 := by
    have := timeExceeded6_protocol
    rwa [show timeExceeded6.drop 8 = original6 ++ List.replicate 80 0 ++ extensionStructure by
      decide +kernel] at this
  have hcu : chainUpperAt (v6NextHeader (original6 ++ List.replicate 80 0 ++ extensionStructure)) 0
      ((original6 ++ List.replicate 80 0 ++ extensionStructure).drop 40) = some (17, 0) := by
    decide +kernel
  cases ou with
  | none =>
    rcases hm with ⟨hnone, -⟩ | ⟨pr, up, hrefused⟩
    · rw [hip] at hnone; cases hnone
    · have hc := hrefused.chain_upper; have hbad := hrefused.excluded
      rw [hcu, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases hbad with unsupported | short
      · omega
      · simp [quotedTransportEligible] at short
  | some u =>
    obtain ⟨pr, up, hqup⟩ := hm
    have hc := hqup.chain_upper; have hread := hqup.read
    rw [hcu, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨u, _, {
      quoted_eq := hou, read := hread, record_protocol := ?_, original_header := ?_,
      udp_header := ?_ }⟩ <;> simp only [error6] <;> decide +kernel

end IpLayerIcmpExt
