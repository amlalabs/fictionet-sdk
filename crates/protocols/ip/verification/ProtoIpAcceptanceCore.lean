import RfcAcceptance
import Ipv6HeaderRfc
import IcmpHeaderRfc
import Ipv4Decode
import Ipv4Encode
import Ipv4EncodeComplete
import Ip.Witnesses.Fixtures
import Ipv4Write
import Ipv4WriteFrag
import Ipv4Rejoin
import Ipv6Walk
import Ipv6DecodeField
import Ipv6Upper
import Ipv6Write
import IcmpChecksum
import IcmpWrite
import IcmpMessage
import IcmpEncoder
import IpAddress
import Ipv4Rows
import Ipv6Valid
import Ipv4Deliver
import Ipv6Fragment
import IpAcceptanceFacts
import Ipv6Carries
import Ipv6FragmentOf
import Ipv6EncodeChain
import Ipv6Encoder
import Ip.Facts.Codec
import IpExtCodec
import Ip.Witnesses.Fixtures

/-! # RFC acceptance: the IP, IPv6 and ICMP codecs

The top theorems of `crates/protocols/ip`, each checked against the IP wire spec
(`rfc/ip`, `IpWireSpec`). Each mutant gives a wrong answer that the spec
rules out on one concrete header. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace IpAcceptance

/-- A configuration that recognizes nothing beyond the spec's own content. -/
def plain : Ipv6Config := ⟨fun _ => false, fun _ => false, fun _ => 0⟩

/-- A slice of the given bytes. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- Forty octets: version 6, every other field zero. -/
def v6Zero : Slice U8 := sl (96#u8 :: List.replicate 39 0#u8) (by simp)

#rfc_acceptance Ipv6HeaderRfc.ipv6_header_decode
  (witness := ⟨plain, v6Zero, trivial⟩)
  (mutant ip.Ipv6.parse := fun _ => ok (.Err .Cut))
  (refutes := fun claim => by
    have h := claim plain v6Zero
    rw [WP.spec_ok] at h
    rcases h with ⟨-, short, -⟩ | ⟨bad, -⟩
    · simp [v6Zero] at short
    · cases bad)
  (pin := 1456608849121122390)

/-- Sixteen zero octets: an address. -/
def zero16 : Std.Array U8 16#usize := Std.Array.make 16#usize (List.replicate 16 0#u8) (by simp)

#rfc_acceptance Ipv6HeaderRfc.ipv6_header_encode
  (witness := ⟨0#u8, 0#u32, 0#u16, 0#u8, 0#u8, zero16, zero16, trivial⟩)
  (mutant ip.Ipv6.new := fun _ _ _ _ _ _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    have h := claim 0#u8 0#u32 0#u16 0#u8 0#u8 zero16 zero16
    rw [WP.spec_ok] at h
    have := h.2
    simp at this)
  (pin := 1836904297846074995)

/-- An ICMP Echo header: type 8, code 0, identifier 1, sequence number 1. -/
def echoHeader4 : Slice U8 := sl [8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

#rfc_acceptance IcmpHeaderRfc.icmp4_header_decode
  (witness := ⟨echoHeader4, trivial⟩)
  (mutant icmp.read := fun _ _ => ok (.Err .Cut))
  (refutes := fun claim => by
    have h := claim echoHeader4
    rw [WP.spec_ok] at h
    rcases h with ⟨-, t⟩ | ⟨e, -⟩
    · revert t
      simp [echoHeader4, Icmp4HasError, icmp4MinLength, icmpType, byteAt]
      decide
    · cases e)
  (pin := 16883822104625604140)

/-- An ICMPv6 Echo Request header: type 128, code 0, identifier 1, sequence
number 1. -/
def echoHeader6 : Slice U8 := sl [128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

#rfc_acceptance IcmpHeaderRfc.icmp6_header_decode
  (witness := ⟨echoHeader6, trivial⟩)
  (mutant icmp.read := fun _ _ => ok (.Err .Cut))
  (refutes := fun claim => by
    have h := claim echoHeader6
    rw [WP.spec_ok] at h
    rcases h with ⟨-, t⟩ | ⟨e, -⟩
    · have := t 0 0
      revert this
      simp [echoHeader6, Icmp6HasError, icmp6IsKnown, icmpType, byteAt]
      decide
    · cases e)
  (pin := 5892468202417998950)

/-- `rfc/ip`'s `example4` (RFC 5737 documentation addresses): twenty
octets, version 4, IHL 5, Total Length 20, TTL 64, protocol 17, from
192.0.2.1 to 192.0.2.2, with its header checksum. -/
def v4Example : Slice U8 :=
  sl [69#u8, 0#u8, 0#u8, 20#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 212#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 192#u8, 0#u8, 2#u8, 2#u8]

#rfc_acceptance Ipv4Decode.ipv4_header_decode
  (witness := ⟨v4Example, trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    have h := claim v4Example
    rw [WP.spec_ok] at h
    obtain ⟨-, t⟩ := h
    revert t
    simp [v4Example, Ipv4HasError, v4Ihl, v4HeaderLen, v4TotalLength, be16, beNat, byteAt,
      List.range_succ]
    decide)
  (pin := 12440047595877302400)

/-- Four zero octets: an address. -/
def zero4 : Std.Array U8 4#usize := Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]

/-- An IPv4 header with every field zero, no data and no options. -/
def zeroHeader4 : ip.Ipv4 :=
  { traffic_class := 0#u8, payload_length := 0#u16, identification := 0#u16,
    dont_fragment := false, more_fragments := false, fragment_offset := 0#u16, ttl := 0#u8,
    protocol := 0#u8, source := zero4, destination := zero4, options := ⟨0#usize, 0#usize⟩ }

#rfc_acceptance Ipv4Encode.ipv4_header_encode
  (witness := ⟨zeroHeader4, sl [], trivial⟩)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Ok ⟨Std.Array.repeat 60#usize 0#u8, 20#usize, 0#usize⟩))
  (refutes := fun claim => by
    have hc := claim zeroHeader4 (sl [])
    rw [WP.spec_ok] at hc
    obtain ⟨-, -, enc⟩ := hc _ rfl
    obtain ⟨d, ⟨valid, -⟩, -⟩ := enc [] (by simp [zeroHeader4])
    exact valid .badVersion ⟨by decide, by decide⟩)
  (pin := 11229938849887831579)

/-- `zeroHeader4` with eight octets of data: the header of `rfc/ip`'s `loopWire`, a
twenty-octet header with no options, not a fragment, and eight octets of
data. -/
def loopHeader4 : ip.Ipv4 := { zeroHeader4 with payload_length := 8#u16 }

#rfc_acceptance Ipv4EncodeComplete.ipv4_header_encode_complete
  (witness := ⟨loopHeader4, sl [], trivial⟩)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    have hc := claim loopHeader4 (sl [])
    rw [WP.spec_ok] at hc
    obtain ⟨put, hp⟩ := hc _ _ AuditClaudeWitnesses.loopWire_encodes (by simp [loopHeader4, zeroHeader4])
      (by simp [loopHeader4, zeroHeader4]) (by simp [loopHeader4, zeroHeader4, Wire.Span.of, Wire.Span.len]; decide +kernel)
      (by simp [loopHeader4]; decide +kernel) (by simp [loopHeader4, zeroHeader4]; decide +kernel)
      (by simp [loopHeader4, zeroHeader4]; decide +kernel)
    cases hp)
  (pin := 686969812026632628)

#rfc_acceptance Ipv4EncodeComplete.ipv4_encoder_contract
  (witness := trivial)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨enc, hcon, hrun⟩ := claim
    obtain ⟨b', hb'⟩ := hcon.2 AuditClaudeWitnesses.loopDatagram
      ⟨_, _, AuditClaudeWitnesses.loopWire_encodes, rfl⟩
    have h := hrun AuditClaudeWitnesses.loopDatagram
    split at h <;> simp at h <;> rw [← h] at hb' <;> cases hb')
  (pin := 11167092307356402651)

/-- The fields of `example4` as a sender gives them: TTL 64, protocol 17,
from 192.0.2.1 to 192.0.2.2. -/
def v4Out : ipv4.Outgoing :=
  { tos := 0#u8, identification := 1#u16, dont_fragment := false, ttl := 64#u8,
    protocol := 17#u8, source := 3221225985#u32, destination := 3221225986#u32 }

/-- Twenty octets to write a header into. -/
def twenty : Slice U8 := sl (List.replicate 20 0#u8) (by simp)

#rfc_acceptance Ipv4Write.ipv4_header_write
  (witness := ⟨twenty, v4Out, trivial⟩)
  (mutant ipv4.write := fun out _ => ok (false, out))
  (refutes := fun claim => by
    have h := claim twenty v4Out
    rw [WP.spec_ok] at h
    exact h.2 ⟨by simp [twenty, Slice.length], by simp [twenty, Slice.length]⟩)
  (pin := 4069709337189776161)

/-- `rfc/ip`'s `example6` (RFC 3849 documentation addresses): forty octets of
header, Payload Length 10, Next Header 58, Hop Limit 64, from 2001:db8::1 to
2001:db8::2, and an ICMPv6 Echo Request (identifier 1, sequence 1, data
"hi") with its checksum. -/
def v6Example : Slice U8 :=
  sl [96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 58#u8, 64#u8, 32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 32#u8, 1#u8, 13#u8, 184#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 128#u8, 0#u8, 187#u8, 218#u8,
    0#u8, 1#u8, 0#u8, 1#u8, 104#u8, 105#u8]

#rfc_acceptance Ipv6Walk.ipv6_packet_decode
  (witness := ⟨v6Example, trivial⟩)
  (mutant ipv6.decode := fun {R} _ _ => ok (.Err .Truncated))
  (refutes := fun claim => by
    have h := claim v6Example
    rw [WP.spec_ok] at h
    revert h
    simp [v6Example, Ipv6HasError, v6PacketPayloadLength, v6PayloadLength, be16, beNat, byteAt,
      List.range_succ]
    decide)
  (pin := 17421407153401387164)

/-- A fixed header whose Next Header, octet 6, names an ESP (50), and no octet of the ESP. -/
def v6EspCut : Slice U8 :=
  sl ([96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 50#u8, 64#u8] ++ List.replicate 32 0#u8) (by simp)

-- The mutant points at the ESP, octet 40, and not at the octet that names it.
#rfc_acceptance Ipv6DecodeField.decode_ipsec_field_spec
  (witness := ⟨v6EspCut, trivial⟩)
  (mutant ipv6.decode := fun {R} _ _ => ok (.Err (.IpsecMalformed 40#usize 40#usize)))
  (refutes := fun claim => by
    have h := claim v6EspCut
    rw [WP.spec_ok] at h
    have field := h _ _ rfl
    have first : (ipv6Walk ⟨fun _ => false, fun _ => true, fun _ => 0⟩
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) v6EspCut.val)).exts.length = 0 := by
      simp only [v6EspCut, sl_val]
      decide +kernel
    rw [List.eq_nil_of_length_eq_zero first] at field
    simp at field)
  (pin := 1907606436857299727)

#rfc_acceptance Ipv6Upper.ipv6_upper
  (witness := ⟨v6Example, 58#u8, 40#usize, 50, by simp [v6Example, Slice.length]⟩)
  (mutant ipv6.upper := fun _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim v6Example 58#u8 40#usize 50 (by simp [v6Example, Slice.length])
    rw [WP.spec_ok] at h
    revert h
    simp [FictionetSpec.Ip.Host.quotedUpper, FictionetSpec.Ip.Host.quotedUpperBy])
  (pin := 11683739582305487420)

#rfc_acceptance Ipv6Upper.ipv6_quoted_protocol
  (witness := ⟨v6Example, by simp [v6Example, Slice.length], by decide, 58#u8, by decide⟩)
  (mutant ipv6.upper := fun _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim v6Example (by simp [v6Example, Slice.length]) (by decide) 58#u8 (by decide)
    rw [WP.spec_ok] at h
    have hq : FictionetSpec.Ip.Host.quotedProtocol6
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) v6Example.val) = some (58, 40) := by
      decide
    rw [hq] at h
    cases h)
  (pin := 5362073329098671682)

#rfc_acceptance Ipv4Rejoin.ipv4_quoted
  (witness := ⟨v4Example, trivial⟩)
  (mutant ipv4.quoted := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim v4Example
    rw [WP.spec_ok] at h
    rcases h with h | h
    · revert h
      simp [v4Example, quotedProtocol, v4Version, v4Ihl, byteAt]
      decide
    · revert h
      simp [v4Example, v4HeaderLen, v4Ihl, byteAt, Slice.length]
      decide)
  (pin := 2901089428516953241)

#rfc_acceptance Ipv4Rejoin.ipv4_ecn
  (witness := ⟨v4Example, by simp [v4Example, Slice.length], trivial⟩)
  (mutant ipv4.ecn := fun _ => ok 1#u8)
  (refutes := fun claim => by
    have h := claim v4Example (by simp [v4Example, Slice.length])
    rw [WP.spec_ok] at h
    revert h
    simp [v4Example, v4Tos, byteAt])
  (pin := 12334666401008944541)

#rfc_acceptance Ipv4Rejoin.ipv4_rejoin
  (witness := ⟨v4Example, 20#usize, 0#u8, trivial⟩)
  (mutant ipv4.rejoin := fun u _ _ => ok (false, u))
  (refutes := fun claim => by
    have h := claim v4Example 20#usize 0#u8
    rw [WP.spec_ok] at h
    have := h.1.mpr ⟨by decide, by decide, by simp [v4Example, Slice.length], by simp [v4Example, Slice.length]⟩
    cases this)
  (pin := 1783825515811220562)

/-- An outgoing IPv6 header for UDP (Next Header 17). -/
def v6Out : ipv6.Outgoing :=
  { traffic_class := 0#u8, flow_label := 0#u32, next_header := 17#u8, hop_limit := 64#u8,
    source := 0#u128, destination := 0#u128 }

/-- Forty zero octets to write an IPv6 header into. -/
def forty : Slice U8 := sl (List.replicate 40 0#u8) (by simp)

#rfc_acceptance Ipv6Write.ipv6_header_write
  (witness := ⟨plain, forty, v6Out, trivial⟩)
  (mutant ipv6.write := fun out _ => ok (false, out))
  (refutes := fun claim => by
    have h := claim plain forty v6Out
    rw [WP.spec_ok] at h
    exact h.2 ⟨by simp [forty, Slice.length], by simp [forty, Slice.length], by decide⟩)
  (pin := 5850821908755627315)

#rfc_acceptance Ipv6Write.ipv6_fixed_read
  (witness := ⟨plain, v6Zero, trivial⟩)
  (mutant ipv6.fixed := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim plain v6Zero
    rw [WP.spec_ok] at h
    rcases h with ⟨short, -⟩ | ⟨-, bad⟩
    · simp [v6Zero] at short
    · revert bad
      simp [v6Zero, Ipv6HasError, v6Version, byteAt]
      decide)
  (pin := 9730540005779857984)

#rfc_acceptance Ipv6Write.ipv6_ecn_read
  (witness := ⟨v6Zero, by simp [v6Zero, Slice.length], trivial⟩)
  (mutant ipv6.ecn := fun _ => ok 1#u8)
  (refutes := fun claim => by
    have h := claim v6Zero (by simp [v6Zero, Slice.length])
    rw [WP.spec_ok] at h
    have h1 := h.1
    revert h1
    simp [v6Zero, ecnField, byteAt])
  (pin := 18671207413017138)

/-- An eight-octet Fragment header: Next Header 17, offset 0, M=0, id=1. -/
def frag8 : Slice U8 := sl [17#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

#rfc_acceptance Ipv6Write.ipv6_fragment_read
  (witness := ⟨frag8, 0#usize, trivial⟩)
  (mutant ipv6.fragment_at := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := claim frag8 0#usize
    rw [WP.spec_ok] at h
    simp [frag8, Slice.length] at h)
  (pin := 16329388957943112596)

def frag0 : ipv6.Fragment :=
  { next_header := 17#u8, offset := 0#u16, more := false, identification := 1#u32 }

#rfc_acceptance Ipv6Write.ipv6_fragment_write
  (witness := ⟨frag0, trivial⟩)
  (mutant ipv6.fragment_octets := fun _ => ok (Std.Array.repeat 8#usize 0#u8))
  (refutes := fun claim => by
    have h := claim frag0
    rw [WP.spec_ok] at h
    have hnh := h.2.1
    revert hnh
    simp [frag0, byteAt])
  (pin := 9115835049574971550)

#rfc_acceptance Ipv6Write.ipv6_rejoin
  (witness := ⟨v6Zero, 6#usize, 17#u8, 0#u8, trivial⟩)
  (mutant ipv6.rejoin := fun u _ _ _ => ok (false, u))
  (refutes := fun claim => by
    have h := claim v6Zero 6#usize 17#u8 0#u8
    rw [WP.spec_ok] at h
    have := h.1.mpr ⟨by simp [v6Zero, Slice.length], by simp [v6Zero, Slice.length],
      by simp [v6Zero, Slice.length]⟩
    cases this)
  (pin := 5452772106510140826)

/-- An ICMPv6 Echo Request header with its checksum field zero: type 128,
code 0. -/
def echoZero6 : Slice U8 := sl [128#u8, 0#u8, 0#u8, 0#u8]

#rfc_acceptance IcmpChecksum.icmp6_checksum
  (witness := ⟨0#u128, 0#u128, echoZero6, trivial⟩)
  (mutant icmp.checksum6 := fun _ _ _ => ok 0#u16)
  (refutes := fun claim => by
    have h := claim 0#u128 0#u128 echoZero6
    rw [WP.spec_ok] at h
    have v := h.mp rfl
    revert v
    simp [echoZero6, Icmp6ChecksumVerifies, ChecksumVerifies, pseudoHeader6, natBytes, toWire,
      nhIcmpv6, List.range_succ]
    decide +kernel)
  (pin := 3836501382714079666)

#rfc_acceptance IcmpChecksum.icmp6_seal
  (witness := ⟨0#u128, 0#u128, echoZero6, trivial⟩)
  (mutant icmp.seal6 := fun _ _ m => ok (true, m))
  (refutes := fun claim => by
    have h := claim 0#u128 0#u128 echoZero6
    rw [WP.spec_ok] at h
    have v := (h.2.2 (by simp [echoZero6, Slice.length])).2.1
    revert v
    simp [echoZero6, withChecksum, overwrite, pseudoHeader6, natBytes, toWire, nhIcmpv6, List.range_succ]
    decide +kernel)
  (pin := 4588827698000830196)

/-- An ICMP Echo header with its checksum field zero: type 8, code 0. -/
def echoZero4 : Slice U8 := sl [8#u8, 0#u8, 0#u8, 0#u8]

#rfc_acceptance IcmpChecksum.icmp4_seal
  (witness := ⟨echoZero4, trivial⟩)
  (mutant icmp.seal4 := fun m => ok (true, m))
  (refutes := fun claim => by
    have h := claim echoZero4
    rw [WP.spec_ok] at h
    have v := (h.2.2 (by simp [echoZero4, Slice.length])).2.1
    revert v
    simp [echoZero4, withChecksum, overwrite, natBytes, toWire, List.range_succ]
    decide +kernel)
  (pin := 7725552531729641680)

/-- An ICMP Echo Request header to write. -/
def echo4Hd : icmp.Header :=
  { checksum := 0#u16, message := .V4EchoRequest 0#u8 { identifier := 1#u16, sequence := 1#u16 } }

/-- Eight zero octets. -/
def zero8 : Slice U8 := sl (List.replicate 8 0#u8) (by simp)

#rfc_acceptance IcmpWrite.icmp4_write_seal
  (witness := ⟨echo4Hd, echoHeader4, trivial, trivial⟩)
  (mutant icmp.write := fun _ o => ok (.Ok 8#usize, o))
  (refutes := fun claim => by
    have h := claim echo4Hd zero8 trivial
    simp only [bind_ok] at h
    obtain ⟨⟨ok', o'⟩, hseal, _, -, hok⟩ := Ipv4Write.ok_of_spec (IcmpChecksum.icmp4_seal zero8)
    change (do let (ok', o') ← icmp.seal4 zero8; ok (core.result.Result.Ok (8#usize, ok'), o')) ⦃ _ ⦄ at h
    rw [hseal, bind_ok] at h
    change ok (core.result.Result.Ok (8#usize, ok'), o') ⦃ _ ⦄ at h
    rw [WP.spec_ok] at h
    have h8 : 4 ≤ zero8.length := by simp [zero8, Slice.length]
    have hb0 : byteAt (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) o'.val) 0 = 0 := by
      rw [(hok h8).2.2 0 (by decide) (by decide)]
      simp [zero8, byteAt]
    have hmean := h.2.2.2.2.1
    unfold icmp4Meaning at hmean
    simp [icmpType, hb0, icmp4MinLength] at hmean)
  (pin := 5232270780822563032)

/-- An ICMPv6 Echo Request header to write. -/
def echo6Hd : icmp.Header :=
  { checksum := 0#u16, message := .V6EchoRequest 0#u8 { identifier := 1#u16, sequence := 1#u16 } }

#rfc_acceptance IcmpWrite.icmp6_write_seal
  (witness := ⟨0#u128, 0#u128, echo6Hd, echoHeader6, trivial⟩)
  (mutant icmp.write := fun _ o => ok (.Ok 8#usize, o))
  (refutes := fun claim => by
    have h := claim 0#u128 0#u128 echo6Hd zero8
    simp only [bind_ok] at h
    obtain ⟨⟨ok', o'⟩, hseal, _, -, hok⟩ := Ipv4Write.ok_of_spec (IcmpChecksum.icmp6_seal 0#u128 0#u128 zero8)
    change (do let (ok', o') ← icmp.seal6 0#u128 0#u128 zero8; ok (core.result.Result.Ok (8#usize, ok'), o')) ⦃ _ ⦄ at h
    rw [hseal, bind_ok] at h
    change ok (core.result.Result.Ok (8#usize, ok'), o') ⦃ _ ⦄ at h
    rw [WP.spec_ok] at h
    have h8 : 4 ≤ zero8.length := by simp [zero8, Slice.length]
    have hb0 : byteAt (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) o'.val) 0 = 0 := by
      rw [(hok h8).2.2 0 (by decide) (by decide)]
      simp [zero8, byteAt]
    have hmean := h.2.2.2.2.1
    unfold icmp6Meaning at hmean
    simp [icmpType, hb0, icmp6IsKnown] at hmean)
  (pin := 14319678427698264908)

/-- Twenty-eight octets (20-byte header + 8-byte fragment payload). -/
def twentyEight : Slice U8 := sl (List.replicate 28 0#u8) (by simp)

-- Behavioral mutant: uses the unfragmented `ipv4.write` header writer, which
-- always writes `MF = false` and `fragment_offset = 0`, dropping the MF bit
-- when `more_fragments = true`.
#rfc_acceptance Ipv4WriteFrag.ipv4_fragment_write
  (witness := ⟨twentyEight, v4Out, true, 0#u16, trivial⟩)
  (mutant ipv4.write_fragment := fun out o _ _ => ipv4.write out o)
  (refutes := fun claim => by
    have h := claim twentyEight v4Out true 0#u16
    dsimp only at h
    obtain ⟨⟨b, out'⟩, hw, hb_spec⟩ := Ipv4Write.ok_of_spec (Ipv4Write.ipv4_header_write twentyEight v4Out)
    rw [hw, WP.spec_ok] at h
    cases b with
    | false =>
      exact hb_spec.2 ⟨by simp [twentyEight, Slice.length], by simp [twentyEight, Slice.length]⟩
    | true =>
      obtain ⟨_, _, _, _, _, _, _, d, henc, _, _, _, _, _, _, hmf_true, _⟩ := h
      obtain ⟨_, _, _, _, d', henc', _, _, _, _, _, _, hmf_false, _⟩ := hb_spec
      have hm1 := henc.2.2.2.2
      have hm2 := henc'.2.2.2.2
      rw [hm1, Option.some.injEq] at hm2
      rw [hm2, hmf_false] at hmf_true
      exact Bool.noConfusion hmf_true)
  (pin := 15678435475200353116)

/-- A header `ipv4.decode` could give: every field zero. -/
def hz : ipv4.Header :=
  { header_len := 0#usize, total_len := 0#usize, tos := 0#u8, identification := 0#u16,
    reserved := false, dont_fragment := false, more_fragments := false,
    fragment_offset := 0#u16, ttl := 0#u8, protocol := 0#u8, checksum := 0#u16,
    source := 0#u32, destination := 0#u32 }

#rfc_acceptance Ipv4Decode.ipv4_datagram_decode
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Ok hz))
  (refutes := fun claim => by
    have h := claim (sl [])
    rw [WP.spec_ok] at h
    obtain ⟨e, he⟩ := h.1 ⟨.truncated, Or.inl (by simp), rfl⟩
    cases he)
  (pin := 4984865825874250697)

/-- `v4Example` with the source 192.0.2.3 in place of 192.0.2.1. -/
def v4Other : Slice U8 :=
  sl [69#u8, 0#u8, 0#u8, 20#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 17#u8, 246#u8, 212#u8,
    192#u8, 0#u8, 2#u8, 3#u8, 192#u8, 0#u8, 2#u8, 2#u8]

#rfc_acceptance Ipv4Rows.ipv4_whole
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Ok { hz with more_fragments := true }))
  (refutes := fun claim => by
    have h := claim v4Example
    rw [WP.spec_ok] at h
    obtain ⟨d, hd, hw⟩ := h _ rfl
    have e1 : d.header.mf = false := by
      rw [(Ipv4Fields.meaning_fields hd).2.1]
      decide
    have e2 : d.header.fragmentOffset.toNat = 0 := by
      rw [(Ipv4Fields.meaning_fields hd).2.2.1]
      decide
    exact absurd (hw.mp (by unfold Ipv4Whole; exact ⟨e2, e1⟩)).2 (by decide))
  (pin := 13330186064081192661)

#rfc_acceptance Ipv4Rows.ipv4_atomic
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Ok { hz with dont_fragment := true }))
  (refutes := fun claim => by
    have h := claim v4Example
    rw [WP.spec_ok] at h
    obtain ⟨d, hd, hw⟩ := h _ rfl
    have e1 : d.header.df = false := by
      rw [(Ipv4Fields.meaning_fields hd).1]
      decide
    have ha : Ipv4Atomic d := hw.mpr (by decide)
    unfold Ipv4Atomic at ha
    simp [e1] at ha)
  (pin := 16141538116429102775)

#rfc_acceptance Ipv4Rows.same_ipv4_datagram
  (witness := ⟨sl [], sl [], trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Ok hz))
  (refutes := fun claim => by
    have h := claim v4Example v4Other
    simp only [WP.spec_ok] at h
    obtain ⟨d, d', hd, hd', hs⟩ := h hz hz rfl rfl
    have hsame : SameIpv4Datagram d d' := hs.mpr ⟨rfl, rfl, rfl, rfl⟩
    have hn : d.header.src.toNat = d'.header.src.toNat := by
      rw [hsame.1]
    rw [(Ipv4Fields.meaning_fields hd).2.2.2.2.2.1,
      (Ipv4Fields.meaning_fields hd').2.2.2.2.2.1] at hn
    revert hn
    decide)
  (pin := 3365311360060794428)

/-- The packet `ipv6::decode` gives in the mutant: every field zero, no next header. -/
def zeroPacket6 : ipv6.Packet :=
  { «end» := 0#usize, tail := .NoNext 0#usize, field := 0#usize, source := 0#u128,
    destination := 0#u128 }

#rfc_acceptance Ipv6Valid.ipv6_datagram_decode
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv6.decode := fun {R} _ _ => ok (.Ok zeroPacket6))
  (refutes := fun claim => by
    have h := claim (sl [])
    rw [WP.spec_ok] at h
    obtain ⟨e, he⟩ := h.1 ⟨.truncated, Or.inl (by simp), rfl⟩
    cases he)
  (pin := 17828036035010251232)

#rfc_acceptance Ipv4Deliver.ipv4_deliver_decode
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv4.decode := fun _ _ => ok (.Err .Option))
  (refutes := fun claim => by
    have h := claim v4Example
    rw [WP.spec_ok] at h
    have hw : List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) v4Example.val =
        FictionetSpec.Ip.Witness.example4 := by decide +kernel
    rcases h with hm | ⟨d, hd, hinc⟩
    · rw [hw] at hm
      obtain ⟨e, he, -⟩ := hm
      exact FictionetSpec.Ip.Witness.example4_valid e he
    · rw [hw] at hd
      have hi : interpretAll (FictionetSpec.Ip.Witness.frame4 FictionetSpec.Ip.Witness.example4).items
          = .ok [] := by
        decide +kernel
      have hopts := Ipv4Deliver.meaning_options hd hi
      obtain ⟨o, ho, -⟩ := hinc
      rw [hopts] at ho
      simp at ho)
  (pin := 6476724700803360144)

/-- The packet `ipv6::decode` gives in the mutant: a Fragment header at offset 40, and a
Source Address of 1 for a 56-octet slice, 0 otherwise. -/
def fragmentPacket6 (p : Slice U8) : ipv6.Packet :=
  { «end» := 0#usize, tail := .Fragment 40#usize, field := 6#usize,
    source := (if p.length = 56 then 1#u128 else 0#u128), destination := 0#u128 }

#rfc_acceptance Ipv6Fragment.same_ipv6_packet
  (witness := ⟨sl [], sl [], trivial⟩)
  (mutant ipv6.decode := fun {R} _ p => ok (.Ok (fragmentPacket6 p)))
  (refutes := fun claim => by
    have h := claim IpAcceptanceFacts.frag6aS IpAcceptanceFacts.frag6bS
    simp only [WP.spec_ok] at h
    have h2 := h _ _ 40#usize 40#usize rfl rfl rfl rfl
    obtain ⟨o, ho, hP⟩ := Ipv4Decode.ok_of_spec
      (Ipv6Write.ipv6_fragment_read IpAcceptanceFacts.frag6aS 40#usize)
    obtain ⟨o', ho', hP'⟩ := Ipv4Decode.ok_of_spec
      (Ipv6Write.ipv6_fragment_read IpAcceptanceFacts.frag6bS 40#usize)
    simp only [ho, ho', WP.spec_ok] at h2
    have hsome : ∃ fr, o = some fr := by
      cases o with
      | none =>
        exfalso
        simp [IpAcceptanceFacts.frag6aS_len] at hP
      | some fr => exact ⟨fr, rfl⟩
    have hsome' : ∃ fr, o' = some fr := by
      cases o' with
      | none =>
        exfalso
        simp [IpAcceptanceFacts.frag6bS_len] at hP'
      | some fr => exact ⟨fr, rfl⟩
    obtain ⟨fr, rfl⟩ := hsome
    obtain ⟨fr', rfl⟩ := hsome'
    have hf := h2 fr fr' FictionetSpec.Ip.Witness.fragA FictionetSpec.Ip.Witness.fragB rfl rfl
      IpAcceptanceFacts.fragA_of_C IpAcceptanceFacts.fragB_of_C
    have hsame : FictionetSpec.Ip.SameIpv6Packet FictionetSpec.Ip.Witness.fragA
        FictionetSpec.Ip.Witness.fragB := by
      unfold FictionetSpec.Ip.SameIpv6Packet
      decide +kernel
    obtain ⟨hs, -, -⟩ := hf.mp hsame
    have e1 : (if IpAcceptanceFacts.frag6aS.length = 56 then (1#u128) else 0#u128) = 1#u128 := by
      simp [IpAcceptanceFacts.frag6aS_len]
    have e2 : (if IpAcceptanceFacts.frag6bS.length = 56 then (1#u128) else 0#u128) = 0#u128 := by
      simp [IpAcceptanceFacts.frag6bS_len]
    change (if IpAcceptanceFacts.frag6aS.length = 56 then (1#u128) else 0#u128) =
      (if IpAcceptanceFacts.frag6bS.length = 56 then (1#u128) else 0#u128) at hs
    rw [e1, e2] at hs
    exact absurd hs (by decide))
  (pin := 1131941594914660662)

/-- Forty-four octets: an IPv6 header (Payload Length 4, Next Header 58, Hop
Limit 64, both addresses zero) and the first four octets of an ICMPv6
Destination Unreachable (type 1, code 4). -/
def unreach6 : Slice U8 :=
  sl ([96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 4#u8, 58#u8, 64#u8] ++ List.replicate 32 0#u8 ++
    [1#u8, 4#u8, 0#u8, 0#u8]) (by simp)

#rfc_acceptance Ipv6Carries.carries_icmp6_error_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv6.carries_icmp6_error_or_redirect := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim unreach6
    rw [WP.spec_ok] at h
    have hc := (h ⟨List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) unreach6.val,
      false, false, false⟩ rfl).mpr
    apply Bool.false_ne_true
    apply hc
    unfold carriesIcmp6ErrorOrRedirect
    exact ⟨40, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  (pin := 7850456778851982188)

/-- A sealed ICMP Echo Request: type 8, code 0, checksum 0xf7fd, identifier 1,
sequence number 1. -/
def echo4Sealed : Slice U8 := sl [8#u8, 0#u8, 247#u8, 253#u8, 0#u8, 1#u8, 0#u8, 1#u8]

#rfc_acceptance IcmpMessage.icmp4_message_decode
  (witness := ⟨echo4Sealed, trivial⟩)
  (mutant icmp.read_v4 := fun _ => ok (.Err .Checksum))
  (refutes := fun claim => by
    have h := claim echo4Sealed
    rw [WP.spec_ok] at h
    have hbad := h.2.2
    revert hbad
    simp [echo4Sealed, Icmp4HasError, ChecksumVerifies, toWire]
    decide +kernel)
  (pin := 7693898742771852163)

/-- RFC 3849 documentation addresses `2001:db8::1` and `2001:db8::2`. -/
def doc6Src : U128 := 42540766411282592856903984951653826561#u128
def doc6Dst : U128 := 42540766411282592856903984951653826562#u128

/-- The sealed ICMPv6 Echo Request from `v6Example` (identifier 1, sequence 1,
data "hi"). -/
def echo6Sealed : Slice U8 :=
  sl [128#u8, 0#u8, 187#u8, 218#u8, 0#u8, 1#u8, 0#u8, 1#u8, 104#u8, 105#u8]

#rfc_acceptance IcmpMessage.icmp6_message_decode
  (witness := ⟨doc6Src, doc6Dst, echo6Sealed, trivial⟩)
  (mutant icmp.read_v6 := fun _ _ _ => ok (.Err .Checksum))
  (refutes := fun claim => by
    have h := claim doc6Src doc6Dst echo6Sealed
    rw [WP.spec_ok] at h
    have hbad := h.2.2
    revert hbad
    simp [doc6Src, doc6Dst, echo6Sealed, Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies,
      pseudoHeader6, natBytes, toWire, nhIcmpv6, List.range_succ]
    decide +kernel)
  (pin := 4391883861385449994)

/-- A 16-octet IPv4 header with version 4, IHL 4, Total Length 16, and a valid
16-octet header checksum (RFC 1812 5.2.2). -/
def badIhl16 : Slice U8 :=
  sl [68#u8, 0#u8, 0#u8, 16#u8, 0#u8, 1#u8, 0#u8, 0#u8, 64#u8, 17#u8, 185#u8, 219#u8,
    192#u8, 0#u8, 2#u8, 1#u8]

#rfc_acceptance IcmpEncoder.icmp4_bad_ihl_reportable
  (witness := ⟨badIhl16, trivial⟩)
  (mutant icmp.reportable_v4_bad_ihl := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim badIhl16
    rw [WP.spec_ok] at h
    have hrep : V4BadIhlReportable
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) badIhl16.val) := by
      simp [badIhl16, V4BadIhlReportable, v4Version, v4Ihl, v4TotalLength, ChecksumVerifies,
        be16, beNat, byteAt, toWire, List.range_succ]
      decide +kernel
    exact Bool.false_ne_true (h.mpr hrep))
  (pin := 13536754069823804029)

private theorem wp_bind_ok {α β : Type} {x : α} {f : α → Result β} {P : β → Prop}
    (h : (ok x >>= f) ⦃ P ⦄) : f x ⦃ P ⦄ := by
  exact Eq.mp (congrArg (fun t => t ⦃ P ⦄) (bind_ok x f)) h

private theorem wp_ok_val {α : Type} {x : α} {P : α → Prop} (h : ok x ⦃ P ⦄) : P x := by
  rw [WP.spec_ok] at h; exact h

#rfc_acceptance IcmpEncoder.icmp4_encoder_contract
  (witness := trivial)
  (mutant icmp.write := fun _ o => ok (.Err .Type, o))
  (refutes := fun claim => by
    obtain ⟨enc, hcon, hrun⟩ := claim
    have henc : Icmp4Encodes (.echo 0 1 1 [])
        [8, 0, 247, 253, 0, 1, 0, 1] := by
      unfold Icmp4Encodes
      refine ⟨fun e => by cases e <;> simp [Icmp4HasError, ChecksumVerifies, icmpType, icmpCode,
        icmp4MinLength, icmp4FixedLength, icmp4CodeZeroTypes, toWire, byteAt]; decide +kernel,
        by decide +kernel, by decide +kernel,
        fun k hk => by simp [icmp4UnusedOctets, icmpType, byteAt] at hk,
        trivial, rfl⟩
    have h0 := wp_bind_ok (hrun (.echo 0 1 1 []))
    have h1 := wp_bind_ok h0
    have hspec : none = enc (.echo 0 1 1 []) := wp_ok_val (x := none) h1
    obtain ⟨b, hb⟩ := hcon.2 (.echo 0 1 1 []) ⟨_, henc⟩
    rw [← hspec] at hb
    cases hb)
  (pin := 4337628319000296916)

#rfc_acceptance IcmpEncoder.icmp6_encoder_contract
  (witness := trivial)
  (mutant icmp.write := fun _ o => ok (.Err .Type, o))
  (refutes := fun claim => by
    obtain ⟨enc, hcon, hrun⟩ := claim
    have henc : Icmp6Encodes doc6Src.bv doc6Dst.bv (.echoRequest 0 1 1 [104, 105])
        [128, 0, 187, 218, 0, 1, 0, 1, 104, 105] := by
      unfold Icmp6Encodes
      refine ⟨fun e => by cases e <;> simp [doc6Src, doc6Dst, Icmp6HasError, Icmp6ChecksumVerifies,
        ChecksumVerifies, pseudoHeader6, natBytes, toWire, nhIcmpv6, icmpType, icmpCode,
        icmp6IsKnown, byteAt, List.range_succ]; decide +kernel,
        by decide +kernel, by simp [doc6Src, doc6Dst, withChecksum, overwrite, pseudoHeader6,
          natBytes, toWire, nhIcmpv6, List.range_succ]; decide +kernel,
        by intro h; revert h; decide +kernel,
        by intro h; revert h; decide +kernel,
        by intro h; revert h; decide +kernel,
        by intro h; revert h; decide +kernel,
        by intro h; revert h; decide +kernel⟩
    have h1 := wp_bind_ok (hrun doc6Src.bv doc6Dst.bv (.echoRequest 0 1 1 [104, 105]))
    have hspec : none = enc doc6Src.bv doc6Dst.bv (.echoRequest 0 1 1 [104, 105]) :=
      wp_ok_val (x := none) h1
    obtain ⟨b, hb⟩ := hcon.2 doc6Src.bv doc6Dst.bv (.echoRequest 0 1 1 [104, 105]) ⟨_, henc⟩
    rw [← hspec] at hb
    cases hb)
  (pin := 10552809983062653865)


end IpAcceptance
