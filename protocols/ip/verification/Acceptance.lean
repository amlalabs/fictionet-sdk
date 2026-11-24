import RfcAcceptance
import Ipv6HeaderRfc
import IcmpHeaderRfc
import Ipv4Decode
import Ipv4Encode
import Ipv4EncodeComplete
import IpAuditClaudeWitnesses
import Ipv4Write
import Ipv4WriteFrag
import Ipv4Rejoin
import Ipv6Walk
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
import IpCodec

/-! # RFC acceptance: the IP, IPv6 and ICMP codecs

The top theorems of `protocols/ip`, each checked against the IP spec
(`rfc/ip`, `IpProtoSpec`). Each mutant gives a wrong answer that the spec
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
  (pin := 15800507081815154334)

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
  (pin := 10042426647656232846)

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
  (pin := 3781432035016049526)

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
  (pin := 12118941005945410756)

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
  (pin := 16024411350253032480)

/-- Four zero octets: an address. -/
def zero4 : Std.Array U8 4#usize := Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]

/-- An IPv4 header with every field zero, no data and no options. -/
def h0 : ip.Ipv4 :=
  { traffic_class := 0#u8, payload_length := 0#u16, identification := 0#u16,
    dont_fragment := false, more_fragments := false, fragment_offset := 0#u16, ttl := 0#u8,
    protocol := 0#u8, source := zero4, destination := zero4, options := ⟨0#usize, 0#usize⟩ }

#rfc_acceptance Ipv4Encode.ipv4_header_encode
  (witness := ⟨h0, sl [], trivial⟩)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Ok ⟨Std.Array.repeat 60#usize 0#u8, 20#usize, 0#usize⟩))
  (refutes := fun claim => by
    have hc := claim h0 (sl [])
    rw [WP.spec_ok] at hc
    obtain ⟨-, -, enc⟩ := hc _ rfl
    obtain ⟨d, ⟨valid, -⟩, -⟩ := enc [] (by simp [h0])
    exact valid .badVersion ⟨by decide, by decide⟩)
  (pin := 14053132128359481121)

/-- `h0` with eight octets of data: the header of `rfc/ip`'s `loopWire`, a
twenty-octet header with no options, not a fragment, and eight octets of
data. -/
def h8 : ip.Ipv4 := { h0 with payload_length := 8#u16 }

#rfc_acceptance Ipv4EncodeComplete.ipv4_header_encode_complete
  (witness := ⟨h8, sl [], trivial⟩)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    have hc := claim h8 (sl [])
    rw [WP.spec_ok] at hc
    obtain ⟨put, hp⟩ := hc _ _ AuditClaudeWitnesses.loopWire_encodes (by simp [h8, h0])
      (by simp [h8, h0]) (by simp [h8, h0, Wire.Span.of, Wire.Span.len]; decide +kernel)
      (by simp [h8]; decide +kernel) (by simp [h8, h0]; decide +kernel)
      (by simp [h8, h0]; decide +kernel)
    cases hp)
  (pin := 9965231620569126891)

#rfc_acceptance Ipv4EncodeComplete.ipv4_encoder_contract
  (witness := trivial)
  (mutant ip.PutIpv4.new := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨enc, hcon, hrun⟩ := claim
    obtain ⟨b', hb'⟩ := hcon.2 AuditClaudeWitnesses.loopDatagram
      ⟨_, _, AuditClaudeWitnesses.loopWire_encodes, rfl⟩
    have h := hrun AuditClaudeWitnesses.loopDatagram
    split at h <;> simp at h <;> rw [← h] at hb' <;> cases hb')
  (pin := 3079453593235985582)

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
  (pin := 3500291548864011038)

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
  (pin := 6747463977985042297)

#rfc_acceptance Ipv6Upper.ipv6_upper
  (witness := ⟨v6Example, 58#u8, 40#usize, 50, by simp [v6Example, Slice.length]⟩)
  (mutant ipv6.upper := fun _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim v6Example 58#u8 40#usize 50 (by simp [v6Example, Slice.length])
    rw [WP.spec_ok] at h
    revert h
    simp [FictionetSpec.Ip.Host.quotedUpper])
  (pin := 7702948510176596391)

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
  (pin := 17708814769450956738)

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
  (pin := 13824799732528768830)

#rfc_acceptance Ipv4Rejoin.ipv4_ecn
  (witness := ⟨v4Example, by simp [v4Example, Slice.length], trivial⟩)
  (mutant ipv4.ecn := fun _ => ok 1#u8)
  (refutes := fun claim => by
    have h := claim v4Example (by simp [v4Example, Slice.length])
    rw [WP.spec_ok] at h
    revert h
    simp [v4Example, v4Tos, byteAt])
  (pin := 13633119967540015487)

#rfc_acceptance Ipv4Rejoin.ipv4_rejoin
  (witness := ⟨v4Example, 20#usize, 0#u8, trivial⟩)
  (mutant ipv4.rejoin := fun u _ _ => ok (false, u))
  (refutes := fun claim => by
    have h := claim v4Example 20#usize 0#u8
    rw [WP.spec_ok] at h
    have := h.1.mpr ⟨by decide, by decide, by simp [v4Example, Slice.length], by simp [v4Example, Slice.length]⟩
    cases this)
  (pin := 4859557160095240422)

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
  (pin := 17675536941425582145)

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
  (pin := 11651535677558490379)

#rfc_acceptance Ipv6Write.ipv6_ecn_read
  (witness := ⟨v6Zero, by simp [v6Zero, Slice.length], trivial⟩)
  (mutant ipv6.ecn := fun _ => ok 1#u8)
  (refutes := fun claim => by
    have h := claim v6Zero (by simp [v6Zero, Slice.length])
    rw [WP.spec_ok] at h
    have h1 := h.1
    revert h1
    simp [v6Zero, ecnField, byteAt])
  (pin := 3671009019412688044)

/-- An eight-octet Fragment header: Next Header 17, offset 0, M=0, id=1. -/
def frag8 : Slice U8 := sl [17#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

#rfc_acceptance Ipv6Write.ipv6_fragment_read
  (witness := ⟨frag8, 0#usize, trivial⟩)
  (mutant ipv6.fragment_at := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := claim frag8 0#usize
    rw [WP.spec_ok] at h
    simp [frag8, Slice.length] at h)
  (pin := 18429217960743163374)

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
  (pin := 16066075191763783608)

#rfc_acceptance Ipv6Write.ipv6_rejoin
  (witness := ⟨v6Zero, 6#usize, 17#u8, 0#u8, trivial⟩)
  (mutant ipv6.rejoin := fun u _ _ _ => ok (false, u))
  (refutes := fun claim => by
    have h := claim v6Zero 6#usize 17#u8 0#u8
    rw [WP.spec_ok] at h
    have := h.1.mpr ⟨by simp [v6Zero, Slice.length], by simp [v6Zero, Slice.length],
      by simp [v6Zero, Slice.length]⟩
    cases this)
  (pin := 669869497359755931)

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
  (pin := 12087496257207735013)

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
  (pin := 17932040709584819873)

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
  (pin := 1409249809921193207)

/-- An ICMP Echo Request header to write. -/
def echo4Hd : icmp.Header :=
  { checksum := 0#u16, message := .V4EchoRequest { identifier := 1#u16, sequence := 1#u16 } }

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
  (pin := 12399292401338351162)

/-- An ICMPv6 Echo Request header to write. -/
def echo6Hd : icmp.Header :=
  { checksum := 0#u16, message := .V6EchoRequest { identifier := 1#u16, sequence := 1#u16 } }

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
  (pin := 4707640659528861087)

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
  (pin := 9731935956458386723)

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
  (pin := 10407253245507881188)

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
  (pin := 10934376825983610520)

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
  (pin := 3974547212135486240)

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
  (pin := 11925697610618057215)

/-- The packet `ipv6::decode` gives in the mutant: every field zero, no next header. -/
def k0 : ipv6.Packet :=
  { «end» := 0#usize, tail := .NoNext 0#usize, field := 0#usize, source := 0#u128,
    destination := 0#u128 }

#rfc_acceptance Ipv6Valid.ipv6_datagram_decode
  (witness := ⟨sl [], trivial⟩)
  (mutant ipv6.decode := fun {R} _ _ => ok (.Ok k0))
  (refutes := fun claim => by
    have h := claim (sl [])
    rw [WP.spec_ok] at h
    obtain ⟨e, he⟩ := h.1 ⟨.truncated, Or.inl (by simp), rfl⟩
    cases he)
  (pin := 1147501712487932819)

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
  (pin := 13396379290221807867)

/-- The packet `ipv6::decode` gives in the mutant: a Fragment header at offset 40, and a
Source Address of 1 for a 56-octet slice, 0 otherwise. -/
def k6Frag (p : Slice U8) : ipv6.Packet :=
  { «end» := 0#usize, tail := .Fragment 40#usize, field := 6#usize,
    source := (if p.length = 56 then 1#u128 else 0#u128), destination := 0#u128 }

#rfc_acceptance Ipv6Fragment.same_ipv6_packet
  (witness := ⟨sl [], sl [], trivial⟩)
  (mutant ipv6.decode := fun {R} _ p => ok (.Ok (k6Frag p)))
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
  (pin := 14307731620708862773)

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
  (pin := 9495764134796537043)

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
  (pin := 560540126458295487)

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
  (pin := 5933813553105744008)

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
  (pin := 6900246141097244441)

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
        trivial, trivial⟩
    have h0 := wp_bind_ok (hrun (.echo 0 1 1 []))
    have h1 := wp_bind_ok h0
    have hspec : none = enc (.echo 0 1 1 []) := wp_ok_val (x := none) h1
    obtain ⟨b, hb⟩ := hcon.2 (.echo 0 1 1 []) ⟨_, henc⟩
    rw [← hspec] at hb
    cases hb)
  (pin := 5767726371928773613)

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
  (pin := 13104073749665010865)

/-! ## The forms of an address

Each mutant answers "no" for every address; it is refuted on an address of
the form: 224.0.0.1, 255.255.255.255, 127.0.0.1, 240.0.0.0, 0.0.0.0 and
ff02::1. -/

#rfc_acceptance IpAddress.multicast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_multicast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 3758096385#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsMulticast; decide)) (by simp))
  (pin := 2369424542313859123)

#rfc_acceptance IpAddress.limited_broadcast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_limited_broadcast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967295#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsLimitedBroadcast; decide)) (by simp))
  (pin := 4301139619599833022)

#rfc_acceptance IpAddress.loopback4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_loopback4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 2130706433#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsLoopback; decide)) (by simp))
  (pin := 14818378604935563132)

#rfc_acceptance IpAddress.class_e4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_class_e4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 4026531840#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsClassE v4IsLimitedBroadcast; decide)) (by simp))
  (pin := 12373750501616665881)

#rfc_acceptance IpAddress.this_network4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_this_network4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsThisNetwork; decide)) (by simp))
  (pin := 3000191601683327511)

#rfc_acceptance IpAddress.zero_broadcast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_zero_broadcast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsZeroBroadcast; decide)) (by simp))
  (pin := 13172736717414976416)

#rfc_acceptance IpAddress.all_nodes6_rfc
  (witness := ⟨0#u128, trivial⟩)
  (mutant address.is_all_nodes6 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 338963523518870617245727861364146307073#u128
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v6IsAllNodes; decide)) (by simp))
  (pin := 1867685288858684544)

#rfc_acceptance Ipv6FragmentOf.ipv6_fragment_of
  (witness := ⟨plain, sl [], trivial⟩)
  (mutant ipv6.fragment_at := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := claim Ipv6Walk.C IpAcceptanceFacts.frag6aS
    have hv : Ipv6Valid Ipv6Walk.C
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) IpAcceptanceFacts.frag6aS.val) := by
      rw [IpAcceptanceFacts.frag6aS_wire]; exact IpAcceptanceFacts.frag6a_valid_C
    obtain ⟨r, hr, hok⟩ := Ipv4Decode.ok_of_spec (Ipv6Valid.ipv6_datagram_decode IpAcceptanceFacts.frag6aS)
    obtain ⟨k, rfl⟩ := hok.2 hv
    obtain ⟨r', hr', hm⟩ := Ipv4Decode.ok_of_spec (Ipv6Walk.ipv6_packet_decode IpAcceptanceFacts.frag6aS)
    rw [hr] at hr'
    simp only [Result.ok.injEq] at hr'
    subst hr'
    obtain ⟨m, hmean, htail, -⟩ := hm
    obtain ⟨-, q, e, hq, -, -, hqt, -⟩ := IpAcceptanceFacts.fragA_of_C
    rw [hmean, Option.some.injEq] at hq
    subst hq
    rw [hqt] at htail
    have hkt : ∃ a, k.tail = .Fragment a := by
      cases hk : k.tail with
      | Fragment a => exact ⟨a, rfl⟩
      | Upper _ _ => rw [hk] at htail; cases htail
      | Ipsec _ _ => rw [hk] at htail; cases htail
      | NoNext _ => rw [hk] at htail; cases htail
    obtain ⟨a, ha⟩ := hkt
    rw [hr, WP.spec_ok] at h
    have h2 := h k a rfl ha
    rw [WP.spec_ok] at h2
    obtain ⟨fr, hfr, -⟩ := h2
    cases hfr)
  (pin := 11245115756889445332)

/-- An Authentication Header as a sender writes it (RFC 4302 2.2 to 2.4): Next
Header 17, Payload Len 4 (24 octets), reserved zero, SPI 256, sequence 1, and
twelve octets of ICV. -/
def ahHeader : Slice U8 := sl ([17#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] ++
  List.replicate 12 0#u8) (by simp)

#rfc_acceptance Ipv6EncodeChain.ah_valid_spec
  (witness := ⟨sl [], 0#usize, by simp, trivial⟩)
  (mutant ipv6.ah_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim ahHeader 0#usize (by simp [ahHeader])
    rw [WP.spec_ok] at h
    have ha : ∃ a, AhEncodes true a
        ((List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) ahHeader.val).drop (0#usize : Usize).val) :=
      ⟨⟨BitVec.ofNat 8 17, 0, BitVec.ofNat 32 256, BitVec.ofNat 32 1, List.replicate 12 0, []⟩, by
        simp only [ahHeader, sl_val]
        unfold AhEncodes
        decide +kernel⟩
    exact absurd (h.mpr ha) (by simp))
  (pin := 17549281334496342738)

/-- The node the decoder reads for: no option beyond its own, every protocol. -/
def nodeC : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

#rfc_acceptance Ipv6Encoder.ipv6_encoder_contract
  (witness := ⟨ipv6.Receiver, ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes, nodeC,
    fun _ => rfl, fun _ => rfl, fun _ => ⟨0#u64, rfl, by simp [nodeC]⟩, trivial⟩)
  (mutant ipv6.encode := fun {R} _ out _ _ _ _ => ok (none, out))
  (refutes := fun claim => by
    have h := claim ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes nodeC
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨0#u64, rfl, by simp [nodeC]⟩)
    obtain ⟨-, hC, -⟩ := h
    obtain ⟨p, hp⟩ := FictionetSpec.Ip.Witness.example6_encodes nodeC
    have hl : FictionetSpec.Ip.Witness.example6.length ≤ Usize.max := by
      have : FictionetSpec.Ip.Witness.example6.length = 50 := by decide +kernel
      rw [this]; scalar_tac
    obtain ⟨_, _, _, _, _, hw⟩ := hC p _ hp hl
    rw [WP.spec_ok] at hw
    obtain ⟨n, hn, -⟩ := hw
    cases hn)
  (pin := 11973790484927755357)

#rfc_coverage (spec := IpProtoSpec)
  -- Covered: each rule with the theorem that states it. The theorems also state the layout
  -- the rules are written in (`v4Version` to `v4Dst`, `frameIpv4Options`, `v6Version` to
  -- `v6Dst`, `icmpType`, `icmpCode`, `icmp4Meaning`, `icmp6Meaning`, ...): those return numbers,
  -- flags and messages, not propositions, so they are no rules and are not counted here.
  -- The decoder refuses exactly the octets that break a must-reject rule (`Ipv4MustReject`), naming the rule (`Ipv4HasError`: a cut datagram, the version, the IHL, the checksum, Total Length, and each option that does not frame or breaks a rule of its definition, through `Ipv4OptionsError`), and accepts every other with its meaning and a trusted header; the may-reject rules (the reserved flag, a misaligned fragment, a repeated option, two source routes, padding not zero) are its caller's.
  FictionetSpec.Ip.Ipv4HasError => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.Ipv4MustReject => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.ChecksumVerifies => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.V4HeaderTrusted => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.Ipv4OptionsError => Ipv4Decode.ipv4_header_decode
  -- The emitter sends only encodings: every header it builds, with data of the length it was given, meets `Ipv4Encodes`, the Security levels included.
  FictionetSpec.Ip.Ipv4Encodes => Ipv4Encode.ipv4_header_encode
  -- The slice writer leaves an encoding of the datagram it was asked for, over any data.
  FictionetSpec.Ip.Ipv4Encodes => Ipv4Write.ipv4_header_write
  FictionetSpec.Ip.Ipv4SecurityLevel => Ipv4Encode.ipv4_header_encode
  -- RFC 1812 5.2.2 (`V4BadIhlReportable`) is decided by `icmp::reportable_v4_bad_ihl`.
  FictionetSpec.Ip.V4BadIhlReportable => IcmpEncoder.icmp4_bad_ihl_reportable
  FictionetSpec.Ip.Ipv4Valid => Ipv4Decode.ipv4_datagram_decode
  -- The encoder that hands `PutIpv4::new` a datagram's fields and the octets of its options
  -- area sends an encoding of every datagram it answers and answers every datagram that has one.
  FictionetSpec.Ip.Ipv4EncoderContract => Ipv4EncodeComplete.ipv4_encoder_contract
  -- IPv6: the packet decoder refuses only a packet that breaks a rule, naming it (`Ipv6HasError`: a cut packet, the version, and each error the header walk `ipv6Walk` stops at or records), and accepts a packet only with its meaning (`ipv6Meaning`).
  FictionetSpec.Ip.Ipv6HasError => Ipv6Walk.ipv6_packet_decode
  -- `ipv6::decode` refuses every must-reject packet and accepts every valid one.
  FictionetSpec.Ip.Ipv6MustReject => Ipv6Valid.ipv6_datagram_decode
  FictionetSpec.Ip.Ipv6Valid => Ipv6Valid.ipv6_datagram_decode
  FictionetSpec.Ip.Ipv6Encodes => Ipv6Write.ipv6_header_write
  -- `ipv6::encode`, for every node (`Ipv6Config`, given to it as `ipv6::Recognizes`): every packet it writes is an encoding of the packet it was given, and every encoding that fits in memory is one it writes for some input; so the encoder answering with those writes meets the contract.
  FictionetSpec.Ip.Ipv6EncoderContract => Ipv6Encoder.ipv6_encoder_contract
  -- ICMP and ICMPv6: `read_v4` and `read_v6` cover whole-message decoding (`Icmp4HasError`, `Icmp6HasError`, `Icmp6ChecksumVerifies`); `write` + `put16` + quote checks + `Internet` / `pseudo6` cover `Icmp4Encodes`, `Icmp6Encodes`, `Icmp4EncoderContract` and `Icmp6EncoderContract`.
  FictionetSpec.Ip.Icmp4HasError => IcmpMessage.icmp4_message_decode
  FictionetSpec.Ip.Icmp4Encodes => IcmpWrite.icmp4_write_seal
  FictionetSpec.Ip.Icmp4EncoderContract => IcmpEncoder.icmp4_encoder_contract
  FictionetSpec.Ip.Icmp6ChecksumVerifies => IcmpMessage.icmp6_message_decode
  FictionetSpec.Ip.Icmp6HasError => IcmpMessage.icmp6_message_decode
  FictionetSpec.Ip.Icmp6Encodes => IcmpWrite.icmp6_write_seal
  FictionetSpec.Ip.Icmp6EncoderContract => IcmpEncoder.icmp6_encoder_contract
  -- AH: `ipv6::ah_valid`, the encoder's check of an Authentication Header it sends after the header chain, takes exactly the octets that are an AH encoding (`AhEncodes true`, IPv6 alignment). The emitter `ip::PutExtension` for AH is not proved.
  FictionetSpec.Ip.AhEncodes => Ipv6EncodeChain.ah_valid_spec
  -- ESP: the crate has no ESP codec (the encoder only checks the SPI and length of ESP it sends after the chain, `ipv6::esp_valid`); left for the owner to decide. RFC 4884 extension objects: no code in the crate.
  FictionetSpec.Ip.EspEncodes => not covered
  FictionetSpec.Ip.EspPlaintextEncodes => not covered
  FictionetSpec.Ip.IcmpExtensionEncodes => not covered
  FictionetSpec.Ip.Icmp4ExtendedEncodes => not covered
  FictionetSpec.Ip.Icmp6ExtendedEncodes => not covered
  -- Host, router and engine rules (addresses, forwarding, fragmentation and reassembly, ICMP
  -- origination and actions, path MTU, IPsec state): state and behavior beyond the codec, no code
  -- in this crate.
  FictionetSpec.Ip.EchoReplyFor => not covered
  FictionetSpec.Ip.EcnReassembly => not covered
  FictionetSpec.Ip.Icmp4AllowedAction => not covered
  FictionetSpec.Ip.Icmp4ErrorFor => not covered
  FictionetSpec.Ip.Icmp4ErrorForbidden => not covered
  FictionetSpec.Ip.Icmp4ErrorResponse => not covered
  FictionetSpec.Ip.Icmp4ErrorSuppressed => not covered
  FictionetSpec.Ip.Icmp4Quote => not covered
  FictionetSpec.Ip.Icmp6AllowedAction => not covered
  FictionetSpec.Ip.Icmp6EchoReplyFor => not covered
  FictionetSpec.Ip.Icmp6ErrorFor => not covered
  FictionetSpec.Ip.Icmp6ErrorForbidden => not covered
  FictionetSpec.Ip.Icmp6ErrorResponse => not covered
  FictionetSpec.Ip.Icmp6ForwardReport => not covered
  FictionetSpec.Ip.Icmp6MessageAction => not covered
  FictionetSpec.Ip.Icmp6NotForCongestion => not covered
  FictionetSpec.Ip.Icmp6Quote => not covered
  FictionetSpec.Ip.Icmp6RateLimited => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean): a premise of its ipArrive6Ok, and reached through Host.Whole.whole's Reject6 -> Icmp6RejectionReport -> Icmp6ReportFor; for burst 10, 10 per second (ipHostChoices). RFC 4443 2.4(f): "an IPv6 node MUST limit the rate of ICMPv6 error messages it originates."
  FictionetSpec.Ip.Icmp6RejectionReport => not covered
  FictionetSpec.Ip.Icmp6ReportFor => not covered
  FictionetSpec.Ip.Icmp6SourceAddress => not covered
  FictionetSpec.Ip.Ipv4Atomic => Ipv4Rows.ipv4_atomic
  FictionetSpec.Ip.Ipv4DeadlineTrace => not covered
  FictionetSpec.Ip.Ipv4DestinationOptions => not covered
  FictionetSpec.Ip.Ipv4DestinedForHost => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's recv4 -> Recv4 -> Accepted4 -> Addressed4, with the bridge FictionetSpec.Ip.Host.addressed4_iff (rfc/ip/IpHostRules.lean). RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that is not destined for the host."
  FictionetSpec.Ip.Ipv4DfDiscardReport => not covered
  FictionetSpec.Ip.Ipv4ForwardedOptions => not covered
  FictionetSpec.Ip.Ipv4Fragmentation => not covered
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4HostAccepts => not covered
  FictionetSpec.Ip.Ipv4HostDelivery => not covered
  FictionetSpec.Ip.Ipv4HostMaySend => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's send4 -> Ipv4Send -> Ipv4Sendable -> Ipv4Built, on the ipSendOk request domain; the layer never sends to a link-layer broadcast, so the 3.3.6 clause does not bind. RFC 1122 3.2.1.7: "A host MUST NOT send a datagram with a Time-to-Live (TTL) value of zero"; 3.2.1.3: "the IP source address MUST be one of its own IP addresses (but not a broadcast or multicast address)".
  FictionetSpec.Ip.Ipv4IdentificationUnique => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean): Host.Whole.whole's send4 and out steps require Ipv4IdentificationUnique cfg.mdl. RFC 6864 4.3: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID values within one MDL for a given source address/destination address/protocol tuple."
  FictionetSpec.Ip.Ipv4IncompleteRouteAllowed => not covered
  FictionetSpec.Ip.Ipv4IncompleteSourceRoute => Ipv4Deliver.ipv4_deliver_decode
  FictionetSpec.Ip.Ipv4MustNotFragment => not covered
  FictionetSpec.Ip.Ipv4OriginatedOptions => not covered
  FictionetSpec.Ip.Ipv4Reassembly => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv4RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv4SourceInvalid => not covered
  FictionetSpec.Ip.Ipv4TtlExpires => not covered
  FictionetSpec.Ip.Ipv4TtlForward => not covered
  FictionetSpec.Ip.Ipv4Whole => Ipv4Rows.ipv4_whole
  FictionetSpec.Ip.Ipv4WholeProcessing => not covered
  FictionetSpec.Ip.Ipv4WithinTimeout => not covered
  FictionetSpec.Ip.Ipv6AtomicProcessing => not covered
  FictionetSpec.Ip.Ipv6DestinedForNode => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Accepted6 -> Addressed6, with the bridge FictionetSpec.Ip.Host.addressed6_iff (rfc/ip/IpHostRules.lean, under cfg.Valid). RFC 4291 2.5.3: "A packet received on an interface with a destination address of loopback must be dropped"; 2.8: "A host is required to recognize the following addresses as identifying itself".
  FictionetSpec.Ip.Ipv6Forward => not covered
  -- RFC 8200 4.5: a fragment's reassembly record is bound to its packet exactly when its fields are the ones `ipv6::decode` and `ipv6::fragment_at` read, for every node.
  FictionetSpec.Ip.Ipv6FragmentOf => Ipv6FragmentOf.ipv6_fragment_of
  FictionetSpec.Ip.Ipv6Fragmentation => not covered
  FictionetSpec.Ip.Ipv6FragmenterContract => not covered
  FictionetSpec.Ip.Ipv6HostDelivery => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Recv6 -> Accepted6 -> Addressed6, with the bridges FictionetSpec.Ip.Host.addressed6_iff and hostDelivery6 (rfc/ip/IpHostRules.lean). RFC 8200 4: extension headers "are not processed by any node along a packet's delivery path, until the packet reaches the node ... identified in the Destination Address field".
  FictionetSpec.Ip.Ipv6IdentificationUnique => not covered -- Layer rule, required by Host.Whole.whole's send6 and Answer6 steps, which IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) refines; the layer never fragments on send or sets an Identification on a reply, so the proof takes the single-frame branch and never discharges the uniqueness conjunct. RFC 8200 4.5: "The Identification must be different than that of any other fragmented packet sent recently with the same Source Address and Destination Address."
  FictionetSpec.Ip.Ipv6MustNotForward => not covered
  FictionetSpec.Ip.Ipv6NodeMaySend => not covered
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6PacketPaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PointToPointLoop => not covered
  FictionetSpec.Ip.Ipv6Reassembly => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  FictionetSpec.Ip.Ipv6RecommendedOrder => not covered
  FictionetSpec.Ip.Ipv6ResponseRouting => not covered
  FictionetSpec.Ip.Ipv6RouterAlertAction => not covered
  -- RFC 2711 3: `ipv6::encode` writes RSVP (protocol 46) only with a Router Alert for RSVP in Hop-by-Hop Options, as `Ipv6Encodes` asks.
  FictionetSpec.Ip.Ipv6RouterAlertRequired => Ipv6Encoder.ipv6_encoder_contract
  FictionetSpec.Ip.Ipv6SourceInvalid => not covered
  FictionetSpec.Ip.Ipv6Split => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpReceiveChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpZeroChecksumTo => not covered
  FictionetSpec.Ip.Ipv6UpperPayloadFits => not covered
  FictionetSpec.Ip.JumboTcpMssReceived => not covered
  FictionetSpec.Ip.JumboTcpMssSent => not covered
  FictionetSpec.Ip.JumboTcpUrgentSend => not covered
  FictionetSpec.Ip.OriginatedRecordRoute => not covered
  FictionetSpec.Ip.OriginatedSourceRoute => not covered
  FictionetSpec.Ip.OriginatedTimestamp => not covered
  FictionetSpec.Ip.RecordRouteStep => not covered
  FictionetSpec.Ip.ReturnRouteRule => not covered
  FictionetSpec.Ip.ReturnSourceRoute => not covered
  FictionetSpec.Ip.SameIpv4Datagram => Ipv4Rows.same_ipv4_datagram
  FictionetSpec.Ip.SameIpv6Packet => Ipv6Fragment.same_ipv6_packet
  FictionetSpec.Ip.SourceRouteStep => not covered
  FictionetSpec.Ip.StandardTime => not covered
  FictionetSpec.Ip.StandardTimestamp => not covered
  FictionetSpec.Ip.StrictNextHopReachable => not covered
  FictionetSpec.Ip.TimestampReplyFor => not covered
  FictionetSpec.Ip.TimestampStamped => not covered
  FictionetSpec.Ip.TimestampStep => not covered
  FictionetSpec.Ip.TimestampValue => not covered
  FictionetSpec.Ip.TunnelIngress => not covered
  FictionetSpec.Ip.carriesIcmp6ErrorOrRedirect => Ipv6Carries.carries_icmp6_error_rfc
  FictionetSpec.Ip.v4IsClassE => IpAddress.class_e4_rfc
  FictionetSpec.Ip.v4IsLimitedBroadcast => IpAddress.limited_broadcast4_rfc
  FictionetSpec.Ip.v4IsLoopback => IpAddress.loopback4_rfc
  FictionetSpec.Ip.v4IsMulticast => IpAddress.multicast4_rfc
  FictionetSpec.Ip.v4IsThisNetwork => IpAddress.this_network4_rfc
  FictionetSpec.Ip.v4IsZeroBroadcast => IpAddress.zero_broadcast4_rfc
  FictionetSpec.Ip.v4ReplyTargetForbidden => not covered
  FictionetSpec.Ip.v6IsAllNodes => IpAddress.all_nodes6_rfc
  FictionetSpec.Ip.Icmp4ErrorContext.arrivalNetwork => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.requiredOptionAbsent => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.srcIsBroadcast => not covered
  FictionetSpec.Ip.Ipv4Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv4HostConfig.directedBroadcast => not covered
  FictionetSpec.Ip.Ipv4HostConfig.memberOf => not covered
  FictionetSpec.Ip.Ipv4HostConfig.ownAddress => not covered -- Layer configuration, used through Ipv4DestinedForHost: proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean), where hostAddresses sets ownAddress to the configured local4 addresses, with the bridge addressed4_iff (rfc/ip/IpHostRules.lean). RFC 1122 3.2.1.3: "An incoming datagram is destined for the host if the datagram's destination address field is: (1) (one of) the host's IP address(es)".
  FictionetSpec.Ip.Ipv6Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.memberOf => not covered -- Layer configuration, used through Ipv6DestinedForNode: proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) via Addressed6 and addressed6_iff (rfc/ip/IpHostRules.lean), only for the fixed groups6 of ipHostOf (the all-nodes groups and each address's solicited-node group; the layer cannot join others). RFC 4291 2.8: a host recognizes as itself the "Multicast addresses of all other groups to which the node belongs".
  FictionetSpec.Ip.Ipv6NodeAddresses.ownAnycast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicastOnIface => not covered -- Layer configuration, used by Ipv6DestinedForNode and Icmp6EchoReplyFor: reached in IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Answer6 -> Icmp6AllowedAction; nodeAddresses sets it to all of own6, so the arrival-interface restriction is not represented. RFC 4443 4.2: the Echo Reply source "MUST be a unicast address belonging to the interface on which the Echo Request message was received".
  FictionetSpec.Ip.Ipv6NodeAddresses.unicastDst => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's reject6 -> Reject6 -> Icmp6RejectionReport -> Icmp6ReportFor -> Icmp6ErrorResponse -> Icmp6SourceAddress. RFC 4443 2.2 (a): "If the message is a response to a message sent to one of the node's unicast addresses, the Source Address of the reply MUST be that same address."

end IpAcceptance
