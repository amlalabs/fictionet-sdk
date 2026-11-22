import RfcAcceptance
import Ipv6HeaderRfc
import IcmpHeaderRfc
import Ipv4HeaderRfc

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
  (pin := 8997443222923822266)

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

#rfc_acceptance IcmpHeaderRfc.icmp4_header_decode
  (witness := ⟨[], trivial⟩)
  (mutant icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]
    simp [icmp.Header.parser, IcmpHeaderRfc.next_eq] at h
    simp [Icmp4HasError, icmp4MinLength, icmpType, byteAt] at h
    revert h
    decide)
  (pin := 12626206579245049960)

#rfc_acceptance IcmpHeaderRfc.icmp6_header_decode
  (witness := ⟨[], trivial⟩)
  (mutant icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]
    simp [icmp.Header.parser, IcmpHeaderRfc.next_eq] at h
    have := h 0 0
    simp [Icmp6HasError, icmp6IsKnown, icmpType, byteAt] at this
    revert this
    decide)
  (pin := 5865496233910951387)

/-- A twenty-octet IPv4 header: version 4, IHL 5, Total Length 20. -/
def v4Min : List U8 :=
  [69#u8, 0#u8, 0#u8, 20#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 192#u8, 0#u8, 2#u8, 2#u8]

#rfc_acceptance Ipv4HeaderRfc.ipv4_header_decode
  (witness := ⟨[], trivial⟩)
  (mutant ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim v4Min
    simp [ip.ReadIpv4.new, v4Min, Ipv4HeaderRfc.next_none] at h
    simp [Ipv4HasError, v4Ihl, v4HeaderLen, v4TotalLength, byteAt, be16, beNat, List.range_succ] at h
    revert h
    decide)
  (pin := 11616318367916051975)

#rfc_coverage (spec := IpProtoSpec)
  -- Covered: each rule with the theorem that states it.
  FictionetSpec.Ip.v6Version => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6TrafficClass => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6FlowLabel => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6PayloadLength => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6NextHeader => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6HopLimit => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6Src => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.v6Dst => Ipv6HeaderRfc.ipv6_header_decode
  FictionetSpec.Ip.beNat => Ipv6HeaderRfc.ipv6_header_encode
  FictionetSpec.Ip.icmpType => IcmpHeaderRfc.icmp4_header_decode
  FictionetSpec.Ip.icmpCode => IcmpHeaderRfc.icmp4_header_decode
  FictionetSpec.Ip.icmp4MinLength => IcmpHeaderRfc.icmp4_header_decode
  FictionetSpec.Ip.icmp4CodeZeroTypes => IcmpHeaderRfc.icmp4_header_decode
  FictionetSpec.Ip.icmp4Meaning => IcmpHeaderRfc.icmp4_header_decode
  FictionetSpec.Ip.icmp6IsKnown => IcmpHeaderRfc.icmp6_header_decode
  FictionetSpec.Ip.icmp6Meaning => IcmpHeaderRfc.icmp6_header_decode
  FictionetSpec.Ip.ChecksumVerifies => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.V4HeaderTrusted => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Version => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Ihl => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4HeaderLen => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Tos => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4TotalLength => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Identification => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4ReservedFlag => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4DF => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4MF => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4FragmentOffset => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Ttl => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Protocol => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Src => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.v4Dst => Ipv4HeaderRfc.ipv4_header_decode
  FictionetSpec.Ip.frameIpv4Options => Ipv4HeaderRfc.ipv4_header_decode
  -- IPv4: the reader covers the header-level errors (`.truncated` inside the header, `.badVersion`, `.badIhl`, `.badChecksum`, `.badTotalLength`, `.reservedFlag`) and the options framing (`.optionNoLength`, `.optionBadLength`, `.nonzeroPadding`); the contents of each option (pointers, flags, Router Alert length, duplicates), `.fragmentMisaligned` and Total Length against the datagram are not checked by the reader, which ends at the header. The emitter (`PutIpv4`) has no theorem against `Ipv4Encodes` yet: it frames the options but does not check their contents. RFC 1812 5.2.2 (`V4BadIhlReportable`) is a router reporting rule.
  FictionetSpec.Ip.V4BadIhlReportable => not covered
  FictionetSpec.Ip.Ipv4OptionsError => not covered
  FictionetSpec.Ip.Ipv4HasError => not covered
  FictionetSpec.Ip.Ipv4MustReject => not covered
  FictionetSpec.Ip.Ipv4Valid => not covered
  FictionetSpec.Ip.Ipv4Encodes => not covered
  FictionetSpec.Ip.Ipv4EncoderContract => not covered
  FictionetSpec.Ip.Ipv4SecurityLevel => not covered
  -- IPv6: the readers cover the fixed header (`.truncated` below forty octets, `.badVersion`); the Payload Length bound and the extension chain walk (`ipv6Walk`) belong to the caller of these per-header codecs.
  FictionetSpec.Ip.Ipv6HasError => not covered
  FictionetSpec.Ip.Ipv6MustReject => not covered
  FictionetSpec.Ip.Ipv6Valid => not covered
  FictionetSpec.Ip.Ipv6Encodes => not covered
  FictionetSpec.Ip.Ipv6EncoderContract => not covered
  -- ICMP and ICMPv6: the readers cover `.truncated` and `.undefinedCode`; the checksum over the whole message (`.badChecksum`), octets after a fixed-length message (`.trailingOctets`) and the quoted header (`.shortQuote`) are the caller's, since the reader ends at the header; the emitter writes the checksum it is given, so `withChecksum` is the caller's too.
  FictionetSpec.Ip.Icmp4HasError => not covered
  FictionetSpec.Ip.Icmp4Encodes => not covered
  FictionetSpec.Ip.Icmp4EncoderContract => not covered
  FictionetSpec.Ip.Icmp6ChecksumVerifies => not covered
  FictionetSpec.Ip.Icmp6HasError => not covered
  FictionetSpec.Ip.Icmp6Encodes => not covered
  FictionetSpec.Ip.Icmp6EncoderContract => not covered
  -- AH and ESP: the crate reads the Authentication header's fixed fields as an extension header and has no ESP codec; no theorem yet. RFC 4884 extension objects: no code in the crate.
  FictionetSpec.Ip.AhEncodes => not covered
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
  FictionetSpec.Ip.Icmp6RateLimited => not covered
  FictionetSpec.Ip.Icmp6RejectionReport => not covered
  FictionetSpec.Ip.Icmp6ReportFor => not covered
  FictionetSpec.Ip.Icmp6SourceAddress => not covered
  FictionetSpec.Ip.Ipv4Atomic => not covered
  FictionetSpec.Ip.Ipv4DeadlineTrace => not covered
  FictionetSpec.Ip.Ipv4DestinationOptions => not covered
  FictionetSpec.Ip.Ipv4DestinedForHost => not covered
  FictionetSpec.Ip.Ipv4DfDiscardReport => not covered
  FictionetSpec.Ip.Ipv4ForwardedOptions => not covered
  FictionetSpec.Ip.Ipv4Fragmentation => not covered
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4HostAccepts => not covered
  FictionetSpec.Ip.Ipv4HostDelivery => not covered
  FictionetSpec.Ip.Ipv4HostMaySend => not covered
  FictionetSpec.Ip.Ipv4IdentificationUnique => not covered
  FictionetSpec.Ip.Ipv4IncompleteRouteAllowed => not covered
  FictionetSpec.Ip.Ipv4IncompleteSourceRoute => not covered
  FictionetSpec.Ip.Ipv4MustNotFragment => not covered
  FictionetSpec.Ip.Ipv4OriginatedOptions => not covered
  FictionetSpec.Ip.Ipv4Reassembly => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv4RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv4SourceInvalid => not covered
  FictionetSpec.Ip.Ipv4TtlExpires => not covered
  FictionetSpec.Ip.Ipv4TtlForward => not covered
  FictionetSpec.Ip.Ipv4Whole => not covered
  FictionetSpec.Ip.Ipv4WholeProcessing => not covered
  FictionetSpec.Ip.Ipv4WithinTimeout => not covered
  FictionetSpec.Ip.Ipv6AtomicProcessing => not covered
  FictionetSpec.Ip.Ipv6DestinedForNode => not covered
  FictionetSpec.Ip.Ipv6Forward => not covered
  FictionetSpec.Ip.Ipv6FragmentOf => not covered
  FictionetSpec.Ip.Ipv6Fragmentation => not covered
  FictionetSpec.Ip.Ipv6FragmenterContract => not covered
  FictionetSpec.Ip.Ipv6HostDelivery => not covered
  FictionetSpec.Ip.Ipv6IdentificationUnique => not covered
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
  FictionetSpec.Ip.Ipv6RouterAlertRequired => not covered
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
  FictionetSpec.Ip.SameIpv4Datagram => not covered
  FictionetSpec.Ip.SameIpv6Packet => not covered
  FictionetSpec.Ip.SourceRouteStep => not covered
  FictionetSpec.Ip.StandardTime => not covered
  FictionetSpec.Ip.StandardTimestamp => not covered
  FictionetSpec.Ip.StrictNextHopReachable => not covered
  FictionetSpec.Ip.TimestampReplyFor => not covered
  FictionetSpec.Ip.TimestampStamped => not covered
  FictionetSpec.Ip.TimestampStep => not covered
  FictionetSpec.Ip.TimestampValue => not covered
  FictionetSpec.Ip.TunnelIngress => not covered
  FictionetSpec.Ip.carriesIcmp6ErrorOrRedirect => not covered
  FictionetSpec.Ip.v4IsClassE => not covered
  FictionetSpec.Ip.v4IsLimitedBroadcast => not covered
  FictionetSpec.Ip.v4IsLoopback => not covered
  FictionetSpec.Ip.v4IsMulticast => not covered
  FictionetSpec.Ip.v4IsThisNetwork => not covered
  FictionetSpec.Ip.v4IsZeroBroadcast => not covered
  FictionetSpec.Ip.v6IsAllNodes => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.arrivalNetwork => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.requiredOptionAbsent => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.srcIsBroadcast => not covered
  FictionetSpec.Ip.Ipv4Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv4HostConfig.directedBroadcast => not covered
  FictionetSpec.Ip.Ipv4HostConfig.memberOf => not covered
  FictionetSpec.Ip.Ipv4HostConfig.ownAddress => not covered
  FictionetSpec.Ip.Ipv6Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.memberOf => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownAnycast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicastOnIface => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.unicastDst => not covered

end IpAcceptance
