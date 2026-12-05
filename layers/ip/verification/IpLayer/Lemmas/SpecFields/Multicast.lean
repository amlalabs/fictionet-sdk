import Ip.Spec.Multicast

/-! # Named views of `rfc/ip` multicast messages

Views of the IGMPv2 (RFC 2236) and MLDv2 (RFC 3810) message rules. Each view
is a structure with one named field per conjunct of the spec's definition, in
the spec's order and with the spec's text, and the two theorems between them;
proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `Igmp2Encodes` (RFC 2236 2), by name. -/
structure Igmp2EncodesFields (msg : Igmp2Message) (m : List UInt8) : Prop where
  length_eq : m.length = igmpHeaderLen
  valid : Igmp2Valid m
  meaning : Igmp2Meaning m = some msg
  checksummed : m = MulticastWire.withChecksum m 2
  max_resp_zero : (msg.kind ≠ .query → MulticastWire.byteAt m 1 = 0)

/-- `Igmp2Encodes`, read by name. -/
theorem Igmp2Encodes.fields {msg : Igmp2Message} {m : List UInt8}
    (hview : Igmp2Encodes msg m) :
    Igmp2EncodesFields msg m := by
  obtain ⟨x_length_eq, x_valid, x_meaning, x_checksummed, x_max_resp_zero⟩ := hview
  exact ⟨x_length_eq, x_valid, x_meaning, x_checksummed, x_max_resp_zero⟩

/-- `Igmp2Encodes`, from its named facts. -/
theorem Igmp2EncodesFields.spec {msg : Igmp2Message} {m : List UInt8}
    (hview : Igmp2EncodesFields msg m) :
    Igmp2Encodes msg m := by
  obtain ⟨x_length_eq, x_valid, x_meaning, x_checksummed, x_max_resp_zero⟩ := hview
  exact ⟨x_length_eq, x_valid, x_meaning, x_checksummed, x_max_resp_zero⟩

/-- The facts of `Igmp2JoinReport` (RFC 2236 3, 6), by name. -/
structure Igmp2JoinReportFields (group dst : BitVec 32) (ttl proto : Nat)
    (m : List UInt8) : Prop where
  reportable : igmpReportableGroup group
  dst_group : dst = group
  ttl_one : ttl = 1
  proto_igmp : proto = igmpProtocol
  encodes : Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group } m

/-- `Igmp2JoinReport`, read by name. -/
theorem Igmp2JoinReport.fields {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2JoinReport group dst ttl proto m) :
    Igmp2JoinReportFields group dst ttl proto m := by
  obtain ⟨x_reportable, x_dst_group, x_ttl_one, x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_reportable, x_dst_group, x_ttl_one, x_proto_igmp, x_encodes⟩

/-- `Igmp2JoinReport`, from its named facts. -/
theorem Igmp2JoinReportFields.spec {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2JoinReportFields group dst ttl proto m) :
    Igmp2JoinReport group dst ttl proto m := by
  obtain ⟨x_reportable, x_dst_group, x_ttl_one, x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_reportable, x_dst_group, x_ttl_one, x_proto_igmp, x_encodes⟩

/-- The facts of `Igmp2LeaveMessage` (RFC 2236 3, 6), by name. -/
structure Igmp2LeaveMessageFields (group dst : BitVec 32) (ttl proto : Nat)
    (m : List UInt8) : Prop where
  reportable : igmpReportableGroup group
  dst_all_routers : dst = igmpAllRouters
  ttl_one : ttl = 1
  proto_igmp : proto = igmpProtocol
  encodes : Igmp2Encodes { kind := .leave, maxRespTime := 0#8, group := group } m

/-- `Igmp2LeaveMessage`, read by name. -/
theorem Igmp2LeaveMessage.fields {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2LeaveMessage group dst ttl proto m) :
    Igmp2LeaveMessageFields group dst ttl proto m := by
  obtain ⟨x_reportable, x_dst_all_routers, x_ttl_one, x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_reportable, x_dst_all_routers, x_ttl_one, x_proto_igmp, x_encodes⟩

/-- `Igmp2LeaveMessage`, from its named facts. -/
theorem Igmp2LeaveMessageFields.spec {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2LeaveMessageFields group dst ttl proto m) :
    Igmp2LeaveMessage group dst ttl proto m := by
  obtain ⟨x_reportable, x_dst_all_routers, x_ttl_one, x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_reportable, x_dst_all_routers, x_ttl_one, x_proto_igmp, x_encodes⟩

/-- The facts of `Igmp2QueryResponse` (RFC 2236 3, 6), by name. -/
structure Igmp2QueryResponseFields (joined : BitVec 32 → Prop) (q : Igmp2Message)
    (group dst : BitVec 32) (ttl proto : Nat) (m : List UInt8) : Prop where
  is_query : q.kind = .query
  reportable : igmpReportableGroup group
  joined : joined group
  query_matches : (q.group = 0#32 ∨ q.group = group)
  dst_group : dst = group
  ttl_one : ttl = 1
  proto_igmp : proto = igmpProtocol
  encodes : Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group } m

/-- `Igmp2QueryResponse`, read by name. -/
theorem Igmp2QueryResponse.fields {joined : BitVec 32 → Prop} {q : Igmp2Message}
    {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2QueryResponse joined q group dst ttl proto m) :
    Igmp2QueryResponseFields joined q group dst ttl proto m := by
  obtain ⟨x_is_query, x_reportable, x_joined, x_query_matches, x_dst_group, x_ttl_one,
      x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_is_query, x_reportable, x_joined, x_query_matches, x_dst_group, x_ttl_one, x_proto_igmp,
      x_encodes⟩

/-- `Igmp2QueryResponse`, from its named facts. -/
theorem Igmp2QueryResponseFields.spec {joined : BitVec 32 → Prop} {q : Igmp2Message}
    {group dst : BitVec 32} {ttl proto : Nat} {m : List UInt8}
    (hview : Igmp2QueryResponseFields joined q group dst ttl proto m) :
    Igmp2QueryResponse joined q group dst ttl proto m := by
  obtain ⟨x_is_query, x_reportable, x_joined, x_query_matches, x_dst_group, x_ttl_one,
      x_proto_igmp, x_encodes⟩ := hview
  exact ⟨x_is_query, x_reportable, x_joined, x_query_matches, x_dst_group, x_ttl_one, x_proto_igmp,
      x_encodes⟩

/-- The facts of `Mld2JoinReport` (RFC 3810 5.2, 6.1), by name. -/
structure Mld2JoinReportFields (src dst group : BitVec 128) (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop where
  reportable : mldReportableGroup group
  source_valid : mldValidReportSource src
  dst_all_routers : dst = mldAllMldv2Routers
  hop_limit_one : hopLimit = 1
  next_header_icmp6 : nextHeader = MulticastWire.nhIcmpv6
  encodes : Mld2SingleReportEncodes src dst
                { recordType := .changeToExclude, multicastAddress := group } m

/-- `Mld2JoinReport`, read by name. -/
theorem Mld2JoinReport.fields {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2JoinReport src dst group hopLimit nextHeader m) :
    Mld2JoinReportFields src dst group hopLimit nextHeader m := by
  obtain ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩ := hview
  exact ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩

/-- `Mld2JoinReport`, from its named facts. -/
theorem Mld2JoinReportFields.spec {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2JoinReportFields src dst group hopLimit nextHeader m) :
    Mld2JoinReport src dst group hopLimit nextHeader m := by
  obtain ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩ := hview
  exact ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩

/-- The facts of `Mld2LeaveReport` (RFC 3810 5.2, 6.1), by name. -/
structure Mld2LeaveReportFields (src dst group : BitVec 128) (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop where
  reportable : mldReportableGroup group
  source_valid : mldValidReportSource src
  dst_all_routers : dst = mldAllMldv2Routers
  hop_limit_one : hopLimit = 1
  next_header_icmp6 : nextHeader = MulticastWire.nhIcmpv6
  encodes : Mld2SingleReportEncodes src dst
                { recordType := .changeToInclude, multicastAddress := group } m

/-- `Mld2LeaveReport`, read by name. -/
theorem Mld2LeaveReport.fields {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2LeaveReport src dst group hopLimit nextHeader m) :
    Mld2LeaveReportFields src dst group hopLimit nextHeader m := by
  obtain ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩ := hview
  exact ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩

/-- `Mld2LeaveReport`, from its named facts. -/
theorem Mld2LeaveReportFields.spec {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2LeaveReportFields src dst group hopLimit nextHeader m) :
    Mld2LeaveReport src dst group hopLimit nextHeader m := by
  obtain ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩ := hview
  exact ⟨x_reportable, x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6,
      x_encodes⟩

/-- The facts of `Mld2QueryResponse` (RFC 3810 5.1, 6.2), by name. -/
structure Mld2QueryResponseFields (joined : BitVec 128 → Prop) (qSrc : BitVec 128)
    (qHopLimit : Nat) (q : Mld2Query) (src dst group : BitVec 128) (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop where
  query_link_local : MulticastWire.v6IsLinkLocal qSrc.toNat = true
  query_hop_limit_one : qHopLimit = 1
  reportable : mldReportableGroup group
  joined : joined group
  query_matches : ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group)
  source_valid : mldValidReportSource src
  dst_all_routers : dst = mldAllMldv2Routers
  hop_limit_one : hopLimit = 1
  next_header_icmp6 : nextHeader = MulticastWire.nhIcmpv6
  encodes : Mld2SingleReportEncodes src dst
                { recordType := .modeIsExclude, multicastAddress := group } m

/-- `Mld2QueryResponse`, read by name. -/
theorem Mld2QueryResponse.fields {joined : BitVec 128 → Prop} {qSrc : BitVec 128}
    {qHopLimit : Nat} {q : Mld2Query} {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2QueryResponse joined qSrc qHopLimit q src dst group hopLimit nextHeader m) :
    Mld2QueryResponseFields joined qSrc qHopLimit q src dst group hopLimit nextHeader m := by
  obtain ⟨x_query_link_local, x_query_hop_limit_one, x_reportable, x_joined, x_query_matches,
      x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6, x_encodes⟩ := hview
  exact ⟨x_query_link_local, x_query_hop_limit_one, x_reportable, x_joined, x_query_matches,
      x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6, x_encodes⟩

/-- `Mld2QueryResponse`, from its named facts. -/
theorem Mld2QueryResponseFields.spec {joined : BitVec 128 → Prop} {qSrc : BitVec 128}
    {qHopLimit : Nat} {q : Mld2Query} {src dst group : BitVec 128} {hopLimit nextHeader : Nat}
    {m : List UInt8}
    (hview : Mld2QueryResponseFields joined qSrc qHopLimit q src dst group hopLimit nextHeader m) :
    Mld2QueryResponse joined qSrc qHopLimit q src dst group hopLimit nextHeader m := by
  obtain ⟨x_query_link_local, x_query_hop_limit_one, x_reportable, x_joined, x_query_matches,
      x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6, x_encodes⟩ := hview
  exact ⟨x_query_link_local, x_query_hop_limit_one, x_reportable, x_joined, x_query_matches,
      x_source_valid, x_dst_all_routers, x_hop_limit_one, x_next_header_icmp6, x_encodes⟩

/-- The facts of `Mld2SingleReportEncodes` (RFC 3810 5.2), by name. -/
structure Mld2SingleReportEncodesFields (src dst : BitVec 128) (rec : Mld2ReportRecord)
    (m : List UInt8) : Prop where
  length_eq : m.length = mldSingleReportLen
  type_report : MulticastWire.byteAt m 0 = mldV2ReportType
  code_zero : MulticastWire.byteAt m 1 = 0
  reserved_zero : MulticastWire.be16 m 4 = 0
  one_record : MulticastWire.be16 m 6 = 1
  record_type : MulticastWire.byteAt m 8 = rec.recordType.wireType
  aux_len_zero : MulticastWire.byteAt m 9 = 0
  no_sources : MulticastWire.be16 m 10 = 0
  group_eq : be128 m 12 = rec.multicastAddress.toNat
  checksum_ok : MulticastWire.icmp6ChecksumVerifies src dst m
  checksummed : (MulticastWire.pseudoHeader6 src dst m.length MulticastWire.nhIcmpv6 ++ m) =
                    MulticastWire.withChecksum
                      (MulticastWire.pseudoHeader6 src dst m.length MulticastWire.nhIcmpv6 ++ m) 42

/-- `Mld2SingleReportEncodes`, read by name. -/
theorem Mld2SingleReportEncodes.fields {src dst : BitVec 128} {rec : Mld2ReportRecord}
    {m : List UInt8}
    (hview : Mld2SingleReportEncodes src dst rec m) :
    Mld2SingleReportEncodesFields src dst rec m := by
  obtain ⟨x_length_eq, x_type_report, x_code_zero, x_reserved_zero, x_one_record, x_record_type,
      x_aux_len_zero, x_no_sources, x_group_eq, x_checksum_ok, x_checksummed⟩ := hview
  exact ⟨x_length_eq, x_type_report, x_code_zero, x_reserved_zero, x_one_record, x_record_type,
      x_aux_len_zero, x_no_sources, x_group_eq, x_checksum_ok, x_checksummed⟩

/-- `Mld2SingleReportEncodes`, from its named facts. -/
theorem Mld2SingleReportEncodesFields.spec {src dst : BitVec 128} {rec : Mld2ReportRecord}
    {m : List UInt8}
    (hview : Mld2SingleReportEncodesFields src dst rec m) :
    Mld2SingleReportEncodes src dst rec m := by
  obtain ⟨x_length_eq, x_type_report, x_code_zero, x_reserved_zero, x_one_record, x_record_type,
      x_aux_len_zero, x_no_sources, x_group_eq, x_checksum_ok, x_checksummed⟩ := hview
  exact ⟨x_length_eq, x_type_report, x_code_zero, x_reserved_zero, x_one_record, x_record_type,
      x_aux_len_zero, x_no_sources, x_group_eq, x_checksum_ok, x_checksummed⟩

end FictionetSpec.Ip
