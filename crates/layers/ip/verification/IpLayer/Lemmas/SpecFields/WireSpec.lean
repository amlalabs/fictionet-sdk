import Ip.Spec.WireSpec

/-! # Named views of `rfc/ip` wire formats

Views of `Icmp4Encodes`, `Icmp6Encodes`, `Ipv4Encodes`, `Ipv6Encodes`,
`V4BadIhlReportable` and `V4HeaderTrusted`. Each view is a structure with one
named field per conjunct of the spec's definition, in the spec's order and
with the spec's text, and the two theorems between them; proofs read the facts
by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `Icmp4Encodes` (RFC 792, RFC 1122 3.2.2), by name. -/
structure Icmp4EncodesFields (x : Icmp4Message) (m : Bytes) : Prop where
  no_error : (∀ e, ¬ Icmp4HasError m e)
  meaning : icmp4Meaning m = some x
  checksummed : m = withChecksum m 2
  unused_zero : (∀ k ∈ icmp4UnusedOctets (icmpType m) (icmpCode m), byteAt m k = 0)
  quote_ok : (match (generalizing := false) x with
                | .parameterProblem c p q =>
                  (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
                  (c.toNat = 0 ∧ p.toNat = 0 ∧ V4BadIhlReportable q)
                | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q =>
                  q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
                | _ => True)
  code_known : (match (generalizing := false) x with
                  | .unknown .. | .sourceQuench .. => False
                  | .echo c _ _ _ => c.toNat = 0
                  | .destinationUnreachable c _ _ => c.toNat ≤ 15
                  | .redirect c _ _ => c.toNat ≤ 3
                  | .timeExceeded c _ => c.toNat ≤ 1
                  | .parameterProblem c _ _ => c.toNat ≤ 1
                  | _ => True)

/-- `Icmp4Encodes`, read by name. -/
theorem Icmp4Encodes.fields {x : Icmp4Message} {m : Bytes}
    (hview : Icmp4Encodes x m) :
    Icmp4EncodesFields x m := by
  obtain ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_quote_ok, x_code_known⟩ := hview
  exact ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_quote_ok, x_code_known⟩

/-- `Icmp4Encodes`, from its named facts. -/
theorem Icmp4EncodesFields.spec {x : Icmp4Message} {m : Bytes}
    (hview : Icmp4EncodesFields x m) :
    Icmp4Encodes x m := by
  obtain ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_quote_ok, x_code_known⟩ := hview
  exact ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_quote_ok, x_code_known⟩

/-- The facts of `Icmp6Encodes` (RFC 4443 2.1, 2.3, 3), by name. -/
structure Icmp6EncodesFields (src dst : BitVec 128) (x : Icmp6Message) (m : Bytes) : Prop where
  no_error : (∀ e, ¬ Icmp6HasError src dst m e)
  meaning : icmp6Meaning m = some x
  checksummed : (pseudoHeader6 src dst m.length nhIcmpv6 ++ m) =
                    withChecksum (pseudoHeader6 src dst m.length nhIcmpv6 ++ m) 42
  unused_zero : ((icmpType m = 1 ∨ icmpType m = 3) → be32 m 4 = 0)
  code_zero : ((icmpType m = 2 ∨ icmpType m = 128) → icmpCode m = 0)
  unreachable_code_le : (icmpType m = 1 → icmpCode m ≤ 6)
  time_exceeded_code_le : (icmpType m = 3 → icmpCode m ≤ 1)
  param_problem_code_le : (icmpType m = 4 → icmpCode m ≤ 3)

/-- `Icmp6Encodes`, read by name. -/
theorem Icmp6Encodes.fields {src dst : BitVec 128} {x : Icmp6Message} {m : Bytes}
    (hview : Icmp6Encodes src dst x m) :
    Icmp6EncodesFields src dst x m := by
  obtain ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_code_zero,
      x_unreachable_code_le, x_time_exceeded_code_le, x_param_problem_code_le⟩ := hview
  exact ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_code_zero,
      x_unreachable_code_le, x_time_exceeded_code_le, x_param_problem_code_le⟩

/-- `Icmp6Encodes`, from its named facts. -/
theorem Icmp6EncodesFields.spec {src dst : BitVec 128} {x : Icmp6Message} {m : Bytes}
    (hview : Icmp6EncodesFields src dst x m) :
    Icmp6Encodes src dst x m := by
  obtain ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_code_zero,
      x_unreachable_code_le, x_time_exceeded_code_le, x_param_problem_code_le⟩ := hview
  exact ⟨x_no_error, x_meaning, x_checksummed, x_unused_zero, x_code_zero,
      x_unreachable_code_le, x_time_exceeded_code_le, x_param_problem_code_le⟩

/-- The facts of `Ipv4Encodes` (RFC 791 3.1), by name. -/
structure Ipv4EncodesFields (d : Ipv4Datagram) (b : Bytes) : Prop where
  valid : Ipv4Valid b true
  length_eq : b.length = v4TotalLength b
  checksummed : b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10
  options_allowed : (∀ o ∈ d.header.options, match o with
                        | .security s _ _ _ => Ipv4SecurityLevel s
                        | .other 130 _ => False
                        | _ => True)
  meaning : ipv4Meaning b true = some d

/-- `Ipv4Encodes`, read by name. -/
theorem Ipv4Encodes.fields {d : Ipv4Datagram} {b : Bytes}
    (hview : Ipv4Encodes d b) :
    Ipv4EncodesFields d b := by
  obtain ⟨x_valid, x_length_eq, x_checksummed, x_options_allowed, x_meaning⟩ := hview
  exact ⟨x_valid, x_length_eq, x_checksummed, x_options_allowed, x_meaning⟩

/-- `Ipv4Encodes`, from its named facts. -/
theorem Ipv4EncodesFields.spec {d : Ipv4Datagram} {b : Bytes}
    (hview : Ipv4EncodesFields d b) :
    Ipv4Encodes d b := by
  obtain ⟨x_valid, x_length_eq, x_checksummed, x_options_allowed, x_meaning⟩ := hview
  exact ⟨x_valid, x_length_eq, x_checksummed, x_options_allowed, x_meaning⟩

/-- The facts of `Ipv6Encodes` (RFC 8200 3, 4), by name. -/
structure Ipv6EncodesFields (cfg : Ipv6Config) (p : Ipv6Packet) (b : Bytes) : Prop where
  valid : Ipv6Valid cfg.withIpsec b
  length_eq : b.length = 40 + v6PacketPayloadLength b
  meaning : ipv6Meaning cfg.withIpsec b = some p
  jumbo_no_fragment : (v6JumboField b ≠ none → chainHasFragment (v6NextHeader b) (v6Payload b) = false)
  router_alert : (∀ off, p.tail = .upper 46 off → ∃ e ∈ p.exts, ∃ opts,
                     e.ext = .hopByHop opts ∧ Ipv6RouterAlertRequired 46 opts)
  ext_options_ok : (∀ e ∈ p.exts, match e.ext with
                       | .hopByHop opts =>
                         (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 ∧
                         (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1
                       | .destination opts => ∀ o ∈ opts, match o with
                         | .other 5 _ => False
                         | .routerAlert _ | .jumboPayload _ => False
                         | _ => True
                       | _ => True)
  ah_encodes : (∀ off, p.tail = .ipsec nhAuth off → ∃ a, AhEncodes true a p.body)
  esp_encodes : (∀ off, p.tail = .ipsec 50 off → ∃ e, EspEncodes e p.body)
  fragment_ext_ok : ∀ e ∈ p.exts, ∀ o m i, e.ext = .fragment o m i →
                        byteAt b (e.pos + 1) = 0 ∧ (be16 b (e.pos + 2) / 2) % 4 = 0

/-- `Ipv6Encodes`, read by name. -/
theorem Ipv6Encodes.fields {cfg : Ipv6Config} {p : Ipv6Packet} {b : Bytes}
    (hview : Ipv6Encodes cfg p b) :
    Ipv6EncodesFields cfg p b := by
  obtain ⟨x_valid, x_length_eq, x_meaning, x_jumbo_no_fragment, x_router_alert, x_ext_options_ok,
      x_ah_encodes, x_esp_encodes, x_fragment_ext_ok⟩ := hview
  exact ⟨x_valid, x_length_eq, x_meaning, x_jumbo_no_fragment, x_router_alert, x_ext_options_ok,
      x_ah_encodes, x_esp_encodes, x_fragment_ext_ok⟩

/-- `Ipv6Encodes`, from its named facts. -/
theorem Ipv6EncodesFields.spec {cfg : Ipv6Config} {p : Ipv6Packet} {b : Bytes}
    (hview : Ipv6EncodesFields cfg p b) :
    Ipv6Encodes cfg p b := by
  obtain ⟨x_valid, x_length_eq, x_meaning, x_jumbo_no_fragment, x_router_alert, x_ext_options_ok,
      x_ah_encodes, x_esp_encodes, x_fragment_ext_ok⟩ := hview
  exact ⟨x_valid, x_length_eq, x_meaning, x_jumbo_no_fragment, x_router_alert, x_ext_options_ok,
      x_ah_encodes, x_esp_encodes, x_fragment_ext_ok⟩

/-- The facts of `V4BadIhlReportable`, by name. -/
structure V4BadIhlReportableFields (b : Bytes) : Prop where
  len_ge_16 : b.length ≥ 16
  version_4 : v4Version b = 4
  ihl_4 : v4Ihl b = 4
  total_ge_16 : v4TotalLength b ≥ 16
  checksum_ok : ChecksumVerifies (b.take 16)

/-- `V4BadIhlReportable`, read by name. -/
theorem V4BadIhlReportable.fields {b : Bytes}
    (hview : V4BadIhlReportable b) :
    V4BadIhlReportableFields b := by
  obtain ⟨x_len_ge_16, x_version_4, x_ihl_4, x_total_ge_16, x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_16, x_version_4, x_ihl_4, x_total_ge_16, x_checksum_ok⟩

/-- `V4BadIhlReportable`, from its named facts. -/
theorem V4BadIhlReportableFields.spec {b : Bytes}
    (hview : V4BadIhlReportableFields b) :
    V4BadIhlReportable b := by
  obtain ⟨x_len_ge_16, x_version_4, x_ihl_4, x_total_ge_16, x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_16, x_version_4, x_ihl_4, x_total_ge_16, x_checksum_ok⟩

/-- The facts of `V4HeaderTrusted`, by name. -/
structure V4HeaderTrustedFields (b : Bytes) : Prop where
  len_ge_20 : b.length ≥ 20
  version_4 : v4Version b = 4
  ihl_ge_5 : v4Ihl b ≥ 5
  len_ge_header : b.length ≥ v4HeaderLen b
  checksum_ok : ChecksumVerifies (b.take (v4HeaderLen b))

/-- `V4HeaderTrusted`, read by name. -/
theorem V4HeaderTrusted.fields {b : Bytes}
    (hview : V4HeaderTrusted b) :
    V4HeaderTrustedFields b := by
  obtain ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_len_ge_header, x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_len_ge_header, x_checksum_ok⟩

/-- `V4HeaderTrusted`, from its named facts. -/
theorem V4HeaderTrustedFields.spec {b : Bytes}
    (hview : V4HeaderTrustedFields b) :
    V4HeaderTrusted b := by
  obtain ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_len_ge_header, x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_len_ge_header, x_checksum_ok⟩

end FictionetSpec.Ip
