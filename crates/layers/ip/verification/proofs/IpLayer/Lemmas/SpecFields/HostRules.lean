import Ip.Facts.HostRules

/-! # Named views of `rfc/ip` host rules

Views of `WellFormed4`, `Addressed6` and the result of `meaning4`. Each view
is a structure with one named field per conjunct of the spec's definition, in
the spec's order and with the spec's text, and the two theorems between them;
proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite ChecksumVerifies toWire v4Ihl
  v4TotalLength v4Identification v4DF v4MF v4FragmentOffset v4Ttl v4Protocol v6PayloadLength
  Icmp4Message Icmp6Message withChecksum)

/-- The facts of `WellFormed4 p` (RFC 791 3.1, RFC 1122 3.2.1.1-3.2.1.2), by name. -/
structure WellFormed4Fields (p : List UInt8) : Prop where
  len_ge_20 : 20 ≤ p.length
  version_4 : byteAt p 0 / 16 = 4
  ihl_ge_5 : 5 ≤ v4Ihl p
  header_le_total : v4Ihl p * 4 ≤ v4TotalLength p
  total_le_len : v4TotalLength p ≤ p.length
  checksum_ok : ChecksumVerifies (header4 p)

/-- `WellFormed4`, read by name. -/
theorem WellFormed4.fields {p : List UInt8}
    (hview : WellFormed4 p) :
    WellFormed4Fields p := by
  obtain ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_header_le_total, x_total_le_len,
      x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_header_le_total, x_total_le_len, x_checksum_ok⟩

/-- `WellFormed4`, from its named facts. -/
theorem WellFormed4Fields.spec {p : List UInt8}
    (hview : WellFormed4Fields p) :
    WellFormed4 p := by
  obtain ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_header_le_total, x_total_le_len,
      x_checksum_ok⟩ := hview
  exact ⟨x_len_ge_20, x_version_4, x_ihl_ge_5, x_header_le_total, x_total_le_len, x_checksum_ok⟩

/-- A datagram with no options has none that is wrong. -/
theorem clean4_of_first {b : List UInt8} (first : byteAt b 0 = 69) : Clean4 b := by
  have none_ : (header4 b).drop 20 = [] := by
    apply List.drop_eq_nil_of_le
    unfold header4 v4Ihl
    rw [first]
    simp
  unfold Clean4 optionsFault4 routeOpen4
  rw [none_]
  constructor
  · simp [optionFault, FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]
  · simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]

/-- The facts of `Addressed6 cfg p` (RFC 8200 4, RFC 4291 2.5.3, 2.7), by name. -/
structure Addressed6Fields (cfg : HostConfig) (p : List UInt8) : Prop where
  dst_not_loopback : loopback6 (destination6 p) = false
  dst_ours : (cfg.own6 (destination6 p) || (multicast6 (destination6 p) && cfg.groups6 (destination6 p))) = true
  src_not_multicast : multicast6 (source6 p) = false
  src_not_loopback : loopback6 (source6 p) = false
  dst_scope_nonzero : scopeZero6 (destination6 p) = false
  dst_interface_local : interfaceLocal6 (destination6 p) = true → cfg.loopback = true

/-- `Addressed6`, read by name. -/
theorem Addressed6.fields {cfg : HostConfig} {p : List UInt8}
    (hview : Addressed6 cfg p) :
    Addressed6Fields cfg p := by
  obtain ⟨x_dst_not_loopback, x_dst_ours, x_src_not_multicast, x_src_not_loopback,
      x_dst_scope_nonzero, x_dst_interface_local⟩ := hview
  exact ⟨x_dst_not_loopback, x_dst_ours, x_src_not_multicast, x_src_not_loopback,
      x_dst_scope_nonzero, x_dst_interface_local⟩

/-- `Addressed6`, from its named facts. -/
theorem Addressed6Fields.spec {cfg : HostConfig} {p : List UInt8}
    (hview : Addressed6Fields cfg p) :
    Addressed6 cfg p := by
  obtain ⟨x_dst_not_loopback, x_dst_ours, x_src_not_multicast, x_src_not_loopback,
      x_dst_scope_nonzero, x_dst_interface_local⟩ := hview
  exact ⟨x_dst_not_loopback, x_dst_ours, x_src_not_multicast, x_src_not_loopback,
      x_dst_scope_nonzero, x_dst_interface_local⟩

section HostAcceptance
open FictionetSpec.Ip (Ipv4DestinedForHost Ipv4SourceInvalid Ipv4HostAccepts Ipv4HostDelivery
  Ipv4IncompleteSourceRoute ipv4Meaning v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast
  v4IsLoopback v4IsClassE Ipv6DestinedForNode Ipv6SourceInvalid Ipv6HostDelivery)

/-- The facts `meaning4` gives of a well formed IPv4 datagram with sound options, by name. -/
structure Meaning4Fields (p : List UInt8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (opts : List (Nat × FictionetSpec.Ip.Ipv4Option)) : Prop where
  meaning : ipv4Meaning p = some d
  options_interpreted : FictionetSpec.Ip.interpretAll
                                (FictionetSpec.Ip.frameIpv4Options 20 ((header4 p).drop 20)).items = .ok opts
  options_eq : d.header.options = opts.map Prod.snd
  dst_eq : d.header.dst = addr4 (destination4 p)
  src_eq : d.header.src = addr4 (source4 p)

/-- `meaning4`, read by name. -/
theorem meaning4_fields (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none) :
    ∃ (d : FictionetSpec.Ip.Ipv4Datagram) (opts : List (Nat × FictionetSpec.Ip.Ipv4Option)),
        Meaning4Fields p d opts := by
  obtain ⟨x_d, x_opts, x_meaning, x_options_interpreted, x_options_eq, x_dst_eq,
      x_src_eq⟩ := meaning4 p ok sound
  exact ⟨x_d, x_opts, x_meaning, x_options_interpreted, x_options_eq, x_dst_eq, x_src_eq⟩

end HostAcceptance

end FictionetSpec.Ip.Host
