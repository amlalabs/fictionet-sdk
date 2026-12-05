import Ip.Spec.ProtoSpec

/-! # Named views of `rfc/ip` fragmentation and reassembly

Views of `Ipv4Fragmentation`, `Ipv4Reassembly`, `Ipv6Reassembly` and
`Ipv6Split`. Each view is a structure with one named field per conjunct of the
spec's definition, in the spec's order and with the spec's text, and the two
theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `Ipv4Fragmentation` (RFC 791 3.2), by name. -/
structure Ipv4FragmentationFields (mtu : Nat) (orig : Ipv4Datagram)
    (frags : List Ipv4Datagram) : Prop where
  df_clear : orig.header.df = false
  frags_nonempty : frags ≠ []
  mtu_ge_68 : 68 ≤ mtu
  encodes : (∃ b, Ipv4Encodes orig b)
  data_joined : (frags.map Ipv4Datagram.payload).foldr (· ++ ·) [] = orig.payload
  per_fragment : (∀ (i : Nat) (f : Ipv4Datagram), frags[i]? = some f →
                     (∃ b, Ipv4Encodes f b) ∧
                     (frags.length > 1 → f.payload ≠ []) ∧
                     let before := ((frags.take i).map (fun g => g.payload.length)).foldl (· + ·) 0
                     before % 8 = 0 ∧
                     f.header.fragmentOffset.toNat * 8 = orig.header.fragmentOffset.toNat * 8 + before ∧
                     (i + 1 < frags.length → f.header.mf = true ∧ f.payload.length % 8 = 0) ∧
                     (i + 1 = frags.length → f.header.mf = orig.header.mf) ∧
                     f.header.totalLength.toNat ≤ mtu ∧
                     f.header.totalLength.toNat = f.header.ihl.toNat * 4 + f.payload.length ∧
                     f.header.tos = orig.header.tos ∧ f.header.identification = orig.header.identification ∧
                     f.header.df = orig.header.df ∧ f.header.reservedFlag = false ∧
                     f.header.ttl = orig.header.ttl ∧ f.header.protocol = orig.header.protocol ∧
                     f.header.src = orig.header.src ∧ f.header.dst = orig.header.dst ∧
                     (i = 0 → substantive f.header.options = substantive orig.header.options) ∧
                     (i ≠ 0 → substantive f.header.options =
                       (substantive orig.header.options).filter (fun o => ipv4OptionCopied o.type)))

/-- `Ipv4Fragmentation`, read by name. -/
theorem Ipv4Fragmentation.fields {mtu : Nat} {orig : Ipv4Datagram} {frags : List Ipv4Datagram}
    (hview : Ipv4Fragmentation mtu orig frags) :
    Ipv4FragmentationFields mtu orig frags := by
  obtain ⟨x_df_clear, x_frags_nonempty, x_mtu_ge_68, x_encodes, x_data_joined,
      x_per_fragment⟩ := hview
  exact ⟨x_df_clear, x_frags_nonempty, x_mtu_ge_68, x_encodes, x_data_joined, x_per_fragment⟩

/-- `Ipv4Fragmentation`, from its named facts. -/
theorem Ipv4FragmentationFields.spec {mtu : Nat} {orig : Ipv4Datagram} {frags : List Ipv4Datagram}
    (hview : Ipv4FragmentationFields mtu orig frags) :
    Ipv4Fragmentation mtu orig frags := by
  obtain ⟨x_df_clear, x_frags_nonempty, x_mtu_ge_68, x_encodes, x_data_joined,
      x_per_fragment⟩ := hview
  exact ⟨x_df_clear, x_frags_nonempty, x_mtu_ge_68, x_encodes, x_data_joined, x_per_fragment⟩

/-- The facts of `Ipv4Reassembly` (RFC 791 3.2, RFC 815, RFC 3168 5.3), by name. -/
structure Ipv4ReassemblyFields (fs : List Ipv4Datagram) (r : Ipv4Datagram) (tdl : Nat)
    (first : Ipv4Datagram) (last : Ipv4Datagram) : Prop where
  fragments_ok : (∀ f ∈ fs, ¬ Ipv4Whole f ∧
                     ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
  same_datagram : (∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c)
  first_mem : first ∈ fs
  first_start : fragStart first = 0
  last_mem : last ∈ fs
  last_mf_clear : last.header.mf = false
  last_end : fragEnd last = tdl
  covered : (∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f)
  fits : first.header.ihl.toNat * 4 + tdl ≤ 65535
  ecn : EcnReassembly (fs.map (fun f => f.header.tos.toNat % 4)) (r.header.tos.toNat % 4)
  dscp_eq : r.header.tos.toNat / 4 = first.header.tos.toNat / 4
  header_eq : r.header = { first.header with
                mf := false, fragmentOffset := 0, tos := r.header.tos,
                totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + tdl),
                checksum := r.header.checksum }
  length_eq : r.payload.length = tdl
  payload_from : ∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f ∧
                   r.payload[k]? = f.payload[k - fragStart f]?

/-- `Ipv4Reassembly`, read by name. -/
theorem Ipv4Reassembly.fields {fs : List Ipv4Datagram} {r : Ipv4Datagram}
    (hview : Ipv4Reassembly fs r) :
    ∃ (tdl : Nat) (first : Ipv4Datagram) (last : Ipv4Datagram),
        Ipv4ReassemblyFields fs r tdl first last := by
  obtain ⟨x_fragments_ok, x_tdl, x_first, x_last, x_same_datagram, x_first_mem, x_first_start,
      x_last_mem, x_last_mf_clear, x_last_end, x_covered, x_fits, x_ecn, x_dscp_eq, x_header_eq,
      x_length_eq, x_payload_from⟩ := hview
  exact ⟨x_tdl, x_first, x_last, x_fragments_ok, x_same_datagram, x_first_mem, x_first_start,
      x_last_mem, x_last_mf_clear, x_last_end, x_covered, x_fits, x_ecn, x_dscp_eq, x_header_eq,
      x_length_eq, x_payload_from⟩

/-- `Ipv4Reassembly`, from its named facts. -/
theorem Ipv4ReassemblyFields.spec {fs : List Ipv4Datagram} {r : Ipv4Datagram} {tdl : Nat}
    {first : Ipv4Datagram} {last : Ipv4Datagram}
    (hview : Ipv4ReassemblyFields fs r tdl first last) :
    Ipv4Reassembly fs r := by
  obtain ⟨x_fragments_ok, x_same_datagram, x_first_mem, x_first_start, x_last_mem, x_last_mf_clear,
      x_last_end, x_covered, x_fits, x_ecn, x_dscp_eq, x_header_eq, x_length_eq,
      x_payload_from⟩ := hview
  exact ⟨x_fragments_ok, tdl, first, last, x_same_datagram, x_first_mem, x_first_start, x_last_mem,
      x_last_mf_clear, x_last_end, x_covered, x_fits, x_ecn, x_dscp_eq, x_header_eq, x_length_eq,
      x_payload_from⟩

/-- The facts of `Ipv6Reassembly` (RFC 8200 4.5, RFC 5722 4, RFC 3168 5.3), by name. -/
structure Ipv6ReassemblyFields (dropDuplicates : Bool) (fs : List Ipv6Fragment) (r : Bytes)
    (first : Ipv6Fragment) (last : Ipv6Fragment) : Prop where
  first_mem : first ∈ fs
  first_offset : first.offset = 0
  last_mem : last ∈ fs
  last_more_clear : last.more = false
  same_packet : (∀ a ∈ fs, ∀ c ∈ fs, SameIpv6Packet a c)
  no_overlap : (∀ (i j : Nat) (a c : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some c →
                 ¬ Ipv6Overlap dropDuplicates a c)
  stop_le_last : (∀ f ∈ fs, f.stop ≤ last.stop)
  final_stop : (∀ f ∈ fs, f.more = false → f.stop = last.stop)
  covered : (∀ k, k < last.stop → ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop)
  within_60s : (∀ a ∈ fs, ∀ c ∈ fs, c.arrival ≤ a.arrival + 60)
  ecn : EcnReassembly (fs.map (fun f => v6TrafficClass f.perFragment % 4)) (v6TrafficClass r % 4)
  payload_fits :
    let plOrig := first.perFragment.length - 40 + last.stop
    plOrig ≤ 65535
  header_eq :
    let plOrig := first.perFragment.length - 40 + last.stop
    let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
      (natBytes 2 plOrig)
    let hdr := overwrite base 1
      [UInt8.ofNat (byteAt base 1 / 64 * 64 + (v6TrafficClass r % 4) * 16 + byteAt base 1 % 16)]
    r.take first.perFragment.length = hdr
  length_eq : r.length = first.perFragment.length + last.stop
  data_at : ∀ f ∈ fs, slice r (first.perFragment.length + f.start) f.data.length = f.data

/-- `Ipv6Reassembly`, read by name. -/
theorem Ipv6Reassembly.fields {dropDuplicates : Bool} {fs : List Ipv6Fragment} {r : Bytes}
    (hview : Ipv6Reassembly dropDuplicates fs r) :
    ∃ (first : Ipv6Fragment) (last : Ipv6Fragment),
        Ipv6ReassemblyFields dropDuplicates fs r first last := by
  obtain ⟨x_first, x_last, x_first_mem, x_first_offset, x_last_mem, x_last_more_clear,
      x_same_packet, x_no_overlap, x_stop_le_last, x_final_stop, x_covered, x_within_60s, x_ecn,
      x_payload_fits, x_header_eq, x_length_eq, x_data_at⟩ := hview
  exact ⟨x_first, x_last, x_first_mem, x_first_offset, x_last_mem, x_last_more_clear,
      x_same_packet, x_no_overlap, x_stop_le_last, x_final_stop, x_covered, x_within_60s, x_ecn,
      x_payload_fits, x_header_eq, x_length_eq, x_data_at⟩

/-- `Ipv6Reassembly`, from its named facts. -/
theorem Ipv6ReassemblyFields.spec {dropDuplicates : Bool} {fs : List Ipv6Fragment} {r : Bytes}
    {first : Ipv6Fragment} {last : Ipv6Fragment}
    (hview : Ipv6ReassemblyFields dropDuplicates fs r first last) :
    Ipv6Reassembly dropDuplicates fs r := by
  obtain ⟨x_first_mem, x_first_offset, x_last_mem, x_last_more_clear, x_same_packet, x_no_overlap,
      x_stop_le_last, x_final_stop, x_covered, x_within_60s, x_ecn, x_payload_fits, x_header_eq,
      x_length_eq, x_data_at⟩ := hview
  exact ⟨first, last, x_first_mem, x_first_offset, x_last_mem, x_last_more_clear, x_same_packet,
      x_no_overlap, x_stop_le_last, x_final_stop, x_covered, x_within_60s, x_ecn, x_payload_fits,
      x_header_eq, x_length_eq, x_data_at⟩

/-- The facts of `Ipv6Split` (RFC 8200 4.5), by name. -/
structure Ipv6SplitFields (cfg : Ipv6Config) (upperLen : Nat) (orig : Bytes) (parts : Ipv6Parts)
    (p : Ipv6Packet) : Prop where
  encodes : Ipv6Encodes cfg p orig
  payload_fits : v6PacketPayloadLength orig ≤ 65535
  no_fragment_ext : (∀ e ∈ p.exts, ∀ o m i, e.ext ≠ .fragment o m i)
  upper_size : (match p.tail with
                | .upper nh o => upperLen = upperHeaderSize cfg nh (orig.drop o) ∧ o + upperLen ≤ orig.length
                | .ipsec nh o => chainHeaderSize cfg nh (orig.drop o) = some upperLen ∧
                    o + upperLen ≤ orig.length
                | .noNext _ => upperLen = 0
                | .fragmentData _ => False)
  per_fragment_eq :
    let perEnd :=
      match (p.exts.filter (fun e => extRank e.ext = 2)).getLast? with
      | some r => r.pos + 8 + 8 * byteAt orig (r.pos + 1)
      | none =>
        match p.exts.head? with
        | some h => if extRank h.ext = 0 then 8 + 8 * byteAt orig (h.pos + 1) + 40 else 40
        | none => 40
    parts.perFragment = orig.take perEnd
  nh_field_eq :
    let perEnd :=
      match (p.exts.filter (fun e => extRank e.ext = 2)).getLast? with
      | some r => r.pos + 8 + 8 * byteAt orig (r.pos + 1)
      | none =>
        match p.exts.head? with
        | some h => if extRank h.ext = 0 then 8 + 8 * byteAt orig (h.pos + 1) + 40 else 40
        | none => 40
    let nhField :=
      match (p.exts.filter (fun e => e.pos + 1 ≤ perEnd ∧ e.pos ≥ 40)).getLast? with
      | some h => h.pos
      | none => 6
    parts.nhField = nhField
  ext_and_upper_eq :
    let perEnd :=
      match (p.exts.filter (fun e => extRank e.ext = 2)).getLast? with
      | some r => r.pos + 8 + 8 * byteAt orig (r.pos + 1)
      | none =>
        match p.exts.head? with
        | some h => if extRank h.ext = 0 then 8 + 8 * byteAt orig (h.pos + 1) + 40 else 40
        | none => 40
    let fragStartOff := match p.tail with
      | .upper _ o => o + upperLen
      | .ipsec _ o => o + upperLen
      | .noNext o => o
      | .fragmentData o => o
    parts.extAndUpper = slice orig perEnd (fragStartOff - perEnd)
  fragmentable_eq :
    let fragStartOff := match p.tail with
      | .upper _ o => o + upperLen
      | .ipsec _ o => o + upperLen
      | .noNext o => o
      | .fragmentData o => o
    parts.fragmentable = slice orig fragStartOff (orig.length - fragStartOff)

/-- `Ipv6Split`, read by name. -/
theorem Ipv6Split.fields {cfg : Ipv6Config} {upperLen : Nat} {orig : Bytes} {parts : Ipv6Parts}
    (hview : Ipv6Split cfg upperLen orig parts) :
    ∃ (p : Ipv6Packet), Ipv6SplitFields cfg upperLen orig parts p := by
  obtain ⟨x_p, x_encodes, x_payload_fits, x_no_fragment_ext, x_upper_size, x_per_fragment_eq,
      x_nh_field_eq, x_ext_and_upper_eq, x_fragmentable_eq⟩ := hview
  exact ⟨x_p, x_encodes, x_payload_fits, x_no_fragment_ext, x_upper_size, x_per_fragment_eq,
      x_nh_field_eq, x_ext_and_upper_eq, x_fragmentable_eq⟩

/-- `Ipv6Split`, from its named facts. -/
theorem Ipv6SplitFields.spec {cfg : Ipv6Config} {upperLen : Nat} {orig : Bytes}
    {parts : Ipv6Parts} {p : Ipv6Packet}
    (hview : Ipv6SplitFields cfg upperLen orig parts p) :
    Ipv6Split cfg upperLen orig parts := by
  obtain ⟨x_encodes, x_payload_fits, x_no_fragment_ext, x_upper_size, x_per_fragment_eq,
      x_nh_field_eq, x_ext_and_upper_eq, x_fragmentable_eq⟩ := hview
  exact ⟨p, x_encodes, x_payload_fits, x_no_fragment_ext, x_upper_size, x_per_fragment_eq,
      x_nh_field_eq, x_ext_and_upper_eq, x_fragmentable_eq⟩

end FictionetSpec.Ip
