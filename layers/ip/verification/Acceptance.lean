import RfcAcceptance
import IpLayerReassemble
import IpLayerRoutes

/-! # RFC acceptance: the IP layer

The top theorems of `layers/ip`, each checked against the IP spec (`rfc/ip`,
`IpProtoSpec` and `IpRoutingSpec`). See `core/verification/README.md`, "The RFC
acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_ip FictionetSpec.Ip

namespace IpLayerAcceptance

-- RFC 3168 section 5.3. The witness: one fragment, Not-ECT. The mutant
-- keeps the offset-zero fragment's codepoint even when another fragment
-- carried CE; the claim refutes it on ECT(0) and CE, where RFC 3168
-- requires CE.
#rfc_acceptance IpLayerReassemble.ecn_rfc
  (witness := ⟨[0], 1#u8, 0#u8, by decide, by decide, by decide, trivial⟩)
  (mutant reasm.ecn_of := fun _ first => ok (first &&& 3#u8))
  (refutes := fun claim => by
    obtain ⟨r, hr, _, ce, _⟩ := claim [2, 3] 12#u8 2#u8 (by decide) (by decide) (by decide)
    have h := (ce (by decide)).2
    rw [Result.ok.injEq] at hr
    subst hr
    revert h
    decide)
  (pin := 9800907475279527712)

/-! ## Static CIDR routing, `any_ip`, RFC 6724 IPv6 source selection, and IPv4 source selection -/

private def slOf {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : Slice α :=
  Slice.from l (by have := h; scalar_tac)

private def r4Ex : Slice routes.Route4 :=
  slOf [{ «prefix» := 167772160#u32, prefix_len := 8#u8, gateway := 167772161#u32, expires_at := 100#u64 }]

private def r6Ex : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826561#u128, expires_at := 100#u64 }]

private def c4Ex : Slice Cidr4 :=
  slOf [{ address := 167772161#u32, «prefix» := 24#u8 }]

private def c6Ex : Slice Cidr6 :=
  slOf [{ address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }]

private def idAsRef (α : Type) : core.convert.AsRef (Slice α) (Slice α) :=
  { as_ref := fun s => ok s }

private def idAsMut (α : Type) : core.convert.AsMut (Slice α) (Slice α) :=
  { as_mut := fun s => ok (s, fun s' => s') }

private def testMem :
    memory.Memory Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { coreconvertAsRefSelf_Addresses4SliceCidr4Inst := idAsRef _
    coreconvertAsMutSelf_Addresses4SliceCidr4Inst := idAsMut _
    coreconvertAsRefSelf_Addresses6SliceCidr6Inst := idAsRef _
    coreconvertAsMutSelf_Addresses6SliceCidr6Inst := idAsMut _
    coreconvertAsRefSelf_Routes4SliceRoute4Inst := idAsRef _
    coreconvertAsMutSelf_Routes4SliceRoute4Inst := idAsMut _
    coreconvertAsRefSelf_Routes6SliceRoute6Inst := idAsRef _
    coreconvertAsMutSelf_Routes6SliceRoute6Inst := idAsMut _
    coreconvertAsRefSelf_SlotsSliceSlotInst := idAsRef _
    coreconvertAsMutSelf_SlotsSliceSlotInst := idAsMut _
    coreconvertAsRefSelf_ReassemblySliceU8Inst := idAsRef _
    coreconvertAsMutSelf_ReassemblySliceU8Inst := idAsMut _
    coreconvertAsRefSelf_MessagesSliceMessageInst := idAsRef _
    coreconvertAsMutSelf_MessagesSliceMessageInst := idAsMut _
    coreconvertAsRefSelf_MessageBytesSliceU8Inst := idAsRef _
    coreconvertAsMutSelf_MessageBytesSliceU8Inst := idAsMut _ }

private def testHost :
    Host Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { config := { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1280#usize,
                reassembly_timeout_ms := 60000#u64, any_ip := true }
    v4 := c4Ex, v4_len := 1#usize
    v6 := c6Ex, v6_len := 1#usize
    routes4 := r4Ex, routes4_len := 1#usize
    routes6 := r6Ex, routes6_len := 1#usize
    now := 0#u64
    last4 := (0#u32, none), last4_until := 0#u64
    last6 := (0#u128, none), last6_until := 0#u64
    identification := 0#u16
    limit := { tokens := 0#u64, last := 0#u64 }
    icmp := { queue := slOf [], bytes := slOf [], count := 0#usize, size := 0#usize, start := 0#usize, len := 0#usize }
    payload_max := (1260#u32, 1240#u32) }

-- RFC 4632 §5.1 / RFC 1812 §5.2.4.3: IPv4 longest-prefix match with expiry.
#rfc_acceptance IpLayerRoutes.lookup4_rfc
  (witness := ⟨r4Ex, 1#usize, 167772162#u32, 0#u64, trivial⟩)
  (mutant routes.lookup4 := fun _ _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r4Ex 1#usize 167772162#u32 0#u64
    rw [Result.ok.injEq] at hr; subst hr
    have hno := hlpm ⟨(167772160#u32).bv, 8, (167772161#u32).bv, 100⟩
      (by simp [r4Ex, slOf, Slice.from_val])
    exact hno ⟨by decide, by decide, by decide, by decide⟩)
  (pin := 12824168643639065348)

-- RFC 4632 §5.1 / RFC 1812 §5.2.4.3: IPv6 longest-prefix match with expiry.
#rfc_acceptance IpLayerRoutes.lookup6_rfc
  (witness := ⟨r6Ex, 1#usize, 42540766411282592856903984951653826562#u128, 0#u64, trivial⟩)
  (mutant routes.lookup6 := fun _ _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r6Ex 1#usize 42540766411282592856903984951653826562#u128 0#u64
    rw [Result.ok.injEq] at hr; subst hr
    have hno := hlpm ⟨(42540766411282592856903984951653826560#u128).bv, 32,
      (42540766411282592856903984951653826561#u128).bv, 100⟩
      (by simp [r6Ex, slOf, Slice.from_val])
    exact hno ⟨by decide, by decide, by decide, by decide⟩)
  (pin := 4588625135144574130)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv4 unicast.
#rfc_acceptance IpLayerRoutes.any_ip_ours4_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, testHost, c4Ex, r4Ex, rfl, rfl,
    by simp [testHost, c4Ex, slOf, Slice.length, Slice.from_val], 167772162#u32, trivial⟩)
  (mutant v4.Host.any_ip_ours4 := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hacc⟩ := claim testMem testHost c4Ex r4Ex rfl rfl
      (by simp [testHost, c4Ex, slOf, Slice.length, Slice.from_val]) 167772162#u32
    rw [Result.ok.injEq] at hb; subst hb
    have htr := hacc.2 ⟨rfl, rfl, ⟨by decide, by decide, by decide⟩,
      ⟨(167772161#u32).bv, ⟨⟨(167772160#u32).bv, 8, (167772161#u32).bv, 100⟩,
        by simp [testHost, r4Ex, slOf, Slice.from_val],
        ⟨by decide, by decide, by decide, by decide⟩, rfl,
        fun r' hr' _ => by simp [testHost, r4Ex, slOf, Slice.from_val] at hr'; subst hr'; decide⟩⟩,
      fun gw hgw => by
        obtain ⟨r', hr', _, hgw_eq, _⟩ := hgw
        simp [testHost, r4Ex, slOf, Slice.from_val] at hr'
        subst hr'; rw [← hgw_eq]; simp [testHost, c4Ex, slOf, Slice.from_val]⟩
    exact Bool.noConfusion htr)
  (pin := 16377872084351692383)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv6 unicast.
#rfc_acceptance IpLayerRoutes.any_ip_ours6_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, testHost, c6Ex, r6Ex, rfl, rfl,
    by simp [testHost, c6Ex, slOf, Slice.length, Slice.from_val],
    42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant v6.Host.any_ip_ours6 := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hacc⟩ := claim testMem testHost c6Ex r6Ex rfl rfl
      (by simp [testHost, c6Ex, slOf, Slice.length, Slice.from_val])
      42540766411282592856903984951653826562#u128
    rw [Result.ok.injEq] at hb; subst hb
    have htr := hacc.2 ⟨rfl, ⟨by decide, by decide, by decide⟩,
      ⟨(42540766411282592856903984951653826561#u128).bv,
        ⟨⟨(42540766411282592856903984951653826560#u128).bv, 32,
          (42540766411282592856903984951653826561#u128).bv, 100⟩,
        by simp [testHost, r6Ex, slOf, Slice.from_val],
        ⟨by decide, by decide, by decide, by decide⟩, rfl,
        fun r' hr' _ => by simp [testHost, r6Ex, slOf, Slice.from_val] at hr'; subst hr'; decide⟩⟩,
      fun gw hgw => by
        obtain ⟨r', hr', _, hgw_eq, _⟩ := hgw
        simp [testHost, r6Ex, slOf, Slice.from_val] at hr'
        subst hr'; rw [← hgw_eq]; simp [testHost, c6Ex, slOf, Slice.from_val]⟩
    exact Bool.noConfusion htr)
  (pin := 13163997614551925966)

-- RFC 6724 §5 (Rules 1, 2, 8): IPv6 source address selection.
#rfc_acceptance IpLayerRoutes.select_source6_rfc
  (witness := ⟨c6Ex, 1#usize, 42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant routes.select_source6 := fun _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c6Ex 1#usize 42540766411282592856903984951653826562#u128
    rw [Result.ok.injEq] at hr; subst hr
    have hno := hsel ⟨(42540766411282592856903984951653826561#u128).bv, 64⟩
      (by simp [c6Ex, slOf, Slice.from_val])
    exact hno ⟨by decide, by decide⟩)
  (pin := 2962111106267582636)

-- RFC 1122 §3.3.4.2: Multi-homed IPv4 source address selection.
#rfc_acceptance IpLayerRoutes.select_source4_rfc
  (witness := ⟨c4Ex, 1#usize, 167772162#u32, trivial⟩)
  (mutant routes.select_source4 := fun _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c4Ex 1#usize 167772162#u32
    rw [Result.ok.injEq] at hr; subst hr
    have hno := hsel ⟨(167772161#u32).bv, 24⟩ (by simp [c4Ex, slOf, Slice.from_val])
    exact hno ⟨by decide, by decide, by decide⟩)
  (pin := 9346143171337899869)

#rfc_coverage (spec := IpProtoSpec, IpRoutingSpec)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Reassembly => not covered
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4TimedReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv6Reassembly => not covered
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  FictionetSpec.Ip.Icmp6RateLimited => not covered
  FictionetSpec.Ip.LongestPrefixRoute4 => IpLayerRoutes.lookup4_rfc
  FictionetSpec.Ip.LongestPrefixRoute6 => IpLayerRoutes.lookup6_rfc
  FictionetSpec.Ip.AnyIpAccepts4 => IpLayerRoutes.any_ip_ours4_rfc
  FictionetSpec.Ip.AnyIpAccepts6 => IpLayerRoutes.any_ip_ours6_rfc
  FictionetSpec.Ip.Rfc6724SourceSelect6 => IpLayerRoutes.select_source6_rfc
  FictionetSpec.Ip.SourceSelect4 => IpLayerRoutes.select_source4_rfc
  FictionetSpec.Ip.routeMatches4 => not covered
  FictionetSpec.Ip.routeMatches6 => not covered
  FictionetSpec.Ip.validUnicast4 => not covered
  FictionetSpec.Ip.validUnicast6 => not covered
  FictionetSpec.Ip.rfc6724CandidateValid6 => not covered
  FictionetSpec.Ip.Rfc6724Prefer6 => not covered
  FictionetSpec.Ip.ip4PrefixMatches => not covered

end IpLayerAcceptance
