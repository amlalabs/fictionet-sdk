import RfcAcceptance
import IpLayer.Top.Routes.SelectSource4Loop
import IpLayer.Top.Routes.SelectSource6Loop
import IpLayer.Step.Send
import IpLayer.Top.Rfc.PreparedRefusal
import LayerIpAcceptance.HostFixture
import LayerIpAcceptance.SendFixture

/-! # RFC acceptance: IP routing, source selection, sends, and path MTU

Static CIDR routing (`lookup4_rfc`, `lookup6_rfc`), `any_ip` (`any_ip_ours4_rfc`,
`any_ip_ours6_rfc`), RFC 6724 IPv6 and IPv4 source selection (`select_source6_rfc`,
`select_source4_rfc`), IPv4 send path (`ipv4_send_current_path_rfc`), and prepared
size refusal (`prepared_size_refusal_rfc`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

/-! ## Static CIDR routing, `any_ip`, RFC 6724 IPv6 source selection, and IPv4 source selection

Each `#rfc_acceptance` below uses a behavioral mutant implementing a realistic
bug class (first-match instead of LPM, ignoring route expiry, ignoring `any_ip`,
skipping own-address check on gateway, skipping RFC 6724 Rule 2 scope matching,
and skipping IPv4 connected-prefix matching). -/

private def r4Ex : Slice routes.Route4 :=
  slOf [
    { «prefix» := 167772160#u32, prefix_len := 8#u8, gateway := 167772161#u32, expires_at := 100#u64 },
    { «prefix» := 167838208#u32, prefix_len := 24#u8, gateway := 167838209#u32, expires_at := 100#u64 }
  ]

private def r6Ex : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826561#u128, expires_at := 50#u64 }]

private def r6ForeignEx : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826713#u128, expires_at := 100#u64 }]

private def c4Ex : Slice Cidr4 :=
  slOf [
    { address := 167772161#u32, «prefix» := 24#u8 },
    { address := 3221225985#u32, «prefix» := 24#u8 }
  ]

private def c6Ex : Slice Cidr6 :=
  slOf [
    { address := 338288524927261089654018896841347694593#u128, «prefix» := 64#u8 }, -- fe80::1/64
    { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }   -- 2001:db8::1/64
  ]

/-- The tables and caches `Host::new` would make for the test host, over the
example tables. -/
private def testHostTables (r6 : Slice routes.Route6) :
    IpEffect.HostNewWitness (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice PathMtu4) (Slice Pmtu6) where
  limit := { tokens := 0#u64, last := 0#u64 }
  payloadMax := (1260#u32, 1240#u32)
  v4Slice := c4Ex
  v4Filled := c4Ex
  v4Back := id
  v6Slice := c6Ex
  v6Filled := c6Ex
  v6Back := id
  rt4Slice := r4Ex
  rt4Filled := r4Ex
  rt4Back := id
  rt6Slice := r6
  rt6Filled := r6
  rt6Back := id
  pmtu4Read := hostArenas.path_mtu4
  pmtu6Read := hostArenas.path_mtu6
  pmtu4Slice := hostArenas.path_mtu4
  pmtu4Filled := hostArenas.path_mtu4
  pmtu4Back := id
  pmtu6Slice := hostArenas.path_mtu6
  pmtu6Filled := hostArenas.path_mtu6
  pmtu6Back := id

private noncomputable def mkTestHost (anyIp : Bool) (r6 : Slice routes.Route6) :
    Host Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) :=
  { IpEffect.hostNewState
      { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1280#usize,
        path_mtu_expiry_ms := (PATH_MTU_EXPIRY_MS, PATH_MTU_EXPIRY_MS),
        reassembly_timeout_ms := 60000#u64, any_ip := anyIp, loopback := false,
        ipv4_id_key := Array.repeat 32#usize 0#u8 }
      { queue := slOf [], bytes := slOf [], count := 0#usize, most := 0#usize, kept := 0#usize,
        limit := 0#usize, start := 0#usize, len := 0#usize, tail := 0#usize }
      (testHostTables r6) with
    v4_len := 2#usize
    v6_len := 2#usize
    routes4_len := 2#usize
    routes6_len := 1#usize
    last4_until := 0#u64
    last6_until := 0#u64
    groups4 := Std.Array.repeat 8#usize 0#u32
    groups6 := Std.Array.repeat 8#usize 0#u128
    path_mtu_entries := (61#usize, 61#usize) }

-- Behavioral mutant 1: returns the FIRST active matching IPv4 route instead of
-- the longest-prefix match.
private def firstMatch4List (dst : U32) (now : U64) : List routes.Route4 → Option U32
  | [] => none
  | r :: rs =>
    if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val)
    then some r.gateway
    else firstMatch4List dst now rs

-- RFC 4632 §5.1 / RFC 1812 §5.2.4.3: IPv4 longest-prefix match with expiry.
-- Refutes first-match mutant on `[10.0.0.0/8 -> 10.0.0.1, 10.1.2.0/24 -> 10.1.2.1]`
-- for `dst = 10.1.2.5`, where LPM requires prefix length 24 (`10.1.2.1`), not 8.
#rfc_acceptance IpLayerRoutes.lookup4_rfc
  (witness := ⟨r4Ex, 2#usize, 0#usize, 167838213#u32, 0#u64, trivial⟩)
  (mutant routes.lookup4 := fun s len _ dst now =>
    ok (firstMatch4List dst now (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r4Ex 2#usize 0#usize 167838213#u32 0#u64
    dsimp only at hr
    have hval : firstMatch4List 167838213#u32 0#u64 (r4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, _, hgw, hmax⟩ := hlpm
    simp [r4Ex, slOf, Slice.from_val] at hr_mem
    rcases hr_mem with rfl | rfl
    · have h24 := hmax ⟨(167838208#u32).bv, 24, (167838209#u32).bv, 100⟩
        (by simp [r4Ex, slOf, Slice.from_val])
        ⟨by decide, by decide, by decide, by decide⟩
      revert h24; decide
    · revert hgw; decide)
  (pin := 10125167779324866976)

-- Behavioral mutant 2: performs full LPM on IPv6 routes but ignores `expires_at`.
private def lpmIgnoreExpiry6List (dst : U128) : List routes.Route6 → Option (Nat × U128)
  | [] => none
  | r :: rs =>
    let tail := lpmIgnoreExpiry6List dst rs
    if r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) then
      match tail with
      | none => some (r.prefix_len.val, r.gateway)
      | some (bl, bg) => if r.prefix_len.val ≥ bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
    else tail

-- RFC 4632 §5.1: IPv6 longest-prefix match with expiry.
-- Refutes ignore-expiry LPM mutant on an expired matching route (`expires_at = 50`,
-- `now = 100`) where `LongestPrefixRoute6` requires `none`.
#rfc_acceptance IpLayerRoutes.lookup6_rfc
  (witness := ⟨r6Ex, 1#usize, 0#usize, 42540766411282592856903984951653826562#u128, 0#u64, trivial⟩)
  (mutant routes.lookup6 := fun s len _ dst _ =>
    ok ((lpmIgnoreExpiry6List dst (s.val.take len.val)).map Prod.snd))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r6Ex 1#usize 0#usize 42540766411282592856903984951653826562#u128 100#u64
    dsimp only at hr
    have hval : (lpmIgnoreExpiry6List 42540766411282592856903984951653826562#u128
        (r6Ex.val.take (1#usize).val)).map Prod.snd = some 42540766411282592856903984951653826561#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, hmatch, _, _⟩ := hlpm
    simp [r6Ex, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    have hexp := hmatch.1
    revert hexp; decide)
  (pin := 945723571517613610)

-- Behavioral mutant 3: performs full unicast + LPM + own-gateway check but
-- ignores `self.config.any_ip` (accepts routed unicast even when `any_ip = false`).
private def anyIp4IgnoreFlagBool (now : U64) (s4 : List Cidr4) (sr4 : List routes.Route4) (dst : U32) : Bool :=
  if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14 then
    let best := sr4.foldl (fun (acc : Option (Nat × U32)) (r : routes.Route4) =>
      if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
         (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
           (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) then
        match acc with
        | none => some (r.prefix_len.val, r.gateway)
        | some (bl, bg) => if r.prefix_len.val > bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
      else acc) none
    match best with
    | none => false
    | some (_, gw) => s4.any (fun c => c.address == gw)
  else false

private def anyIp4IgnoreFlag {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) : Result Bool := do
  let sr4 ← mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4
  let s4 ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4
  ok (anyIp4IgnoreFlagBool h.now (s4.val.take h.v4_len.val) (sr4.val.take h.routes4_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv4 unicast.
-- Refutes ignore-`any_ip` mutant when `any_ip = false` on a valid unicast
-- destination whose route points to an own address.
#rfc_acceptance IpLayerRoutes.any_ip_ours4_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
    testMem, mkTestHost true r6Ex, c4Ex, r4Ex, rfl, rfl,
    by simp [mkTestHost, IpEffect.hostNewState, testHostTables, c4Ex, slOf, Slice.length, Slice.from_val],
    167772162#u32, trivial⟩)
  (mutant v4.Host.any_ip_ours4 := fun {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} mem h dst =>
    anyIp4IgnoreFlag mem h dst)
  (refutes := fun claim => by
    let hOff := mkTestHost false r6Ex
    obtain ⟨b, hb, hacc⟩ := claim testMem hOff c4Ex r4Ex rfl rfl
      (by simp [hOff, mkTestHost, IpEffect.hostNewState, testHostTables, c4Ex, slOf, Slice.length, Slice.from_val])
      167772162#u32
    dsimp only at hb
    have hres : anyIp4IgnoreFlag testMem hOff 167772162#u32 = ok true := by
      unfold anyIp4IgnoreFlag
      have h1 : testMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref hOff.routes4 = ok r4Ex := rfl
      have h2 : testMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref hOff.v4 = ok c4Ex := rfl
      rw [h1, bind_ok, h2, bind_ok]
      have hbt : anyIp4IgnoreFlagBool hOff.now (c4Ex.val.take hOff.v4_len.val)
          (r4Ex.val.take hOff.routes4_len.val) 167772162#u32 = true := by decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    have ha := (hacc.1 rfl).1
    exact Bool.noConfusion ha)
  (pin := 5234335312214367684)

-- Behavioral mutant 4: checks `any_ip`, IPv6 unicast validity, and active route
-- match, but skips verifying that the route gateway is one of this node's own
-- IPv6 addresses.
private def anyIp6SkipHoldsBool (anyIp : Bool) (now : U64) (sr6 : List routes.Route6) (dst : U128) : Bool :=
  if anyIp = true ∧ dst ≠ 0#u128 ∧ dst ≠ 1#u128 ∧ dst.val / 2 ^ 120 ≠ 255 then
    sr6.any (fun (r : routes.Route6) =>
      decide (r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
        (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
          (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val)))
  else false

private def anyIp6SkipHolds {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U128) : Result Bool := do
  let sr6 ← mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6
  ok (anyIp6SkipHoldsBool h.config.any_ip h.now (sr6.val.take h.routes6_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv6 unicast.
-- Refutes skip-`holds6` mutant when the matching route points to a foreign
-- gateway (`2001:db8::99`).
#rfc_acceptance IpLayerRoutes.any_ip_ours6_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
    testMem, mkTestHost true r6Ex, c6Ex, r6Ex, rfl, rfl,
    by simp [mkTestHost, IpEffect.hostNewState, testHostTables, c6Ex, slOf, Slice.length, Slice.from_val],
    42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant v6.Host.any_ip_ours6 := fun {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} mem h dst =>
    anyIp6SkipHolds mem h dst)
  (refutes := fun claim => by
    let hFor := mkTestHost true r6ForeignEx
    obtain ⟨b, hb, hacc⟩ := claim testMem hFor c6Ex r6ForeignEx rfl rfl
      (by simp [hFor, mkTestHost, IpEffect.hostNewState, testHostTables, c6Ex, slOf, Slice.length, Slice.from_val])
      42540766411282592856903984951653826562#u128
    dsimp only at hb
    have hres : anyIp6SkipHolds testMem hFor 42540766411282592856903984951653826562#u128 = ok true := by
      unfold anyIp6SkipHolds
      have h1 : testMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref hFor.routes6 = ok r6ForeignEx := rfl
      rw [h1, bind_ok]
      have hbt : anyIp6SkipHoldsBool hFor.config.any_ip hFor.now
          (r6ForeignEx.val.take hFor.routes6_len.val) 42540766411282592856903984951653826562#u128 = true := by
        decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    obtain ⟨_, _, _, gw, hgw_lpm, hgw_own⟩ := hacc.1 rfl
    obtain ⟨r, hr_mem, _, hgw_eq, _⟩ := hgw_lpm
    simp [hFor, mkTestHost, IpEffect.hostNewState, testHostTables, r6ForeignEx, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    rw [← hgw_eq] at hgw_own
    simp [c6Ex, hFor, mkTestHost, slOf, Slice.from_val] at hgw_own)
  (pin := 11821961789922638843)

-- Behavioral mutant 5: validates IPv6 candidates and checks RFC 6724 Rule 1
-- (same address), but skips Rule 2 (scope matching) and picks the first valid
-- candidate instead.
private def firstValid6 (dst : U128) (cs : List Cidr6) : Option U128 :=
  let valid := cs.filter (fun c =>
    c.«prefix».val ≤ 128 ∧ c.address ≠ 0#u128 ∧ c.address ≠ 1#u128 ∧ c.address.val / 2 ^ 120 ≠ 255)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 6724 §5 (Rules 1, 2, 6, 8): IPv6 source address selection.
-- Refutes skip-Rule-2 mutant on `[fe80::1/64, 2001:db8::1/64]` for global
-- destination `2001:db8::2`, where Rule 2 requires preferring global `2001:db8::1`
-- over link-local `fe80::1`.
#rfc_acceptance IpLayerRoutes.select_source6_rfc
  (witness := ⟨c6Ex, 2#usize, 42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant routes.select_source6 := fun s len dst =>
    ok (firstValid6 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c6Ex 2#usize 42540766411282592856903984951653826562#u128
    dsimp only at hr
    have hval : firstValid6 42540766411282592856903984951653826562#u128 (c6Ex.val.take (2#usize).val) =
        some 338288524927261089654018896841347694593#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨c, hc_mem, _, hca, hmax⟩ := hsel
    simp [c6Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · have hnp := hmax ⟨(42540766411282592856903984951653826561#u128).bv, 64, false⟩
        (by simp [c6Ex, slOf, Slice.from_val])
        ⟨by decide, by decide⟩
      apply hnp
      unfold FictionetSpec.Ip.Rfc6724Prefer6
      decide
    · revert hca; decide)
  (pin := 8775816149339895798)

-- Behavioral mutant 6: validates IPv4 candidates and checks exact match, but
-- skips connected-prefix matching and returns the first valid unicast address.
private def firstValid4 (dst : U32) (cs : List Cidr4) : Option U32 :=
  let valid := cs.filter (fun c =>
    c.address.val / 2 ^ 24 ≠ 0 ∧ c.address.val / 2 ^ 24 ≠ 127 ∧ c.address.val / 2 ^ 28 < 14)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 1122 §3.3.4.2: Multi-homed IPv4 source address selection.
-- Refutes skip-connected-prefix mutant on `[10.0.0.1/24, 192.0.2.1/24]` for
-- destination `192.0.2.5`, where `SourceSelect4` requires selecting `192.0.2.1`.
#rfc_acceptance IpLayerRoutes.select_source4_rfc
  (witness := ⟨c4Ex, 2#usize, 3221225989#u32, trivial⟩)
  (mutant routes.select_source4 := fun s len dst =>
    ok (firstValid4 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c4Ex 2#usize 3221225989#u32
    dsimp only at hr
    have hval : firstValid4 3221225989#u32 (c4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨_, _, hpref⟩ := hsel
    have hnoexact : ¬ ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.validUnicast4 c.address ∧ c.address = (3221225989#u32).bv := by
      rintro ⟨c, hc, _, heq⟩
      simp [c4Ex, slOf, Slice.from_val] at hc
      rcases hc with rfl | rfl <;> (revert heq; decide)
    have hhaspref : ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.ip4PrefixMatches (3221225989#u32).bv c :=
      ⟨⟨(3221225985#u32).bv, 24⟩, by simp [c4Ex, slOf, Slice.from_val],
        ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩⟩
    obtain ⟨c, hc_mem, hcm, hca, _⟩ := hpref hnoexact hhaspref
    simp [c4Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact absurd hcm.2.2 (by decide)
    · revert hca; decide)
  (pin := 4068901800905100313)

/-! ## IPv4 sends and path MTU

The request fits the current path and has a concrete next hop. A wrap that
leaves the output unencoded is rejected by the IPv4 version readback. -/

private theorem fixturePath
    (s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6))
    (start : Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 =
      ok (some s)) :
    ∃ sizes, (576 ≤ s.host.config.mtu.val) ∧ (s.host.config.mtu.val ≤ 65535) ∧
      s.host.payload_max.1.val = s.host.config.mtu.val - 20 ∧
      Ip.max_sizes4 testMem s 0#u64
        (core.num.U32.from_be_bytes fixtureSource, core.num.U32.from_be_bytes fixtureDestination,
          testRq.tos) = ok sizes := by
  obtain ⟨_, _, _, inv, _, _, _, _, _, _, _, _⟩ :=
    IpLayerBuild.ip_build_spec testMem testMem_laws hostCfg hostLimits hostArenas
      hostAddrs4 hostAddrs6 emptyG4 emptyG6 s start
  have minLink : 576 ≤ s.host.config.mtu.val := by rw [inv.cfgEq]; decide
  have maxLink : s.host.config.mtu.val ≤ 65535 := by rw [inv.cfgEq]; decide
  have payload : s.host.payload_max.1.val = s.host.config.mtu.val - 20 := by
    rw [inv.cfgEq]; exact inv.pmax.1
  obtain ⟨entries, pmtuView, _, _, -⟩ := inv.pmtu4
  obtain ⟨sizes, run, _, _⟩ := IpLayerPmtu.max_sizes4_native testMem s 0#u64
    (core.num.U32.from_be_bytes fixtureSource, core.num.U32.from_be_bytes fixtureDestination,
      testRq.tos) entries pmtuView
  exact ⟨sizes, minLink, maxLink, payload, run⟩

#rfc_acceptance IpLayerSend.ipv4_send_current_path_rfc
  (witness := by
    obtain ⟨s, start⟩ := ip_starts_net_default
    obtain ⟨sizes, minLink, maxLink, payload, query⟩ := fixturePath s start
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
      testMem, s, testRq, 0#u64, fixtureSource, fixtureDestination, sizes,
      rfl, rfl, minLink, maxLink, payload, query, 8#u32, fixtureHeader,
      testRq_header s start, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap :=
    fun _ self _ _ out => ok (self, out))
  (refutes := by
    intro claim
    obtain ⟨s, start⟩ := ip_starts_net_default
    obtain ⟨sizes, minLink, maxLink, payload, query⟩ := fixturePath s start
    have accepted := testRq_header s start
    have rule := claim testMem s testRq 0#u64 fixtureSource fixtureDestination sizes
      rfl rfl minLink maxLink payload query 8#u32 fixtureHeader accepted
    obtain ⟨_, encoded, _⟩ :=
      rule.2 fixtureHeader accepted s zeroBuf zeroBuf (by simp [zeroBuf, Slice.length, testRq]) rfl
    have bad : FictionetSpec.Ip.Ipv4HasError
        (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zeroBuf.val) .badVersion true := by
      change 1 ≤ 28 ∧ (0 : Nat) ≠ 4
      decide
    exact encoded.1 .badVersion bad)
  (pin := 7809997784278034315)

#rfc_acceptance IpLayerTop.prepared_size_refusal_rfc
  (witness := by
    obtain ⟨s, _⟩ := ip_starts_net_default
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
      testMem, s, 1280#u32, 40#usize, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.forward_prepared_refusal :=
    fun _ _ reason _ => ok reason)
  (refutes := by
    intro claim
    obtain ⟨s, _⟩ := ip_starts_net_default
    obtain ⟨limit, returned, policy⟩ := claim testMem s 1280#u32 40#usize
    have size : limit = 1280#u32 := by
      have reason := Result.ok_injective returned
      cases reason
      rfl
    subst limit
    change (1280 : Nat) = 1280 - 40 at policy
    omega)
  (pin := 10303715143896722072)

end IpLayerAcceptance
