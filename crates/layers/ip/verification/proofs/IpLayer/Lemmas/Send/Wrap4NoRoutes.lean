import IpLayer.Effect.Ip.Wrap
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite
import IpLayer.Lemmas.Id4.Sends
import IpLayer.Effect.Host.CacheHop4
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.SpecFields.StepAnyIds4

/-! # IP send `wrap` helpers (`wrap4_no_routes`, `wrap6_no_routes`) and `HeaderSpecProp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## `wrap` helpers for IPv4 and IPv6 -/

/-- The native mode selector agrees with the requested mode and floor tag. -/
theorem select_df4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem h entries) (dst : U32) :
    Host.send_df4 mem h rq.df_mode dst =
    ok (if (sendOf rq []).df4
        (IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
          h.config.path_mtu_expiry_ms.1) then Df.Set else Df.Clear) := by
  rw [IpEffect.send_df4_eq]
  cases mode : rq.df_mode with
  | Dont => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Want =>
    rw [IpLayerPmtu.df4_native mem h entries cache dst]
    cases floor : IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
        h.config.path_mtu_expiry_ms.1 <;>
      simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Do => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]

/-- `wrap` of an IPv4 request writes the header and leaves the clock, the last-route cache and the
identifications changed. The cache is the one before, empty, or the next hop to the destination for
every source held and every TOS: that last one only with no Redirect and no static route. -/
theorem wrap4_writes
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {e4 : List Cidr4} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {sa da : Std.Array U8 4#usize} {now : U64} {out out' : Slice U8} (laws : MemLaws mem)
    (addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok s4 ∧
      ip.host.v4_len.val ≤ s4.length ∧ s4.val.take ip.host.v4_len.val = e4)
    {entries : Slice PathMtu4} (cache : IpLayerPmtu.Pmtu4View mem ip.host entries) {floorHeld : Bool}
    (floor : floorHeld = IpLayerPmtu.floorHeld4 entries ip.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > ip.host.now then callNow now else ip.host.now)
      ip.host.config.path_mtu_expiry_ms.1)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (held : IpEffect.OneHop4 ip.host (core.num.U32.from_be_bytes sa) →
      e4.any (fun e => decide (e.address = core.num.U32.from_be_bytes sa)) = true)
    {id : U16} {after : id4.Identifications}
    (allocation :
      let eff := if callNow now > ip.host.now then callNow now else ip.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = ip.host.ident4
      else ∃ lifetime : U64,
        Host.identification_lifetime mem ip.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 ip.host.config.reassembly_timeout_ms.val) ∧
        id4.Identifications.take ip.host.ident4 tuple eff lifetime (ip.host.icmp.len > 0#usize) = ok (id, after) ∧
        IpLayerId4.Issue ip.host.ident4 after tuple eff lifetime (ip.host.icmp.len > 0#usize) id)
    (write : IpLayerTop.Ipv4Written rq.options (if callNow now > ip.host.now then callNow now else ip.host.now)
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD ip.host.config.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } out out') :
    let eff := if callNow now > ip.host.now then callNow now else ip.host.now
    ∃ last until_,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now rq out =
        ok ({ ip with host := { ip.host with
          now := eff, last4 := last, last4_until := until_, ident4 := after } }, out') ∧
      (last = ip.host.last4 ∨ last = (0#u32, none) ∨ ∃ dst hop, last = (dst, hop) ∧
        ip.host.redirect4_set = false ∧ ip.host.routes4_len = 0#usize ∧
        ∀ src tos, e4.any (fun e => decide (e.address = src)) = true →
          hop4For ip.host.config e4 none src dst tos = hop) ∧
      ((sendOf rq []).df4 floorHeld = true ∧ after = ip.host.ident4 ∨
        (sendOf rq []).df4 floorHeld = false ∧ ∃ lifetime : U64,
          lifetime.val = max 120000 (max 1 ip.host.config.reassembly_timeout_ms.val) ∧
          IpLayerId4.Issue ip.host.ident4 after
            ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
            eff lifetime (ip.host.icmp.len > 0#usize) id) := by
  obtain ⟨s4, read, fits, same⟩ := addr4
  set src := core.num.U32.from_be_bytes sa
  set dst := core.num.U32.from_be_bytes da
  intro eff
  have clock : (if callNow now > ip.host.now then ok (callNow now) else ok ip.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  let base : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { ip.host with now := eff }
  obtain ⟨last, until_, cached, hops⟩ : ∃ last until_,
      (if (ip.host.last4.1 != dst) = true then Host.cache_hop4 mem base src dst rq.tos else ok base) =
        ok { base with last4 := last, last4_until := until_ } ∧
      (last = ip.host.last4 ∨ last = (0#u32, none) ∨ ∃ dst hop, last = (dst, hop) ∧
        ip.host.redirect4_set = false ∧ ip.host.routes4_len = 0#usize ∧
        ∀ src tos, e4.any (fun e => decide (e.address = src)) = true →
          hop4For ip.host.config e4 none src dst tos = hop) := by
    split
    · by_cases one : IpEffect.OneHop4 base src
      · have own := held { one with }
        obtain ⟨hop, route, value⟩ := ok_of_spec (next_hop4_for_at_spec mem base s4 read fits one.noRoute
          (fun set => by rw [show base.redirect4_set = false from one.noRedirect] at set; cases set) src dst rq.tos eff (IpLayerNoRoutes.ownSource4_noRoutes laws one.noRoute src))
        have noRedirect : ip.host.redirect4_set = false := one.noRedirect
        rw [show redirOf base = none by simp [redirOf, base, noRedirect],
          show s4.val.take base.v4_len.val = e4 from same] at value
        refine ⟨_, _, IpEffect.cache_hop4_effect.mpr (.filled one route),
          .inr (.inr ⟨dst, hop, rfl, noRedirect, one.noRoute, fun src' tos' own' => ?_⟩)⟩
        obtain ⟨address, rfl⟩ := List.length_eq_one_iff.mp (show e4.length = 1 by
          have len : ip.host.v4_len.val = 1 := congrArg UScalar.val one.address
          rw [← same, List.length_take, len]
          rw [len] at fits
          exact Nat.min_eq_left fits)
        simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at own own'
        rw [← own', own]
        -- With no Redirect the next hop does not depend on the TOS.
        simpa [hop4For] using value.symm
      · exact ⟨_, _, IpEffect.cache_hop4_effect.mpr (.emptied one), .inr (.inl rfl)⟩
    · exact ⟨ip.host.last4, ip.host.last4_until, rfl, .inl rfl⟩
  have select := select_df4 mem { base with last4 := last, last4_until := until_ } rq entries cache dst
  rw [← show floorHeld = IpLayerPmtu.floorHeld4 entries base.path_mtu_entries.1.val dst base.now
    base.config.path_mtu_expiry_ms.1 from floor] at select
  refine ⟨last, until_, ?_, hops, ?_⟩
  · obtain ⟨plain, write, took⟩ := write
    refine IpLayerTop.wrap_iff.mpr ⟨_, rfl, IpEffect.host_wrap_effect.mpr ⟨plain, ?_, took⟩⟩
    unfold Host.wrap_bare
    rw [call_time_eq, bind_ok, clock, bind_ok]
    refine (congrArg (Std.bind · _) (?_ :
      _ = ok (ip.host.config, rq.hop_limit.getD ip.host.config.hop_limit))).trans ?_
    · cases rq.hop_limit <;> rfl
    simp only [bind_ok, Std.uncurry_apply_pair, source, destination, lift]
    refine (congrArg (Std.bind · _) cached).trans ?_
    rw [bind_ok, select, bind_ok]
    cases atomic : (sendOf rq []).df4 floorHeld <;>
      simp only [atomic, Bool.false_eq_true, ↓reduceIte] at allocation write ⊢
    · obtain ⟨lifetime, lifetimeCall, _, take, _⟩ := allocation
      rw [show Host.identification_lifetime mem { base with last4 := last, last4_until := until_ } =
        ok lifetime from lifetimeCall, bind_ok, take, bind_ok]
      simp only [bind_ok, Std.uncurry_apply_pair]
      rw [write, bind_ok]; rfl
    · obtain ⟨rfl, rfl⟩ := allocation
      simp only [bind_ok, Std.uncurry_apply_pair]
      rw [write, bind_ok]; rfl
  · cases atomic : (sendOf rq []).df4 floorHeld <;>
      simp only [atomic, Bool.false_eq_true, ↓reduceIte] at allocation
    · obtain ⟨lifetime, _, value, _, issue⟩ := allocation
      exact .inr ⟨rfl, lifetime, value, issue⟩
    · exact .inl ⟨rfl, allocation.2⟩

/-- `wrap` writes the IPv4 header and updates the clock, the cached first hop and, for a
non-atomic send, the identification state. -/
structure Wrapped4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (floorHeld : Bool) (id : U16) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := host_new }, out')
  routes4_len : host_new.routes4_len = s.host.routes4_len
  routes6_len : host_new.routes6_len = s.host.routes6_len
  config : host_new.config = s.host.config
  payload_max : host_new.payload_max = s.host.payload_max
  pmtu6 : host_new.pmtu6 = s.host.pmtu6
  path_mtu_entries : host_new.path_mtu_entries = s.host.path_mtu_entries
  has_pmtu4 : host_new.has_pmtu4 = s.host.has_pmtu4
  has_pmtu6 : host_new.has_pmtu6 = s.host.has_pmtu6
  link_mtu6 : host_new.link_mtu6 = s.host.link_mtu6
  pmtu4 : host_new.pmtu4 = s.host.pmtu4
  six : host_new.six = s.host.six := by rfl
  reports : host_new.reports = s.host.reports := by rfl
  ident6 : host_new.ident6 = s.host.ident6 := by rfl
  address_limits : host_new.address_limits = s.host.address_limits := by rfl
  identification :
    ((sendOf rq []).df4 floorHeld = true ∧ host_new.ident4 = s.host.ident4) ∨
      (sendOf rq []).df4 floorHeld = false ∧ ∃ lifetime : U64,
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 host_new.ident4
          ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
          host_new.now lifetime (s.host.icmp.len > 0#usize) id
  acquiring4 : host_new.acquiring4 = s.host.acquiring4
  v4 : host_new.v4 = s.host.v4
  v4_len : host_new.v4_len = s.host.v4_len
  v6 : host_new.v6 = s.host.v6
  v6_len : host_new.v6_len = s.host.v6_len
  groups4 : host_new.groups4 = s.host.groups4
  groups4_len : host_new.groups4_len = s.host.groups4_len
  groups6 : host_new.groups6 = s.host.groups6
  groups6_len : host_new.groups6_len = s.host.groups6_len
  last6 : host_new.last6 = s.host.last6
  icmp : host_new.icmp = s.host.icmp
  limit : host_new.limit = s.host.limit
  limit4 : host_new.limit4 = s.host.limit4
  now_val : host_new.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last4` for the new host. -/
  last4 : ∀ d' nh', host_new.last4 = (d', some nh') →
    host_new.redirect4_set = false ∧
    ∀ src' tos', src'.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src')) = true →
      hop4For c e4 none src' d' tos' = some nh'
  /-- `IpInv0.last4Redir` for the new host. -/
  last4_redir : host_new.redirect4_set = true → host_new.last4 = (0#u32, none)
  redir : redirOf host_new = redirOf s.host
  router : host_new.redirect4_router = s.host.redirect4_router

theorem wrap4_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ lifetime : U64,
        Host.identification_lifetime mem s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime (s.host.icmp.len > 0#usize) = ok (id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime (s.host.icmp.len > 0#usize) id)
    (_hdst_nz : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hw : IpLayerTop.Ipv4Written rq.options (if callNow now > s.host.now then callNow now else s.host.now)
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } out out') :
    ∃ host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      Wrapped4 mem c e4 s rq sa da now out out' host_new floorHeld id := by
  obtain rfl := hinv.cfgEq
  obtain ⟨last, until_, run, hops, identification⟩ := wrap4_writes hinv.memLaws hinv.addr4 cache hfloor hsrc_eq hdst_eq
    (fun one => by simpa using (hsrc_ok.resolve_left fun zero => one.assigned zero.1).2) hAllocation hw
  refine ⟨_, {
    wrap_eq := run, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
    pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
    identification := identification, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
    v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
    groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl,
    now_val := ipEff_val now s.host.now, last4 := fun d nh same => ?_, last4_redir := fun redirect => ?_,
    redir := rfl, router := rfl }⟩
  · rcases hops with rfl | rfl | ⟨_, _, rfl, noRedirect, _, hop⟩
    · exact hinv.last4 d nh same
    · cases same
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨noRedirect, fun src tos _ own => hop src tos own⟩
  · rcases hops with rfl | rfl | ⟨_, _, _, noRedirect, _⟩
    · exact hinv.last4Redir redirect
    · rfl
    · cases redirect.symm.trans noRedirect

/-- `wrap` of an IPv6 request on a host with no static routes: it writes the header into `out` and
changes only the clock, to `eff`, and the cached first hop, to `last6_new`, which stays correct. -/
structure Wrapped6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e6 : Addresses6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (now : U64) (out out' : Slice U8)
    (eff : U64) (last6_new : U128 × U128 × Option U128) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := { s.host with now := eff, last6 := last6_new } }, out')
  now_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last6` for the new cached first hop. -/
  last6 : ∀ src' dst' nh', last6_new = (src', dst', some nh') →
    e6.held.any (fun e => decide (e.address = src')) = true ∧
    hop6Of c.gateway6 e6 dst' = some nh'

theorem wrap6_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (sa da : Std.Array U8 16#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da) (bare : rq.options.len = 0#u8)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ (eff : U64) (last6_new : U128 × U128 × Option U128),
      Wrapped6 mem c e6 s rq now out out' eff last6_new := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.routes6Empty]; scalar_tac
  let src128 := core.num.U128.from_be_bytes sa
  let dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with config := s.host.config, now := eff }
  obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
      ∃ l6 : U128 × U128 × Option U128,
        (if (hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128) then do
          let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
          ok (src128, dst128, o1, hBase.last6_until)
         else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
          ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
        ∀ src' dst' nh', l6 = (src', dst', some nh') →
          e6.held.any (fun e => decide (e.address = src')) = true ∧
          hop6Of c.gateway6 e6 dst' = some nh' := by
    by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop6_v6_spec mem hBase s6 hs6 hs6le hinv.routes6Empty src128 dst128)
      rw [show hBase.config = c from hcfg, show s6.val.take hBase.v6_len.val = e6.held from hs6eq,
        show configuredCidrs hBase.six = e6.configured from hinv.six.networks.symm,
        show duplicateCidrs hBase.six = e6.duplicates from hinv.six.duplicates.symm] at ho1v
      refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], ?_⟩
      intro src' dst' nh' heq'
      injection heq' with hs' hrest'
      injection hrest' with hd' hnh'
      subst hs'; subst hd'
      rw [ho1v] at hnh'
      by_cases hheld' : e6.held.any (fun e => decide (e.address = src128)) = true
      · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
      · have hhf : e6.held.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
        rw [hhf] at hnh'; simp at hnh'
    · exact ⟨hBase.last6, by simp [hne_l], hinv.last6⟩
  refine ⟨eff, last6_new, { wrap_eq := ?_, now_val := heff_ge, last6 := hlast6_inv }⟩
  have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hinv.routes6Empty]; rfl
  have hwrap6 : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
      ok ({ hBase with last6 := last6_new }, out') := by
    have hw6_step : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ((if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then do
            let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
            ok (src128, dst128, o1, hBase.last6_until)
          else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) >>=
          fun (i2, i3, o, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o), last6_until := i4 }, out1)) := by
      unfold wrap6
      have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
      have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
      simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
      rcases hBase.last6 with ⟨a, b, c0⟩
      change ((if (a != src128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else if (b != dst128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else ok (a, b, c0, hBase.last6_until)) >>=
        fun (i2, i3, o1, i4) =>
          fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
          fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
      by_cases h1 : (a != src128) = true
      · simp only [h1, Bool.true_or, ↓reduceIte]; rfl
      · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (b != dst128) = true
        · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hw6_step, hlast6_step, bind_tc_ok]
    rcases hln : last6_new with ⟨a, b, c0⟩
    change (fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
        fun (_, out1) => ok ({ hBase with last6 := (a, b, c0), last6_until := hBase.last6_until }, out1)) = _
    rw [hw, bind_tc_ok]
  refine IpLayerTop.wrap_iff.mpr ⟨{ hBase with last6 := last6_new }, rfl,
    IpEffect.host_wrap_effect.mpr ⟨out', ?_, ite_eq_left bare⟩⟩
  unfold Host.wrap_bare
  rw [call_time_eq, bind_ok, heff_ok, bind_ok]
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol c.hop_limit sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol s.host.config.hop_limit sa da out) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hhl_eq, hwrap6']
  | some h =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol h sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol h sa da out) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hwrap6']

/-! ## Master UNCONDITIONAL specification for `Ip.header`, `Ip.want`, and `Ip.wrap` -/

/-- What `Ip.header` answers on the request `rq`, `o`, and what `Ip.want` and `Ip.wrap` then do.
A sent or refused IPv4 request is a step with the IPv4 Identification rule left
out (`Whole.StepAnyIds4`), and `IdsStep` says what it drew. -/
structure HeaderSpecFor
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for mem s.host rq = ok o
  /-- `Sending.Now hd`: the header fits the link, and the wrapped request is sent or refused as the spec does. -/
  now : ∀ hd, o = .Now hd →
      hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
      hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      (∀ (now : U64) (t : Nat) (out : Slice U8),
        t = max (min now.val (U64.max - 1)) s.host.now.val →
        out.length = hd.len.val + rq.payload.val →
        ∃ s' out' e q',
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem s now rq out =
            ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop (hd.len.val + rq.options.len.val) = out.val.drop (hd.len.val + rq.options.len.val) ∧
          Whole.StepAnyIds4 (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
            [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
            [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
          s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
          s'.host.icmp.count = s.host.icmp.count ∧ s'.host.icmp.most = s.host.icmp.most ∧
          s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
          IpInv mem c e4 e6 g4 g6 s' q' ∧
          IpLayerId4.IdsStep c q (IpLayerId4.hostIds s.host) e q' (IpLayerId4.hostIds s'.host)) ∧
      (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
        ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  /-- `Sending.Later`: `want` asks for a wake-up the host will give. -/
  later : o = .Later → ∀ (now : U64) s',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem s now rq = ok s' →
      IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max
  /-- `Sending.Never f`: the spec refuses the request with `f`. -/
  never : ∀ f, o = .Never f → ∀ _t : Nat,
      ∃ e, Whole.StepAnyIds4 (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

/-- Both families arm a finite wake when the header admission asks to retry. -/
theorem header_spec_later
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (routes : IpEffect.RoutesReadable mem s.host)
    (later : Host.header_for mem s.host rq = ok .Later)
    {frames : List StackBoundary.Frame} (owed : Owes mem s.host.icmp frames)
    (now : U64) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem s now rq = ok s') :
    IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max := by
  have armed := IpEffect.want_later_armed mem s s' now rq later ran
  have kept : IpEffect.RoutesReadable mem s'.host := by
    obtain ⟨_, rfl⟩ := IpEffect.want_only_updates_wake mem ran
    exact routes
  obtain ⟨w, run, finite⟩ := IpEffect.ip_wake_finite_when_armed mem s' kept
    (by
      obtain ⟨_, rfl⟩ := IpEffect.want_only_updates_wake mem ran
      exact owed.readable) armed
  rw [Machines.callNow_val] at armed
  exact ⟨armed, w, run, finite⟩

/-- Shared specification predicate for `Ip.header`, `Ip.want`, and `Ip.wrap`. -/
def HeaderSpecProp
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  ∃ o, HeaderSpecFor mem c e4 e6 g4 g6 s q rq o

end IpLayerSend
