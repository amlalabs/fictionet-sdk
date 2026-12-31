import FictionetLayerIp
import Library
import Endpoints.Ipv4Id
import IpLayer.Effect.Identification4

/-! # `Host::new`, the one place proofs read it

Effect relation characterizing every callee result and initial field value
produced by `Host.new`. Calls to `icmp.Limit.new` and `payload_limits` appear
directly as callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Witness data produced by `Host::new`. -/
structure HostNewWitness (A4 A6 R4 R6 P4 P6 : Type _) where
  limit : icmp.Limit
  payloadMax : U32 × U32
  v4Slice : Slice Cidr4
  v4Filled : Slice Cidr4
  v4Back : Slice Cidr4 → A4
  v6Slice : Slice Cidr6
  v6Filled : Slice Cidr6
  v6Back : Slice Cidr6 → A6
  rt4Slice : Slice routes.Route4
  rt4Filled : Slice routes.Route4
  rt4Back : Slice routes.Route4 → R4
  rt6Slice : Slice routes.Route6
  rt6Filled : Slice routes.Route6
  rt6Back : Slice routes.Route6 → R6
  pmtu4Read : Slice PathMtu4
  pmtu6Read : Slice Pmtu6
  pmtu4Slice : Slice PathMtu4
  pmtu4Filled : Slice PathMtu4
  pmtu4Back : Slice PathMtu4 → P4
  pmtu6Slice : Slice Pmtu6
  pmtu6Filled : Slice Pmtu6
  pmtu6Back : Slice Pmtu6 → P6

/-- The empty host built from its allocated tables and initialized caches. -/
noncomputable def hostNewState {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (config : Config)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : HostNewWitness A4 A6 R4 R6 P4 P6) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  {
    config
    six := { NO_CONFIGURED6 with gateway := config.gateway6 }
    v4 := w.v4Back w.v4Filled
    v4_len := 0#usize
    v6 := w.v6Back w.v6Filled
    v6_len := 0#usize
    last4 := (0#u32, none)
    last6 := (0#u128, 0#u128, none)
    limit := w.limit
    limit4 := w.limit
    icmp := owed
    payload_max := w.payloadMax
    routes4_len := 0#usize
    routes6_len := 0#usize
    default4 := 0#usize
    default6 := 0#usize
    now := 0#u64
    last4_until := core.num.U64.MAX
    last6_until := core.num.U64.MAX
    routes4 := w.rt4Back w.rt4Filled
    routes6 := w.rt6Back w.rt6Filled
    want_wake := core.num.U64.MAX
    redirect4_src := 0#u32
    redirect4_dst := 0#u32
    redirect4_tos := 0#u8
    redirect4_set := false
    redirect4_gw := 0#u32
    redirect4_router := 0#u32
    groups4_len := 0#usize
    groups6_len := 0#usize
    groups4 := Std.Array.repeat 8#usize multicast.NO_GROUP4
    groups6 := Std.Array.repeat 8#usize multicast.NO_GROUP6
    reports := reports.GroupReports.NONE
    pmtu6 := w.pmtu6Back w.pmtu6Filled
    path_mtu_entries := (w.pmtu4Read.len, w.pmtu6Read.len)
    has_pmtu4 := false
    has_pmtu6 := false
    ident4 := ⟨EndpointsProofs.foldKey config.ipv4_id_key, Std.Array.repeat 64#usize 0#u16,
      Std.Array.repeat 64#usize 0#u64, 0#u64⟩
    ident6 := ⟨EndpointsProofs.foldKey config.ipv4_id_key, 0#u32⟩
    link_mtu6 := 0#u32
    acquiring4 := Acquiring.No
    pmtu4 := w.pmtu4Back w.pmtu4Filled
    address_limits := (core.num.Usize.MAX, core.num.Usize.MAX)
    route_limits := (core.num.Usize.MAX, core.num.Usize.MAX) }

theorem host_new_eq
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pathMtus : P4 × P6) :
    Host.new mem config v4 v6 rt4 rt6 owed pathMtus = (do
      let pmtu4Read ← mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref pathMtus.1
      let pmtu6Read ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref pathMtus.2
      let limit ← icmp.Limit.new
      let payloadMax ← payload_limits config.mtu
      let (addresses4, back4) ← mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut v4
      let filled4 ← core.slice.Slice.fill Cidr4.Insts.CoreCloneClone addresses4 NO_CIDR4
      let (addresses6, back6) ← mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut v6
      let filled6 ← core.slice.Slice.fill Cidr6.Insts.CoreCloneClone addresses6 NO_CIDR6
      let (routes4, routesBack4) ← mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut rt4
      let routesFilled4 ← core.slice.Slice.fill routes.Route4.Insts.CoreCloneClone routes4 routes.NO_ROUTE4
      let (routes6, routesBack6) ← mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut rt6
      let routesFilled6 ← core.slice.Slice.fill routes.Route6.Insts.CoreCloneClone routes6 routes.NO_ROUTE6
      let (pmtu4Slice, pmtu4Back) ← mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut pathMtus.1
      let pmtu4Filled ← core.slice.Slice.fill PathMtu4.Insts.CoreCloneClone pmtu4Slice NO_PMTU4
      let (pmtu6Slice, pmtu6Back) ← mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut pathMtus.2
      let pmtu6Filled ← core.slice.Slice.fill Pmtu6.Insts.CoreCloneClone pmtu6Slice NO_PMTU6
      ok (hostNewState config owed {
        limit, payloadMax, v4Slice := addresses4, v4Filled := filled4, v4Back := back4,
        v6Slice := addresses6, v6Filled := filled6, v6Back := back6,
        rt4Slice := routes4, rt4Filled := routesFilled4, rt4Back := routesBack4,
        rt6Slice := routes6, rt6Filled := routesFilled6, rt6Back := routesBack6,
        pmtu4Read, pmtu6Read, pmtu4Slice, pmtu4Filled, pmtu4Back,
        pmtu6Slice, pmtu6Filled, pmtu6Back })) := by
  cases pathMtus
  unfold Host.new hostNewState configured6_of
  simp only [EndpointsProofs.fold_key_eq, IpLayerId4.new_spec, id6.Identifications.new, bind_ok]
  rfl

/-- Pure effect relation of `Host::new`. -/
structure HostNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pathMtus : P4 × P6)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : HostNewWitness A4 A6 R4 R6 P4 P6) : Prop where
  limitCall : icmp.Limit.new = ok w.limit
  payloadCall : payload_limits config.mtu = ok w.payloadMax
  v4Mut : mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut v4 = ok (w.v4Slice, w.v4Back)
  v4Fill : core.slice.Slice.fill Cidr4.Insts.CoreCloneClone w.v4Slice NO_CIDR4 = ok w.v4Filled
  v6Mut : mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut v6 = ok (w.v6Slice, w.v6Back)
  v6Fill : core.slice.Slice.fill Cidr6.Insts.CoreCloneClone w.v6Slice NO_CIDR6 = ok w.v6Filled
  rt4Mut : mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut rt4 = ok (w.rt4Slice, w.rt4Back)
  rt4Fill : core.slice.Slice.fill routes.Route4.Insts.CoreCloneClone w.rt4Slice routes.NO_ROUTE4 =
    ok w.rt4Filled
  rt6Mut : mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut rt6 = ok (w.rt6Slice, w.rt6Back)
  rt6Fill : core.slice.Slice.fill routes.Route6.Insts.CoreCloneClone w.rt6Slice routes.NO_ROUTE6 =
    ok w.rt6Filled
  pmtu4Read : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref pathMtus.1 = ok w.pmtu4Read
  pmtu6Read : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref pathMtus.2 = ok w.pmtu6Read
  pmtu4Mut : mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut pathMtus.1 = ok (w.pmtu4Slice, w.pmtu4Back)
  pmtu4Fill : core.slice.Slice.fill PathMtu4.Insts.CoreCloneClone w.pmtu4Slice NO_PMTU4 = ok w.pmtu4Filled
  pmtu6Mut : mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut pathMtus.2 = ok (w.pmtu6Slice, w.pmtu6Back)
  pmtu6Fill : core.slice.Slice.fill Pmtu6.Insts.CoreCloneClone w.pmtu6Slice NO_PMTU6 = ok w.pmtu6Filled
  outEq : out = hostNewState config owed w

theorem host_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pathMtus : P4 × P6)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host.new mem config v4 v6 rt4 rt6 owed pathMtus = ok out) :
    ∃ w, HostNewRun mem config v4 v6 rt4 rt6 owed pathMtus out w := by
  rw [host_new_eq] at h
  obtain ⟨pmtu4Read, hp4Read, h⟩ := Library.bind_ok_inv h
  obtain ⟨pmtu6Read, hp6Read, h⟩ := Library.bind_ok_inv h
  obtain ⟨lim, hlim, h⟩ := Library.bind_ok_inv h
  obtain ⟨pmax, hpmax, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨v4Slice, v4Back⟩, hv4Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨v4Filled, hv4Fill, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨v6Slice, v6Back⟩, hv6Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨v6Filled, hv6Fill, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨rt4Slice, rt4Back⟩, hrt4Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨rt4Filled, hrt4Fill, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨rt6Slice, rt6Back⟩, hrt6Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨rt6Filled, hrt6Fill, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨pmtu4Slice, pmtu4Back⟩, hp4Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨pmtu4Filled, hp4Fill, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨pmtu6Slice, pmtu6Back⟩, hp6Mut, h⟩ := Library.bind_ok_inv h
  obtain ⟨pmtu6Filled, hp6Fill, h⟩ := Library.bind_ok_inv h
  exact ⟨{
    limit := lim, payloadMax := pmax,
    v4Slice, v4Filled, v4Back, v6Slice, v6Filled, v6Back,
    rt4Slice, rt4Filled, rt4Back, rt6Slice, rt6Filled, rt6Back,
    pmtu4Read, pmtu6Read, pmtu4Slice, pmtu4Filled, pmtu4Back,
    pmtu6Slice, pmtu6Filled, pmtu6Back
  }, {
    limitCall := hlim, payloadCall := hpmax,
    v4Mut := hv4Mut, v4Fill := hv4Fill, v6Mut := hv6Mut, v6Fill := hv6Fill,
    rt4Mut := hrt4Mut, rt4Fill := hrt4Fill, rt6Mut := hrt6Mut, rt6Fill := hrt6Fill,
    pmtu4Read := hp4Read, pmtu6Read := hp6Read, pmtu4Mut := hp4Mut, pmtu4Fill := hp4Fill,
    pmtu6Mut := hp6Mut, pmtu6Fill := hp6Fill, outEq := (Library.ok_inj h).symm
  }⟩

theorem host_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pathMtus : P4 × P6)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {w : HostNewWitness A4 A6 R4 R6 P4 P6}
    (r : HostNewRun mem config v4 v6 rt4 rt6 owed pathMtus out w) :
    Host.new mem config v4 v6 rt4 rt6 owed pathMtus = ok out := by
  rw [host_new_eq]
  simp only [r.pmtu4Read, r.pmtu6Read, r.limitCall, r.payloadCall,
    r.v4Mut, r.v4Fill, r.v6Mut, r.v6Fill, r.rt4Mut, r.rt4Fill, r.rt6Mut, r.rt6Fill,
    r.pmtu4Mut, r.pmtu4Fill, r.pmtu6Mut, r.pmtu6Fill, Std.bind_ok, Std.uncurry_apply_pair]
  rw [r.outEq]

/-- Characterization of `Host::new` in terms of `HostNewRun`. -/
theorem host_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pathMtus : P4 × P6)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host.new mem config v4 v6 rt4 rt6 owed pathMtus = ok out ↔
      ∃ w, HostNewRun mem config v4 v6 rt4 rt6 owed pathMtus out w :=
  ⟨host_new_to_run mem config v4 v6 rt4 rt6 owed pathMtus out,
   fun ⟨_, r⟩ => host_new_of_run mem config v4 v6 rt4 rt6 owed pathMtus out r⟩

end IpEffect
