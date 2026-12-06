import FictionetLayerIp
import CodecMeaning

/-! # `Host::new`, the one place proofs read it

`new` makes a host with no address, route or group: it clears the four
address and route arenas (`NO_CIDR4`, `NO_CIDR6`, `NO_ROUTE4`, `NO_ROUTE6`),
starts both ICMP limiters full (`icmp.Limit.new`), takes the payload limits
of the configured MTU (`payload_limits`), keeps the ICMP ring it is given,
and sets the clock to 0 with no wake, no cached next hop, no redirect and
no path MTU learned.

`host_new_effect` states a run as `HostNewRun`, with the slices it fills in
`HostNewWitness`. It is the only proof that unfolds `Host.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Witness data produced by `Host::new`. -/
structure HostNewWitness (A4 A6 R4 R6 : Type) where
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

/-- Pure effect relation of `Host::new`. -/
structure HostNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb) (w : HostNewWitness A4 A6 R4 R6) : Prop where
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
  configEq : out.config = config
  v4Eq : out.v4 = w.v4Back w.v4Filled
  v4LenEq : out.v4_len = 0#usize
  v6Eq : out.v6 = w.v6Back w.v6Filled
  v6LenEq : out.v6_len = 0#usize
  last4Eq : out.last4 = (0#u32, none)
  last6Eq : out.last6 = (0#u128, 0#u128, none)
  limitEq : out.limit = w.limit
  limit4Eq : out.limit4 = w.limit
  icmpEq : out.icmp = owed
  payloadMaxEq : out.payload_max = w.payloadMax
  routes4LenEq : out.routes4_len = 0#usize
  routes6LenEq : out.routes6_len = 0#usize
  nowEq : out.now = 0#u64
  last4UntilEq : out.last4_until = core.num.U64.MAX
  last6UntilEq : out.last6_until = core.num.U64.MAX
  routes4Eq : out.routes4 = w.rt4Back w.rt4Filled
  routes6Eq : out.routes6 = w.rt6Back w.rt6Filled
  wantWakeEq : out.want_wake = core.num.U64.MAX
  redirect4SrcEq : out.redirect4_src = 0#u32
  redirect4DstEq : out.redirect4_dst = 0#u32
  redirect4TosEq : out.redirect4_tos = 0#u8
  redirect4SetEq : out.redirect4_set = false
  redirect4GwEq : out.redirect4_gw = 0#u32
  groups4LenEq : out.groups4_len = 0#usize
  groups6LenEq : out.groups6_len = 0#usize
  groups4Eq : out.groups4 = Std.Array.repeat 8#usize multicast.NO_GROUP4
  groups6Eq : out.groups6 = Std.Array.repeat 8#usize multicast.NO_GROUP6
  pmtu6Eq : out.pmtu6 = Std.Array.repeat 61#usize NO_PMTU6
  linkMtu6Eq : out.link_mtu6 = 0#u32
  acquiring4Eq : out.acquiring4 = Acquiring.No
  pmtu4Eq : out.pmtu4 = Std.Array.repeat 61#usize NO_PMTU4

theorem host_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host.new mem config v4 v6 rt4 rt6 owed = ok out) :
    ∃ w, HostNewRun mem config v4 v6 rt4 rt6 owed out w := by
  unfold Host.new at h
  obtain ⟨lim, hlim, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨pmax, hpmax, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨⟨v4Slice, v4Back⟩, hv4Mut, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨v4Filled, hv4Fill, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨⟨v6Slice, v6Back⟩, hv6Mut, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨v6Filled, hv6Fill, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨⟨rt4Slice, rt4Back⟩, hrt4Mut, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨rt4Filled, hrt4Fill, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨⟨rt6Slice, rt6Back⟩, hrt6Mut, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨rt6Filled, hrt6Fill, h⟩ := CodecMeaning.bind_eq_ok h
  obtain rfl := Result.ok_injective h
  exact ⟨{
    limit := lim
    payloadMax := pmax
    v4Slice := v4Slice
    v4Filled := v4Filled
    v4Back := v4Back
    v6Slice := v6Slice
    v6Filled := v6Filled
    v6Back := v6Back
    rt4Slice := rt4Slice
    rt4Filled := rt4Filled
    rt4Back := rt4Back
    rt6Slice := rt6Slice
    rt6Filled := rt6Filled
    rt6Back := rt6Back
  }, {
    limitCall := hlim
    payloadCall := hpmax
    v4Mut := hv4Mut
    v4Fill := hv4Fill
    v6Mut := hv6Mut
    v6Fill := hv6Fill
    rt4Mut := hrt4Mut
    rt4Fill := hrt4Fill
    rt6Mut := hrt6Mut
    rt6Fill := hrt6Fill
    configEq := rfl
    v4Eq := rfl
    v4LenEq := rfl
    v6Eq := rfl
    v6LenEq := rfl
    last4Eq := rfl
    last6Eq := rfl
    limitEq := rfl
    limit4Eq := rfl
    icmpEq := rfl
    payloadMaxEq := rfl
    routes4LenEq := rfl
    routes6LenEq := rfl
    nowEq := rfl
    last4UntilEq := rfl
    last6UntilEq := rfl
    routes4Eq := rfl
    routes6Eq := rfl
    wantWakeEq := rfl
    redirect4SrcEq := rfl
    redirect4DstEq := rfl
    redirect4TosEq := rfl
    redirect4SetEq := rfl
    redirect4GwEq := rfl
    groups4LenEq := rfl
    groups6LenEq := rfl
    groups4Eq := rfl
    groups6Eq := rfl
    pmtu6Eq := rfl
    linkMtu6Eq := rfl
    acquiring4Eq := rfl
    pmtu4Eq := rfl
  }⟩

theorem host_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb) {w : HostNewWitness A4 A6 R4 R6}
    (r : HostNewRun mem config v4 v6 rt4 rt6 owed out w) :
    Host.new mem config v4 v6 rt4 rt6 owed = ok out := by
  unfold Host.new
  simp only [r.limitCall, r.payloadCall, r.v4Mut, r.v4Fill, r.v6Mut, r.v6Fill,
    r.rt4Mut, r.rt4Fill, r.rt6Mut, r.rt6Fill, Std.bind_ok, Std.uncurry_apply_pair, ok.injEq]
  cases out
  have h1 := r.configEq; have h2 := r.v4Eq; have h3 := r.v4LenEq; have h4 := r.v6Eq
  have h5 := r.v6LenEq; have h6 := r.last4Eq; have h7 := r.last6Eq; have h8 := r.limitEq
  have h9 := r.limit4Eq; have h10 := r.icmpEq; have h11 := r.payloadMaxEq
  have h12 := r.routes4LenEq; have h13 := r.routes6LenEq; have h14 := r.nowEq
  have h15 := r.last4UntilEq; have h16 := r.last6UntilEq; have h17 := r.routes4Eq
  have h18 := r.routes6Eq; have h19 := r.wantWakeEq; have h20 := r.redirect4SrcEq
  have h21 := r.redirect4DstEq; have h22 := r.redirect4TosEq; have h23 := r.redirect4SetEq
  have h24 := r.redirect4GwEq; have h25 := r.groups4LenEq; have h26 := r.groups6LenEq
  have h27 := r.groups4Eq; have h28 := r.groups6Eq; have h29 := r.pmtu6Eq
  have h30 := r.linkMtu6Eq; have h31 := r.acquiring4Eq; have h32 := r.pmtu4Eq
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  dsimp only at h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  rfl

/-- Characterization of `Host::new` in terms of `HostNewRun`. -/
theorem host_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (v4 : A4) (v6 : A6) (rt4 : R4) (rt6 : R6)
    (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb) :
    Host.new mem config v4 v6 rt4 rt6 owed = ok out ↔
      ∃ w, HostNewRun mem config v4 v6 rt4 rt6 owed out w :=
  ⟨host_new_to_run mem config v4 v6 rt4 rt6 owed out,
   fun ⟨_, r⟩ => host_new_of_run mem config v4 v6 rt4 rt6 owed out r⟩

end IpEffect
