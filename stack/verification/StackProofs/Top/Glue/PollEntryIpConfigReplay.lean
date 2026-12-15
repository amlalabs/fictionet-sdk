import StackProofs.Top.Glue.PollEntryIpConfigSpec

/-! Native-compatible `IpRoutesStep` instances (`PollEntryRoutesSpec.lean`),
stage-by-stage `Stack.configure` IP-side replay, effective lookup witnesses,
pending IP-to-transport report replay (`take_failed_v6`, `host.icmp`, `pull`),
and nested four-layer chain history lifts under `IpConfigRel`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Native-Compatible `IpRoutesStep` Instances & Exact Scope -/

section IpRoutesStepInstances

variable {R MB : Usize}

/-- The 5 IP-side direct configuration commands that advance `IpConfigRel`
unconditionally for arbitrary static routes and arbitrary populated `host.icmp`. -/
inductive DirectIpV4ConfigCall where
  | clearAddrs4
  | add4 (cidr : Cidr4)
  | setRouter4 (router4 : U32)
  | installRoutes (routing : Routing)
  | configured

def DirectIpV4ConfigCall.toIpRoutesCall : DirectIpV4ConfigCall → IpRoutesCall
  | .clearAddrs4 => .clearAddrs4
  | .add4 cidr => .add4 cidr
  | .setRouter4 gw4 => .setRouter4 gw4
  | .installRoutes routing => .installRoutes routing
  | .configured => .configured

def applyDirectIpV4Config (ip : StackDriven.IpState R MB) (c : DirectIpV4ConfigCall) :
    Result (StackDriven.IpState R MB) :=
  applyIpRoutesCall ip c.toIpRoutesCall

/-- Exact per-call admissibility for all 6 constructors of `IpRoutesCall`:
unconditional on the 5 IPv4/route/configured stages, and the exact
`routes6_len = 0#usize ∨ icmp.len = 0#usize` scope on `.configure6`. -/
def IpRoutesCall.admissible (ip : StackDriven.IpState R MB) : IpRoutesCall → Prop
  | .clearAddrs4 | .add4 _ | .setRouter4 _ | .installRoutes _ | .configured => True
  | .configure6 _ _ _ => ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize

/-- Uniform step theorem for any admissible `IpRoutesCall`: executes the exact
native `applyIpRoutesCall`, appends one silent `IpConfigEv` to `g₂`, leaves `h₂`
verbatim (zero synthesized reports or control answers), and preserves
`IpConfigStable`. -/
theorem applyIpRoutesCall_step_when_admissible
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall) (hadm : ic.admissible ip)
    (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip' es₂,
      applyIpRoutesCall ip ic = ok ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigStable ip ip' := by
  cases ic with
  | clearAddrs4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, hst, rel'⟩ := rel.clearAddrs4_step
    exact ⟨ip', [.clearAddrs4], hrun, rel', hst⟩
  | add4 cidr =>
    obtain ⟨added, ip', hrun, -, -, -, -, -, -, hst, rel'⟩ := rel.add4_step cidr
    exact ⟨ip', [.add4 cidr added], hrun, rel', hst⟩
  | setRouter4 gw4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, hst, rel'⟩ := rel.setRouter4_step gw4
    exact ⟨ip', [.setRouter4 gw4], hrun, rel', hst⟩
  | installRoutes routing =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, hst, rel'⟩ := rel.installRoutes_step routing
    exact ⟨ip', [.installRoutes (liveRoutes4 ip') (liveRoutes6 ip')], hrun, rel', hst⟩
  | configured =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, hst, rel'⟩ := rel.configured_step
    exact ⟨ip', [.configured ip.host.redirect4_set ip.host.has_pmtu4], hrun, rel', hst⟩
  | configure6 now addrs6 router6 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, -, hst, rel'⟩ := rel.configure6_step hadm now addrs6 router6
    exact ⟨ip', [.configure6 now (addrs6.val.take (min addrs6.length 8)) router6], hrun, rel', hst⟩

/-- Literally discharges `PollEntryRoutesSpec.IpRoutesStep` unconditionally for
all 5 IPv4/route/configured calls (arbitrary static routes, arbitrary populated
`host.icmp`, zero synthesized reports or control answers). -/
theorem applyDirectIpV4Config_ipRoutesStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyDirectIpV4Config (R := R) (MB := MB)) (fun _ => none)
      (IpConfigRel (R := R) (MB := MB) hosts ctor) := by
  intro ip g₂ h₂ ic rel
  obtain ⟨ip', es₂, hrun, rel', _⟩ :=
    applyIpRoutesCall_step_when_admissible ic.toIpRoutesCall (by cases ic <;> trivial) rel
  exact ⟨ip', es₂, hrun, rel'⟩

/-- Literally discharges `PollEntryRoutesSpec.IpRoutesStep` on the full unmodified
`applyIpRoutesCall` (all 6 constructors, including `.configure6` with arbitrary
static IPv4 and IPv6 routes) whenever `host.icmp` is empty (`icmp.len = 0#usize`). -/
theorem applyIpRoutesCall_ipRoutesStep_empty_icmp
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none)
      (fun ip g₂ h₂ => IpConfigRel (R := R) (MB := MB) hosts ctor ip g₂ h₂ ∧
        ip.host.icmp.len = 0#usize) := by
  intro ip g₂ h₂ ic ⟨rel, hicmp0⟩
  cases ic with
  | clearAddrs4 =>
    obtain ⟨ip', hrun, -, -, -, -, hicmp, -, rel'⟩ := rel.clearAddrs4_step
    exact ⟨ip', [.clearAddrs4], hrun, rel', by rw [hicmp, hicmp0]⟩
  | add4 cidr =>
    obtain ⟨added, ip', hrun, -, -, -, -, -, hicmp, -, rel'⟩ := rel.add4_step cidr
    exact ⟨ip', [.add4 cidr added], hrun, rel', by rw [hicmp, hicmp0]⟩
  | setRouter4 gw4 =>
    obtain ⟨ip', hrun, -, -, -, -, hicmp, -, rel'⟩ := rel.setRouter4_step gw4
    exact ⟨ip', [.setRouter4 gw4], hrun, rel', by rw [hicmp, hicmp0]⟩
  | installRoutes routing =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, hicmp, -, rel'⟩ := rel.installRoutes_step routing
    exact ⟨ip', [.installRoutes (liveRoutes4 ip') (liveRoutes6 ip')], hrun, rel', by rw [hicmp, hicmp0]⟩
  | configured =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, hicmp, -, rel'⟩ := rel.configured_step
    exact ⟨ip', [.configured ip.host.redirect4_set ip.host.has_pmtu4], hrun, rel', by rw [hicmp, hicmp0]⟩
  | configure6 now addrs6 router6 =>
    obtain ⟨q, liveOwed, body⟩ := rel
    obtain ⟨ip', hrun, hst, hb', -, -, -, -, -, -, -, -, -, -, -, -, -, howed'⟩ :=
      apply_configure6_exact body.bounds body.live_owed (Or.inr hicmp0) now addrs6 router6
    have hOwedNil : liveOwed = [] :=
      List.eq_nil_of_length_eq_zero (by rw [body.live_owed.frames_len, hicmp0]; rfl)
    have hicmp0' : ip'.host.icmp.len = 0#usize := by
      apply UScalar.eq_of_val_eq
      rw [← howed'.frames_len, hOwedNil]; rfl
    exact ⟨ip', [.configure6 now (addrs6.val.take (min addrs6.length 8)) router6], hrun,
      ⟨q, liveOwed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 ip') []),
        body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' howed'⟩, hicmp0'⟩

end IpRoutesStepInstances

/-! ## Section 2: Stage-by-Stage Native `Stack.configure` IP-Side Replay -/

section ConfigureReplay

variable {R MB : Usize}

/-- Fold the IP half of `Stack.configure_loop1` (repeated `Host.add4`) in exact
native order into `IpConfigRel`, preserving `h₂`, `IpConfigStable`, `host.icmp`,
`config`, `routes4`, `routes6`, `v6`, `six`, and `route_limits`. -/
theorem configure_loop1_ip_preserves_ipConfigRel
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host)
    (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    let ip' : StackDriven.IpState R MB := { ip with host := host' }
    ∃ es₂,
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigStable ip ip' ∧
      ip'.host.icmp = ip.host.icmp ∧
      ip'.host.route_limits = ip.host.route_limits := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv),
        ip.host = host → IpConfigRel hosts ctor ip g₂ h₂ →
        let ip' : StackDriven.IpState R MB := { ip with host := r.1 }
        ∃ es₂, IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧ IpConfigStable ip ip' ∧
          ip'.host.icmp = ip.host.icmp ∧ ip'.host.route_limits = ip.host.route_limits := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv),
          ip.host = host → IpConfigRel hosts ctor ip g₂ h₂ →
          let ip' : StackDriven.IpState R MB := { ip with host := r.1 }
          ∃ es₂, IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧ IpConfigStable ip ip' ∧
            ip'.host.icmp = ip.host.icmp ∧ ip'.host.route_limits = ip.host.route_limits)
      (Loop.answers_admissible5 _) ?_
    intro rec ih host link bcasts cnt i r h ip g₂ hH hrel
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, hbr, h⟩ := Library.bind_ok_inv h
      have hh2 : host2 = host1 := by
        cases added with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        | true =>
          simp only [↓reduceIte] at hbr
          obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
          have hh0 : h0 = host1 := by
            split at hsub
            · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub
              obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
              exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
      obtain ⟨link1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨q, liveOwed, body⟩ := hrel
      obtain ⟨added', ip1, hadd', hcall1, hst1, hb1, hicmp1, -, -, -, -, -, -, -, -, -, -, -, -, -, hrl1, -, -, -⟩ :=
        apply_add4_exact body.bounds cidr
      have hIpStep : applyIpRoutesCall ip (.add4 cidr) = ok { ip with host := host1 } := by
        simp only [applyIpRoutesCall, hH, hadd, Std.bind_ok]; rfl
      have hIp1Eq : ip1 = { ip with host := host1 } := Result.ok_injective (hcall1.symm.trans hIpStep)
      subst hIp1Eq
      have hrel1 : IpConfigRel hosts ctor { ip with host := host1 } (g₂ ++ [.add4 cidr added']) h₂ :=
        ⟨q, liveOwed, body.step_staged (fun _ hc => IpConfigEv.noConfusion hc) hst1 hb1
          (by rw [hicmp1]; exact body.live_owed)⟩
      obtain ⟨es2, hrel2, hst2, hicmp2, hrl2⟩ :=
        ih host2 link1 bcasts1 cnt1 i1 r h { ip with host := host1 } (g₂ ++ [.add4 cidr added']) hh2.symm hrel1
      exact ⟨.add4 cidr added' :: es2, by simpa only [List.append_assoc, List.singleton_append] using hrel2,
        hst1.trans hst2, hicmp2.trans hicmp1, hrl2.trans hrl1⟩
    · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
      have hEq : ({ ip with host := host } : StackDriven.IpState R MB) = ip := by cases ip; simp only [← hH]
      exact ⟨[], by simpa only [hEq, List.append_nil] using hrel, by rw [hEq]; exact .refl ip,
        by rw [hEq], by rw [hEq]⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run ip g₂ hHost rel

/-- Unconditional replay of stages 1–5 of `Stack.configure` (`.clearAddrs4` →
`configure_loop1` `add4`s → `.setRouter4` → `.installRoutes` → `.configured`,
stopping right before `.configure6`): exposes every IPv4/route/configured stage
even when `routes6_len > 0 ∧ icmp.len > 0`. -/
theorem stack_configure_ip_stages1_to_5_preserves_ipConfigRel
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ (ip1 : StackDriven.IpState R MB) (s6Slice : Slice Cidr6) (es₂ : List IpConfigEv),
      Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 self.last_now s6Slice routing.gateway6 = ok out.ip ∧
      IpConfigRel hosts ctor ip1 (g₂ ++ es₂) h₂ ∧
      IpConfigStable self.ip ip1 ∧
      ip1.host.icmp = self.ip.host.icmp ∧
      liveGateway4 ip1 = routing.gateway4 ∧
      ip1.host.routes4_len.val = min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val) ∧
      ip1.host.routes6_len.val = min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val) ∧
      liveRoutes4 ip1 = routing.routes4.val.take ip1.host.routes4_len.val ∧
      liveRoutes6 ip1 = routing.routes6.val.take ip1.host.routes6_len.val ∧
      ip1.host.redirect4_set = false ∧ ip1.host.has_pmtu4 = false := by
  obtain ⟨⟨steps⟩, -, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, _, _, s6Slice, _, host1, _, _, _, _, _, _, _, host2, ip1, ip2, _,
    _, _, _, _, _, _, hLoop1, _, _, _, _, hRoutes, hConfigured, hConfigure6, _, _, _, hIpEq⟩
  obtain ⟨ip0, h0, -, -, -, -, hicmp0, hst0, rel0⟩ := rel.clearAddrs4_step
  have hip0 : ip0 = { self.ip with host := { self.ip.host with v4_len := 0#usize } } :=
    Result.ok_injective h0.symm
  subst hip0
  obtain ⟨es1, rel1, hst1, hicmp1, hrl1⟩ :=
    configure_loop1_ip_preserves_ipConfigRel hLoop1 rfl rel0
  obtain ⟨ipGw, hGw, hgwVal, -, -, -, hicmpGw, hstGw, relGw⟩ := rel1.setRouter4_step routing.gateway4
  have hipGw : ipGw = { self.ip with host := { host1 with
      config := { host1.config with gateway4 := routing.gateway4 } } } := Result.ok_injective hGw.symm
  subst hipGw
  obtain ⟨ipR, hR, hr4l, hr6l, hr4, hr6, -, hgwR, hicmpR, hstR, relR⟩ := relGw.installRoutes_step routing
  have hInstCall : applyIpRoutesCall
      { self.ip with host := { host1 with config := { host1.config with gateway4 := routing.gateway4 } } }
      (.installRoutes routing) = ok { self.ip with host := host2 } := by
    simp only [applyIpRoutesCall, hRoutes, Std.bind_ok]
  have hipR : ipR = { self.ip with host := host2 } := Result.ok_injective (hR.symm.trans hInstCall)
  subst hipR
  obtain ⟨ipC, hC, hredC, hpmC, -, hgwC, hr4C, hr6C, hicmpC, hstC, relC⟩ := relR.configured_step
  have hipC : ipC = ip1 := Result.ok_injective (hC.symm.trans hConfigured)
  subst ipC
  have hRL : host1.route_limits = self.ip.host.route_limits := hrl1
  have hr4Len1 : ip1.host.routes4_len.val = min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val) := by
    have hK := ip_configured_keeps hConfigured
    rw [hK.2.2.2.2.2.1]; simpa [hRL] using hr4l
  have hr6Len1 : ip1.host.routes6_len.val = min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val) := by
    have hK := ip_configured_keeps hConfigured
    rw [hK.2.2.2.2.2.2.1]; simpa [hRL] using hr6l
  have hr4Take1 : liveRoutes4 ip1 = routing.routes4.val.take ip1.host.routes4_len.val := by
    have hK := ip_configured_keeps hConfigured; rw [hr4C, hr4, hK.2.2.2.2.2.1]
  have hr6Take1 : liveRoutes6 ip1 = routing.routes6.val.take ip1.host.routes6_len.val := by
    have hK := ip_configured_keeps hConfigured; rw [hr6C, hr6, hK.2.2.2.2.2.2.1]
  refine ⟨ip1, s6Slice, .clearAddrs4 :: es1 ++ [.setRouter4 routing.gateway4,
      .installRoutes (liveRoutes4 { self.ip with host := host2 }) (liveRoutes6 { self.ip with host := host2 }),
      .configured ({ self.ip with host := host2 } : StackDriven.IpState R MB).host.redirect4_set
        ({ self.ip with host := host2 } : StackDriven.IpState R MB).host.has_pmtu4],
    by rw [hIpEq]; exact hConfigure6,
    by simpa only [List.append_assoc, List.cons_append, List.nil_append] using relC,
    (hst0.trans hst1).trans (hstGw.trans (hstR.trans hstC)),
    hicmpC.trans (hicmpR.trans (hicmpGw.trans (hicmp1.trans hicmp0))),
    hgwC.trans (hgwR.trans hgwVal), hr4Len1, hr6Len1, hr4Take1, hr6Take1, hredC, hpmC⟩

/-- Full 6-stage native IP-side replay of `Stack.configure self ... = ok (true, out)`
into `IpConfigRel` under the exact `configure6` scope
(`routing.routes6_len = 0#usize ∨ self.ip.host.route_limits.2 = 0#usize ∨ self.ip.host.icmp.len = 0#usize`),
preserving `h₂` (every recorded boundary answer), `IpConfigStable`, and tracking
all effective IPv4/IPv6 routes and gateways. -/
theorem stack_configure_ip_preserves_ipConfigRel
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (hScope6 : routing.routes6_len = 0#usize ∨ self.ip.host.route_limits.2 = 0#usize ∨ self.ip.host.icmp.len = 0#usize)
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ es₂,
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpConfigStable self.ip out.ip ∧
      liveGateway4 out.ip = routing.gateway4 ∧
      liveRoutes4 out.ip = routing.routes4.val.take (min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val)) ∧
      liveRoutes6 out.ip = routing.routes6.val.take (min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val)) ∧
      liveAddrs6 out.ip = [] ∧
      out.ip.host.six.gateway = routing.gateway6 := by
  obtain ⟨ip1, s6Slice, es5, hConfigure6, rel5, hst5, hicmp5, hgw4, hr4l, hr6l, hr4, hr6, -, -⟩ :=
    stack_configure_ip_stages1_to_5_preserves_ipConfigRel hcfg rel
  have hAdm6 : ip1.host.routes6_len = 0#usize ∨ ip1.host.icmp.len = 0#usize := by
    rcases hScope6 with hr60 | hlim0 | hicmp0
    · left; apply UScalar.eq_of_val_eq; rw [hr6l, hr60]; simp
    · left; apply UScalar.eq_of_val_eq; rw [hr6l, hlim0]; simp
    · right; rw [hicmp5, hicmp0]
  obtain ⟨ip2', h6, -, hgw6, hv6', -, -, hgw4', hr4', hr6', hst6, rel6⟩ :=
    rel5.configure6_step hAdm6 self.last_now s6Slice routing.gateway6
  have hip2Eq : ip2' = out.ip := Result.ok_injective (h6.symm.trans hConfigure6)
  subst hip2Eq
  exact ⟨es5 ++ [.configure6 self.last_now (s6Slice.val.take (min s6Slice.length 8)) routing.gateway6],
    by simpa only [List.append_assoc] using rel6, hst5.trans hst6, hgw4'.trans hgw4,
    by rw [hr4', hr4, hr4l], by rw [hr6', hr6, hr6l], hv6', hgw6⟩

end ConfigureReplay

/-! ## Section 3: Pending Reports, Recorded Answers, End-to-End Witnesses & `IpInv` Re-Entry -/

section ReportsAndWitnesses

variable {R MB : Usize}

/-- Across any admissible `applyIpRoutesCall`, all recorded boundary answers in
`h₂` (`ups`, `downs`, `came`, `aboves`) remain verbatim (`h₂' = h₂`), pending
`failed_v6`/`retry`/`reasm` remain verbatim (`IpConfigStable`), `take_failed_v6`
replays any populated `failed_v6` token onto `h₂`, and `ipTakes.pull` returns
`.Nothing` without erasing populated `host.icmp` (`Owes`). -/
theorem ipConfigRel_preserves_pending_and_replays_reports
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall) (hadm : ic.admissible ip)
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (now : U64) :
    ∃ ip' es₂,
      applyIpRoutesCall ip ic = ok ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigStable ip ip' ∧
      (let token := if ip.failed_v6 = 0#u64 then none else some ip.failed_v6
       Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
         (StackEffect.Tx.ipMem R MB) ip' = ok (token, { ip' with failed_v6 := 0#u64 }) ∧
       IpConfigRel hosts ctor { ip' with failed_v6 := 0#u64 } (g₂ ++ es₂)
         (h₂ ++ token.toList.map fun t => .failedUp t.val)) ∧
      ((StackDriven.Prepare.ipTakes R MB).pull ip' now = ok (.Nothing, ip') ∧
        ∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp liveOwed) := by
  obtain ⟨ip', es₂, hrun, rel', hst⟩ := applyIpRoutesCall_step_when_admissible ic hadm rel
  have hfv6 : ip'.failed_v6 = ip.failed_v6 := hst.2.2.2.1
  have hTake := rel'.take_failed_v6_step
  have hPull := rel'.pull_step now
  refine ⟨ip', es₂, hrun, rel', hst, ?_, hPull.1, hPull.2.2⟩
  simpa only [hfv6] using hTake

/-- End-to-end concrete replay witness from any `IpRelHosts` state: runs the
actual 5-stage `applyIpRoutesCall` sequence replacing IPv4 address (`oldCidr4` →
`newCidr4`), default router (`oldGw4` → `newGw4`), and installing a nonempty
static route (`staticRoute4`), proving:
1. `IpConfigRel` holds across every stage with verbatim recorded boundary `h₂`,
2. subsequent native `Host.next_hop4_for_at` uses the new on-link subnet, new
   default router, and installed static route,
3. both old fixed-host and `routes4Empty` `IpInv` predicates fail on `ip₅`, and
4. any pending `ip₀.failed_v6` report is preserved and replayed by `take_failed_v6`. -/
theorem ipConfigRel_replaced_v4_and_route_replay_witness
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {base : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ip₀ : StackDriven.IpState R MB} {log : List Whole.Ev} {original : List IpLayerTop.IpEv}
    (rel₀ : IpRelHosts (StackEffect.stackMem R MB) hosts base v4 g4 g6 ctor ip₀ log original)
    (hV4 : liveAddrs4 ip₀ = [oldCidr4]) (hGw : liveGateway4 ip₀ = oldGw4)
    (hRedir : ip₀.host.redirect4_set = false)
    (hAddrLim : 1 ≤ ip₀.host.address_limits.1.val) (hRouteLim : 1 ≤ ip₀.host.route_limits.1.val)
    {routing : Routing} (hRoutingLen : routing.routes4_len = 1#usize)
    (hRouting0 : routing.routes4.val[0]? = some staticRoute4) :
    let h₂ := original.map ipHostEvent
    ∃ ip₁ ip₂ ip₃ ip₄ ip₅ es₂,
      applyIpRoutesCall ip₀ .clearAddrs4 = ok ip₁ ∧
      applyIpRoutesCall ip₁ (.add4 newCidr4) = ok ip₂ ∧
      applyIpRoutesCall ip₂ (.setRouter4 newGw4) = ok ip₃ ∧
      applyIpRoutesCall ip₃ (.installRoutes routing) = ok ip₄ ∧
      applyIpRoutesCall ip₄ .configured = ok ip₅ ∧
      IpConfigRel hosts ctor ip₅ (log.map .normal ++ es₂) h₂ ∧
      IpConfigStable ip₀ ip₅ ∧ ip₅.host.icmp = ip₀.host.icmp ∧
      (∀ now : U64, now.val < core.num.U64.MAX.val →
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstOnLinkNew 0#u8 now = ok (some dstOnLinkNew) ∧
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstOffLink 0#u8 now = ok (some newGw4) ∧
        Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip₅.host newCidr4.address dstRouted 0#u8 now = ok (some 0xc0a801fe#u32)) ∧
      (¬ ∃ c e4 e6 g4' g6' q, IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4' g6' ip₅ q) ∧
      (let token := if ip₀.failed_v6 = 0#u64 then none else some ip₀.failed_v6
       Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
         (StackEffect.Tx.ipMem R MB) ip₅ = ok (token, { ip₅ with failed_v6 := 0#u64 }) ∧
       IpConfigRel hosts ctor { ip₅ with failed_v6 := 0#u64 } (log.map .normal ++ es₂)
         (h₂ ++ token.toList.map fun t => .failedUp t.val)) := by
  intro h₂
  have hRel0 : IpConfigRel hosts ctor ip₀ (log.map .normal) h₂ := IpConfigRel.of_ipRelHosts rel₀
  obtain ⟨c₀, e6₀, -, q₀, at₀⟩ := rel₀
  have hb₀ : IpLiveBounds ip₀ := IpLiveBounds.of_ipInv at₀.inv
  obtain ⟨ip₁, ip₂, ip₃, ip₄, ip₅, h1, h2, h3, h4, h5, -, -, -, hr4Len5, -, hst, hicmp, -, -, hLook5⟩ :=
    ipv4_replace_and_route_native_witness hb₀ hV4 hGw at₀.inv.routes4Empty hRedir hAddrLim hRouteLim hRoutingLen hRouting0
  obtain ⟨ip₁', h1', -, -, -, -, -, -, rel1⟩ := hRel0.clearAddrs4_step
  have hEq1 : ip₁' = ip₁ := Result.ok_injective (h1'.symm.trans h1); subst ip₁'
  obtain ⟨added, ip₂', h2', -, -, -, -, -, -, -, rel2⟩ := rel1.add4_step newCidr4
  have hEq2 : ip₂' = ip₂ := Result.ok_injective (h2'.symm.trans h2); subst ip₂'
  obtain ⟨ip₃', h3', -, -, -, -, -, -, rel3⟩ := rel2.setRouter4_step newGw4
  have hEq3 : ip₃' = ip₃ := Result.ok_injective (h3'.symm.trans h3); subst ip₃'
  obtain ⟨ip₄', h4', -, -, -, -, -, -, -, -, rel4⟩ := rel3.installRoutes_step routing
  have hEq4 : ip₄' = ip₄ := Result.ok_injective (h4'.symm.trans h4); subst ip₄'
  obtain ⟨ip₅', h5', -, -, -, -, -, -, -, -, rel5⟩ := rel4.configured_step
  have hEq5 : ip₅' = ip₅ := Result.ok_injective (h5'.symm.trans h5); subst ip₅'
  have hRel5 : IpConfigRel hosts ctor ip₅ (log.map .normal ++
      [.clearAddrs4, .add4 newCidr4 added, .setRouter4 newGw4,
       .installRoutes (liveRoutes4 ip₄) (liveRoutes6 ip₄),
       .configured ip₄.host.redirect4_set ip₄.host.has_pmtu4]) h₂ := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rel5
  have hNoInv : ¬ ∃ c e4 e6 g4' g6' q, IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4' g6' ip₅ q :=
    routes4Empty_conflicts_installed_route4 (by rw [hr4Len5]; decide)
  have hfv6 : ip₅.failed_v6 = ip₀.failed_v6 := hst.2.2.2.1
  refine ⟨ip₁, ip₂, ip₃, ip₄, ip₅, _, h1, h2, h3, h4, h5, hRel5, hst, hicmp, hLook5, hNoInv, ?_⟩
  simpa only [hfv6] using hRel5.take_failed_v6_step

private theorem add4_keeps_aux_fields {host host' : StackHost R MB} {cidr : Cidr4} {added : Bool}
    (hrun : Host.add4 (StackEffect.Tx.ipMem R MB) host cidr = ok (added, host')) :
    host'.groups4 = host.groups4 ∧ host'.groups4_len = host.groups4_len ∧
    host'.groups6 = host.groups6 ∧ host'.groups6_len = host.groups6_len ∧
    host'.limit = host.limit ∧ host'.limit4 = host.limit4 ∧
    host'.ident4 = host.ident4 ∧ host'.ident4_wake = host.ident4_wake ∧
    host'.pmtu6 = host.pmtu6 ∧ host'.path_mtu_entries = host.path_mtu_entries ∧
    host'.has_pmtu6 = host.has_pmtu6 ∧ host'.link_mtu6 = host.link_mtu6 := by
  rw [IpEffect.add4_eq] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  change ite _ _ _ = _ at hrun
  split at hrun
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Clean unrouted IPv4 replacement + `.configured` re-entry: executes the 4
actual `applyIpRoutesCall` stages (`.clearAddrs4` → `.add4 newCidr4` →
`.setRouter4 newGw4` → `.configured`) and recovers full `IpInv` at the **new**
IPv4 config `( { baseC with gateway4 := newGw4 }, [newCidr4] )` when `q.owed = []`
and `q.reasm = []`. -/
theorem ipConfigRel_replace_v4_unrouted_restores_ipInv
    {baseC : Config} {baseE4 : List Cidr4} {baseE6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ip₀ : StackDriven.IpState R MB} {q : Whole.State}
    (hBase : IpInv (StackEffect.Tx.ipMem R MB) baseC baseE4 baseE6 g4 g6 ip₀ q)
    (hAddrLim : 1 ≤ ip₀.host.address_limits.1.val)
    (hOwedNil : q.owed = []) (hReasmNil : q.reasm = []) :
    ∃ ip₁ ip₂ ip₃ ip₄,
      applyIpRoutesCall ip₀ .clearAddrs4 = ok ip₁ ∧
      applyIpRoutesCall ip₁ (.add4 newCidr4) = ok ip₂ ∧
      applyIpRoutesCall ip₂ (.setRouter4 newGw4) = ok ip₃ ∧
      applyIpRoutesCall ip₃ .configured = ok ip₄ ∧
      liveAddrs4 ip₄ = [newCidr4] ∧ liveGateway4 ip₄ = newGw4 ∧
      IpInv (StackEffect.Tx.ipMem R MB) { baseC with gateway4 := newGw4 } [newCidr4] baseE6 g4 g6 ip₄
        { q with paths := { q.paths with routes := [] }
                 pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩ } := by
  have hb₀ : IpLiveBounds ip₀ := IpLiveBounds.of_ipInv hBase
  obtain ⟨h1, hv1, -, -, -, -, -, hicmp1, hst1, hb1⟩ := apply_clearAddrs4_exact hb₀
  set ip₁ : StackDriven.IpState R MB := { ip₀ with host := { ip₀.host with v4_len := 0#usize } }
  obtain ⟨added, ip₂, hadd2, h2, hst2, hb2, hicmp2, hcfg2, hv6_2, hv6l_2, -, hr4l_2, -, hr6l_2, hsix2,
    -, -, -, -, hAddrLim2, -, hAddTrue, -, hWillAdd⟩ := apply_add4_exact hb1 newCidr4
  have hAdded : added = true :=
    hWillAdd (by show 0 < 4; omega) (by show 0 < ip₀.host.address_limits.1.val; omega)
      (fun sl hsl => addrs_valid_newCidr4 sl (by simpa [hv1] using hsl))
  obtain ⟨hv2, hOk2⟩ := hAddTrue hAdded
  have hv2' : liveAddrs4 ip₂ = [newCidr4] := by simpa [hv1] using hv2
  obtain ⟨h3, -, -, -, -, -, -, hicmp3, hst3, hb3⟩ := apply_setRouter4_exact hb2 newGw4
  set ip₃ : StackDriven.IpState R MB :=
    { ip₂ with host := { ip₂.host with config := { ip₂.host.config with gateway4 := newGw4 } } }
  obtain ⟨ip₄, h4, hst4, hb4, hred4, -, hpm4, hlast4, hlast6, hAllNo4, hpay4, hpay6,
    hicmp4, hcfg4, hv4_4, hv4l_4, hv6_4, hv6l_4, -, hr4l_4, -, hr6l_4, hsix4⟩ := apply_configured_exact hb3
  obtain ⟨hg4, hg4l, hg6, hg6l, hlim, hlim4, hid4, hid4w, hpm6, hpmE, hhp6, hlm6⟩ := add4_keeps_aux_fields hadd2
  obtain ⟨_, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip₃ ip₄ h4
  have hCfg4 : ip₄.host.config = { baseC with gateway4 := newGw4 } := by
    rw [hcfg4]; show { ip₂.host.config with gateway4 := newGw4 } = { baseC with gateway4 := newGw4 }
    rw [hcfg2]; show { ip₀.host.config with gateway4 := newGw4 } = _; rw [hBase.cfgEq]
  have hv4Eq : liveAddrs4 ip₄ = [newCidr4] := by
    change ip₄.host.v4.val.take ip₄.host.v4_len.val = [newCidr4]; rw [hv4_4, hv4l_4]; exact hv2'
  have hMtu3 : ip₃.host.config.mtu = baseC.mtu := by
    show ip₂.host.config.mtu = baseC.mtu; rw [hcfg2]; exact congrArg Config.mtu hBase.cfgEq
  have hMtu6Eq : IpLayerPmtu.hostMtu6 ip₃.host = IpLayerPmtu.hostMtu6 ip₀.host := by
    simp only [IpLayerPmtu.hostMtu6, hMtu3, hBase.cfgEq]
    change (if ip₂.host.link_mtu6 = 0#u32 then baseC.mtu.val else ip₂.host.link_mtu6.val) = _
    rw [hlm6]
  have hRest := IpConfigRel.configured_restores_ipInv hBase
    ((hst1.trans hst2).trans (hst3.trans hst4))
    (by rw [hCfg4]) hb4.v4Len (by rw [hv4Eq, ← hv2']; exact hOk2)
    (by rw [hr4l_4]; exact hr4l_2.trans hBase.routes4Empty)
    (by rw [hr6l_4]; exact hr6l_2.trans hBase.routes6Empty)
    hred4 hlast4 hlast6 hpm4 hAllNo4
    (by rw [hpay4, hMtu3]) (by rw [hpay6, hMtu6Eq])
    (hv6_4.trans hv6_2) (hv6l_4.trans hv6l_2)
    (by rw [rC.outEq]; exact hg4) (by rw [rC.outEq]; exact hg4l)
    (by rw [rC.outEq]; exact hg6) (by rw [rC.outEq]; exact hg6l)
    (hicmp4.trans (hicmp3.trans (hicmp2.trans hicmp1)))
    (by rw [rC.outEq]; exact hlim) (by rw [rC.outEq]; exact hlim4)
    (by rw [rC.outEq]; exact hid4) (by rw [rC.outEq]; exact hid4w)
    (by rw [rC.outEq]; exact hpm6) (by rw [rC.outEq]; exact hpmE)
    (by rw [rC.outEq]; exact hhp6) (by rw [rC.outEq]; exact hlm6)
    (hsix4.trans hsix2) (by rw [rC.outEq]; exact hAddrLim2) hOwedNil hReasmNil
  refine ⟨ip₁, ip₂, ip₃, ip₄, h1, h2, h3, h4, hv4Eq, by show ip₄.host.config.gateway4 = newGw4; rw [hCfg4], ?_⟩
  simpa only [hCfg4, hv4Eq] using hRest

end ReportsAndWitnesses

/-! ## Section 4: Nested Four-Layer Chain History Integration (`PollEntryRoutesSpec`) -/

section NestedChain

variable {R MB : Usize}
variable {L₁ U Bl Ab'' Rq₃ Rd Rf Ur₃ Q₁ A₁ Q₃ A₃ KL₁ KL₂ KNet KU : Type}
  {lo : layer.Takes L₁ Bl StackDriven.ToIp Rf fictionet_interface_packets.Taken StackDriven.LinkReq Rd
    fictionet_interface_datagrams.SendRefusal KL₁}
  {up : layer.Takes (StackDriven.IpState R MB) StackDriven.ToIp StackDriven.IpUp
    fictionet_interface_packets.Taken (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable)
    StackDriven.IpReq StackDriven.LinkReq fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
    fictionet_interface_datagrams.SendRefusal) Bl StackDriven.IpUp Rf
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) StackDriven.IpReq Rd
    fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U StackDriven.IpUp Ab''
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Ur₃ Rq₃ StackDriven.IpReq
    fictionet_interface_datagrams.SendRefusal KU}
  {I₁ : L₁ → List (Ev Bl StackDriven.ToIp StackDriven.LinkReq fictionet_interface_packets.Taken Rd Rf Q₁ A₁
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev StackDriven.IpUp Ab'' Rq₃ Ur₃ StackDriven.IpReq
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
  {hosts : Whole.Hosts} {ctor : Whole.State → Prop}

local notation "IpInvEx" =>
  fun (s : StackDriven.IpState R MB) (h : List IpControlEv) =>
    ∃ g : List IpConfigEv, IpConfigRel hosts ctor s g h

theorem chain_inner_ip_config_step
    {net : layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    {H_inner : List (Ev Bl StackDriven.IpUp StackDriven.IpReq
      (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Rd Rf
      IpControlCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)}
    (hadm : ic.admissible net.upper)
    (hcall : applyIpRoutesCall net.upper ic = ok ip')
    (inv : ChainInv lo up I₁ IpInvEx net H_inner) :
    ChainInv lo up I₁ IpInvEx { net with upper := ip' } H_inner := by
  refine chain_inner_ip_routes_step (oq := none) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step_when_admissible ic hadm rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

theorem unlessoned_ip_config_step
    {net : layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    {H_u : List (Ev Bl StackDriven.IpUp StackDriven.IpReq
      (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Rd Rf
      IpControlCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)}
    (hadm : ic.admissible net.upper)
    (hcall : applyIpRoutesCall net.upper ic = ok ip')
    (inv : Unlessoned ci ai (ChainInv lo up I₁ IpInvEx) net H_u) :
    Unlessoned ci ai (ChainInv lo up I₁ IpInvEx) { net with upper := ip' } H_u := by
  refine unlessoned_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step_when_admissible ic hadm rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

theorem chain_outer_ip_config_step
    {state : layer.Chain (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal) U Rq₃ StackDriven.IpReq
      fictionet_interface_datagrams.SendRefusal}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ fictionet_interface_datagrams.SendRefusal)}
    (hadm : ic.admissible state.lower.upper)
    (hcall : applyIpRoutesCall state.lower.upper ic = ok ip')
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx))
      upperInv state H_outer) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx)) upperInv
      { state with lower := { state.lower with upper := ip' } } H_outer := by
  refine chain_outer_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step_when_admissible ic hadm rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

/-- Lift the entire 6-stage IP half of `Stack.configure self ... = ok (true, out)`
across the nested four-layer `ChainInv`, leaving `H_outer`, Link, and transports unchanged. -/
theorem chain_outer_stack_configure_ip_step
    {state : layer.Chain (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal) U Rq₃ StackDriven.IpReq
      fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ fictionet_interface_datagrams.SendRefusal)}
    (hIpEq : state.lower.upper = self.ip)
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (hScope6 : routing.routes6_len = 0#usize ∨ self.ip.host.route_limits.2 = 0#usize ∨ self.ip.host.icmp.len = 0#usize)
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx))
      upperInv state H_outer) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx)) upperInv
      { state with lower := { state.lower with upper := out.ip } } H_outer := by
  refine chain_outer_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  rw [hIpEq] at rel
  obtain ⟨es₂, rel', -⟩ := stack_configure_ip_preserves_ipConfigRel hcfg hScope6 rel
  exact ⟨g₂ ++ es₂, rel'⟩

end NestedChain

#print axioms applyIpRoutesCall_step_when_admissible
#print axioms applyDirectIpV4Config_ipRoutesStep
#print axioms applyIpRoutesCall_ipRoutesStep_empty_icmp
#print axioms configure_loop1_ip_preserves_ipConfigRel
#print axioms stack_configure_ip_stages1_to_5_preserves_ipConfigRel
#print axioms stack_configure_ip_preserves_ipConfigRel
#print axioms ipConfigRel_preserves_pending_and_replays_reports
#print axioms ipConfigRel_replaced_v4_and_route_replay_witness
#print axioms ipConfigRel_replace_v4_unrouted_restores_ipInv
#print axioms chain_inner_ip_config_step
#print axioms unlessoned_ip_config_step
#print axioms chain_outer_ip_config_step
#print axioms chain_outer_stack_configure_ip_step

end StackGlue.Poll
