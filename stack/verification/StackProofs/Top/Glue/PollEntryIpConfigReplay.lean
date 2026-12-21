import StackProofs.Top.Glue.PollEntryIpConfigSpec
import StackProofs.Top.Glue.PollNativeConfigureOwed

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
  | installRoutes (routing : fictionet_layer_ip.given.Routing)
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

/-- A native step that writes nothing the history tells of keeps `IpConfigRel` with the
same history: it needs the stable fields, the bounds, and the messages owed after it. -/
theorem IpConfigRel.keeps {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip ip' : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (stable : IpConfigStable ip ip')
    (bounds : IpLiveBounds ip → IpLiveBounds ip')
    (owed : ∀ frames, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames →
      ∃ after, Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp after) :
    IpConfigRel hosts ctor ip' g₂ h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨after, owes⟩ := owed liveOwed body.live_owed
  refine ⟨q, after, ?_, body.kept⟩
  cases body.mode with
  | stable c e4 e6 g4 g6 atIp _ =>
    exact .staged c e4 e6 g4 g6 ip atIp stable (bounds body.bounds) owes
  | staged c e4 e6 g4 g6 baseIp baseAt before _ _ =>
    exact .staged c e4 e6 g4 g6 baseIp baseAt (before.trans stable) (bounds body.bounds) owes

/-- Taking the learned Redirect out answers and clears only its flag. -/
theorem IpConfigRel.takeRedirect4_step {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (now : U64) :
    ∃ ip', applyIpRoutesCall ip (.takeRedirect4 now) = ok ip' ∧
      ip' = { ip with host := { ip.host with redirect4_set := false } } ∧
      IpConfigStable ip ip' ∧ IpConfigRel hosts ctor ip' g₂ h₂ := by
  have bounds : IpLiveBounds ip := by obtain ⟨_, _, body⟩ := rel; exact body.bounds
  have run : applyIpRoutesCall ip (.takeRedirect4 now) =
      ok { ip with host := { ip.host with redirect4_set := false } } := by
    unfold applyIpRoutesCall Host.take_redirect4
    cases on : ip.host.redirect4_set with
    | false =>
      have same : ({ ip.host with redirect4_set := false } : StackHost R MB) = ip.host := by rw [← on]
      simp [same]
    | true =>
      obtain ⟨_, hop⟩ := next_hop4_for_at_total (StackEffect.Tx.ipMem R MB)
        { ip.host with redirect4_set := false } ip.host.v4.to_slice ip.host.routes4.to_slice rfl
        (by simpa [Array.to_slice, Slice.length] using bounds.v4Len) rfl
        ip.host.redirect4_src ip.host.redirect4_dst ip.host.redirect4_tos now
      simp [hop]
  exact ⟨_, run, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rel.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun b => ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
      b.mtu6Ge, b.mtu6Le, b.icmpCountHalf⟩) (fun frames owes => ⟨frames, owes⟩)⟩

/-- Putting a Redirect back answers, and writes only the Redirect's own fields. -/
theorem keep_redirect4_answers {floor : Nat} {ip : StackDriven.IpState R MB}
    (bounds : IpLiveBounds ip floor) (now : U64)
    (learned : Option Redirect4) :
    ∃ after, Host.keep_redirect4 (StackEffect.Tx.ipMem R MB) ip.host now learned = ok after ∧
      (after = ip.host ∨ ∃ r : Redirect4, after = { ip.host with
        redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
        redirect4_set := true, redirect4_gw := r.gateway }) := by
  cases learned with
  | none => exact ⟨ip.host, rfl, .inl rfl⟩
  | some r =>
    have read : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref
      ip.host.v4 = ok ip.host.v4.to_slice := rfl
    have fits : ip.host.v4_len.val ≤ ip.host.v4.to_slice.length := by
      simpa [Array.to_slice, Slice.length] using bounds.v4Len
    obtain ⟨sends, hSends⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem R MB) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.source
    obtain ⟨near, hNear, _⟩ := Library.ok_of_spec (IpLayerV4.on_arrival_net_spec
      (StackEffect.Tx.ipMem R MB) ip.host.config _ [] [] [] ip.host _ read fits rfl r.gateway)
    obtain ⟨wide, hWide, _⟩ := Library.ok_of_spec
      (broadcast_hop4_spec (StackEffect.Tx.ipMem R MB) ip.host _ read fits r.gateway)
    obtain ⟨ours, hOurs⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem R MB) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.gateway
    obtain ⟨next, hop⟩ := next_hop4_for_at_total (StackEffect.Tx.ipMem R MB) ip.host _
      ip.host.routes4.to_slice read fits rfl r.source r.destination r.tos now
    unfold Host.keep_redirect4
    simp only [hSends, hNear, hWide, hOurs, hop, bind_ok]
    cases sends
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases near
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases wide
    swap
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases ours
    swap
    · exact ⟨ip.host, by simp, .inl rfl⟩
    by_cases same : r.router = next
    · refine ⟨_, ?_, .inr ⟨r, rfl⟩⟩
      rw [← same]
      cases r.router <;> simp
    · refine ⟨ip.host, ?_, .inl rfl⟩
      cases before : r.router <;> cases next <;> simp_all

/-- Putting a Redirect back keeps the relation with the same history. -/
theorem IpConfigRel.keepRedirect4_step {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (now : U64) (learned : Option Redirect4) :
    ∃ ip', applyIpRoutesCall ip (.keepRedirect4 now learned) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpConfigRel hosts ctor ip' g₂ h₂ := by
  have bounds : IpLiveBounds ip := by obtain ⟨_, _, body⟩ := rel; exact body.bounds
  obtain ⟨after, run, same⟩ := keep_redirect4_answers bounds now learned
  refine ⟨{ ip with host := after }, by simp [applyIpRoutesCall, run], ?_⟩
  rcases same with rfl | ⟨r, rfl⟩
  · exact ⟨.refl ip, rel⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rel.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b => ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
        b.mtu6Ge, b.mtu6Le, b.icmpCountHalf⟩) (fun frames owes => ⟨frames, owes⟩)⟩

/-- The IPv4 recheck of the owed messages keeps the relation with the same history. -/
theorem IpConfigRel.recheckOwedV4_step {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (now : U64) :
    ∃ ip', applyIpRoutesCall ip (.recheckOwedV4 now) = ok ip' ∧
      IpConfigStable ip ip' ∧ IpConfigRel hosts ctor ip' g₂ h₂ := by
  obtain ⟨_, liveOwed, body⟩ := id rel
  have bounds := body.bounds
  have answers := fun frames owes => IpLayerDropTo.native_revalidate4_answers
    (StackEffect.Tx.ipMem R MB) bounds.memLaws ip.host ip.host.v4.to_slice ip.host.routes4.to_slice rfl
    (by simpa [Array.to_slice, Slice.length] using bounds.v4Len) rfl now frames owes bounds.icmpCountHalf
  obtain ⟨after, run, same, count, _, _, _⟩ := answers liveOwed body.live_owed
  have owed : ∀ frames, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames →
      ∃ left, Owes (StackEffect.Tx.ipMem R MB) after.icmp left := by
    intro frames owes
    obtain ⟨other, otherRun, _, _, _, _, left⟩ := answers frames owes
    rw [Result.ok_injective (run.symm.trans otherRun)]
    exact ⟨_, left⟩
  refine ⟨{ ip with host := after }, by simp [applyIpRoutesCall, run], ?_⟩
  generalize after.icmp = ring at same count owed
  subst same
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rel.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun b => ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
      b.mtu6Ge, b.mtu6Le, by rw [count]; exact b.icmpCountHalf⟩) owed⟩

/-- Uniform step theorem for any `IpRoutesCall`: executes the exact
native `applyIpRoutesCall`, appends at most one silent `IpConfigEv` to `g₂`, leaves `h₂`
verbatim (zero synthesized reports or control answers), and preserves
`IpConfigStable`. -/
theorem applyIpRoutesCall_step
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall)
    (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip' es₂,
      applyIpRoutesCall ip ic = ok ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigStable ip ip' := by
  cases ic with
  | takeRedirect4 now =>
    obtain ⟨ip', hrun, -, hst, rel'⟩ := rel.takeRedirect4_step now
    exact ⟨ip', [], hrun, by rw [List.append_nil]; exact rel', hst⟩
  | keepRedirect4 now learned =>
    obtain ⟨ip', hrun, hst, rel'⟩ := rel.keepRedirect4_step now learned
    exact ⟨ip', [], hrun, by rw [List.append_nil]; exact rel', hst⟩
  | recheckOwedV4 now =>
    obtain ⟨ip', hrun, hst, rel'⟩ := rel.recheckOwedV4_step now
    exact ⟨ip', [], hrun, by rw [List.append_nil]; exact rel', hst⟩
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
    obtain ⟨ip', hrun, -, -, -, -, -, -, -, -, hst, rel'⟩ := rel.configure6_step now addrs6 router6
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
    applyIpRoutesCall_step ic.toIpRoutesCall rel
  exact ⟨ip', es₂, hrun, rel'⟩

/-- `PollEntryRoutesSpec.IpRoutesStep` for every `applyIpRoutesCall`, with static routes
installed and messages owed or not. -/
theorem applyIpRoutesCall_ipRoutesStep
    (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyIpRoutesCall (R := R) (MB := MB)) (fun _ => none)
      (IpConfigRel (R := R) (MB := MB) hosts ctor) := by
  intro ip g₂ h₂ ic rel
  obtain ⟨ip', es₂, hrun, rel', _⟩ := applyIpRoutesCall_step ic rel
  exact ⟨ip', es₂, hrun, rel'⟩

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

/-- The IP state of a native configuration just before its `Ip.configure6`. -/
def beforeSix {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages self addrs4 len4 addrs6 len6 routing out) :
    StackDriven.IpState R MB :=
  { stages.configured with host := stages.recheckedV4 }

/-- What the IP half of a native configuration has done just before `Ip.configure6`, and the
history it leaves. The Redirect learned before either stands or is gone. Of the messages
owed, those stay that the IPv4 recheck keeps on this same state. -/
structure ConfiguredBeforeSix (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (before : StackDriven.IpState R MB) (now : U64) (routing : fictionet_layer_ip.given.Routing)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpControlEv) : Prop where
  rel : ∃ es₂, IpConfigRel hosts ctor ip (g₂ ++ es₂) h₂
  stable : IpConfigStable before ip
  gateway4 : liveGateway4 ip = routing.gateway4
  routes4Len : ip.host.routes4_len.val = min routing.routes4_len.val (min 8 before.host.route_limits.1.val)
  routes6Len : ip.host.routes6_len.val = min routing.routes6_len.val (min 8 before.host.route_limits.2.val)
  routes4 : liveRoutes4 ip = routing.routes4.val.take ip.host.routes4_len.val
  routes6 : liveRoutes6 ip = routing.routes6.val.take ip.host.routes6_len.val
  redirect : ip.host.redirect4_set = false ∨ redirOf ip.host = redirOf before.host
  has_pmtu4 : ip.host.has_pmtu4 = before.host.has_pmtu4
  owed : ∀ frames, Owes (StackEffect.Tx.ipMem R MB) before.host.icmp frames →
    Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp
      (IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB)
        { ip.host with icmp := before.host.icmp } .V4
        (core.cmp.impls.OrdU64.max now before.host.now) frames)

/-- The native IP half of `Stack.configure` up to `Ip.configure6`, with static routes
installed and messages owed or not. -/
theorem stack_configure_ip_before_six
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (stages : NativeStackConfigureStages self addrs4 addrs4_len addrs6 addrs6_len routing out)
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ConfiguredBeforeSix hosts ctor self.ip self.last_now routing (beforeSix stages) g₂ h₂ := by
  have bounds0 : IpLiveBounds self.ip := by obtain ⟨_, _, body⟩ := rel; exact body.bounds
  -- the Redirect is taken out
  let ipT : StackDriven.IpState R MB := { self.ip with host := stages.hostTaken }
  have took := native_configure_take_redirect4_readback
    (before := self) (after := { self with ip := ipT }) stages.takeRedirect
  have takenSame : ipT = { self.ip with host := { self.ip.host with redirect4_set := false } } := by
    rcases took with ⟨off, _, same⟩ | ⟨_, same, _⟩
    · have same' : stages.hostTaken = self.ip.host := same
      show ({ self.ip with host := stages.hostTaken } : StackDriven.IpState R MB) = _
      rw [same', ← off]
    · have same' : stages.hostTaken = { self.ip.host with redirect4_set := false } := same
      show ({ self.ip with host := stages.hostTaken } : StackDriven.IpState R MB) = _
      rw [same']
  have relT : IpConfigRel hosts ctor ipT g₂ h₂ := by
    rw [takenSame]
    exact rel.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b => ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
        b.mtu6Ge, b.mtu6Le, b.icmpCountHalf⟩) (fun frames owes => ⟨frames, owes⟩)
  have stT : IpConfigStable self.ip ipT := by rw [takenSame]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have limitsT : ipT.host.route_limits = self.ip.host.route_limits := by rw [takenSame]
  -- the five recorded calls
  obtain ⟨ip0, h0, -, -, -, -, -, hst0, rel0⟩ := relT.clearAddrs4_step
  have hip0 : ip0 = { ipT with host := { ipT.host with v4_len := 0#usize } } :=
    Result.ok_injective h0.symm
  subst hip0
  obtain ⟨es1, rel1, hst1, -, hrl1⟩ := configure_loop1_ip_preserves_ipConfigRel stages.address4 rfl rel0
  obtain ⟨ipGw, hGw, hgwVal, -, -, -, -, hstGw, relGw⟩ := rel1.setRouter4_step routing.gateway4
  have hipGw : ipGw = { self.ip with host := { stages.hostV4 with
      config := { stages.hostV4.config with gateway4 := routing.gateway4 } } } := Result.ok_injective hGw.symm
  subst hipGw
  obtain ⟨ipR, hR, hr4l, hr6l, hr4, hr6, -, hgwR, -, hstR, relR⟩ := relGw.installRoutes_step routing
  have hInstCall : applyIpRoutesCall
      { self.ip with host := { stages.hostV4 with
        config := { stages.hostV4.config with gateway4 := routing.gateway4 } } }
      (.installRoutes routing) = ok { self.ip with host := stages.routed } := by
    simp only [applyIpRoutesCall, stages.routes, Std.bind_ok]
  have hipR : ipR = { self.ip with host := stages.routed } := Result.ok_injective (hR.symm.trans hInstCall)
  subst hipR
  obtain ⟨ipC, hC, hredC, -, -, hgwC, hr4C, hr6C, -, hstC, relC⟩ := relR.configured_step
  have hipC : ipC = stages.configured := Result.ok_injective (hC.symm.trans stages.configureIp)
  subst ipC
  have hRL : stages.hostV4.route_limits = self.ip.host.route_limits := hrl1.trans limitsT
  have hK := ip_configured_keeps stages.configureIp
  have stC : IpConfigStable self.ip stages.configured :=
    (stT.trans (hst0.trans hst1)).trans (hstGw.trans (hstR.trans hstC))
  -- the Redirect is put back or not
  let ipK : StackDriven.IpState R MB := { stages.configured with host := stages.keptRedirect }
  have kept := native_configure_keep_redirect4_readback
    (before := { self with ip := stages.configured }) (after := { self with ip := ipK }) stages.keepRedirect
  have ring : stages.keptRedirect.icmp = self.ip.host.icmp := stages.keeps_owed_before_recheck
  have keptSame : ∃ s d tos on gw, stages.keptRedirect = { stages.configured.host with
      redirect4_src := s, redirect4_dst := d, redirect4_tos := tos, redirect4_set := on, redirect4_gw := gw } := by
    rcases kept with same | ⟨r, _, _, _, _, _, _, same⟩
    · exact ⟨stages.configured.host.redirect4_src, stages.configured.host.redirect4_dst,
        stages.configured.host.redirect4_tos, stages.configured.host.redirect4_set,
        stages.configured.host.redirect4_gw, same⟩
    · exact ⟨r.source, r.destination, r.tos, true, r.gateway, same⟩
  have redirect : stages.keptRedirect.redirect4_set = false ∨
      redirOf stages.keptRedirect = redirOf self.ip.host := by
    rcases kept with same | ⟨r, learned, _, _, _, _, _, same⟩
    · left
      have same' : stages.keptRedirect = stages.configured.host := same
      rw [same']; exact hredC
    · right
      rcases took with ⟨_, none, _⟩ | ⟨on, _, router, _, some'⟩
      · rw [none] at learned; cases learned
      · rw [some'] at learned
        have key := Option.some.inj learned
        have same' : stages.keptRedirect = { stages.configured.host with
          redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
          redirect4_set := true, redirect4_gw := r.gateway } := same
        rw [same', ← key]
        simp [redirOf, on]
  have relK : IpConfigRel hosts ctor ipK _ h₂ := relC.keeps
    (by obtain ⟨_, _, _, _, _, same⟩ := keptSame
        exact ⟨rfl, rfl, rfl, rfl, (by have e := congrArg Host.now same; exact e),
          (by have e := congrArg Host.acquiring4 same; exact e)⟩)
    (fun b => by
      obtain ⟨_, _, _, _, _, same⟩ := keptSame
      show IpLiveBounds { stages.configured with host := stages.keptRedirect }
      rw [same]
      exact ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
        b.mtu6Ge, b.mtu6Le, b.icmpCountHalf⟩)
    (fun frames owes => ⟨frames, by
      obtain ⟨_, _, _, _, _, same⟩ := keptSame
      show Owes _ stages.keptRedirect.icmp frames
      rw [same]; exact owes⟩)
  -- the IPv4 recheck
  have recheck := native_revalidate_owed_host_frame
    (before := { self with ip := ipK }) (after := { self with ip := beforeSix stages }) stages.recheckV4
  have rechecked : stages.recheckedV4 = { stages.keptRedirect with icmp := stages.recheckedV4.icmp } := recheck
  have boundsK : IpLiveBounds ipK := by obtain ⟨_, _, body⟩ := relK; exact body.bounds
  have clock : stages.keptRedirect.now = self.ip.host.now := by
    obtain ⟨_, _, _, _, _, same⟩ := keptSame
    rw [same]
    exact stC.2.2.2.2.1
  have answers : ∀ frames, Owes (StackEffect.Tx.ipMem R MB) self.ip.host.icmp frames →
      stages.recheckedV4.icmp.count = self.ip.host.icmp.count ∧
      Owes (StackEffect.Tx.ipMem R MB) stages.recheckedV4.icmp
        (IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB) stages.keptRedirect .V4
          (core.cmp.impls.OrdU64.max self.last_now self.ip.host.now) frames) := by
    intro frames owes
    have run := IpLayerDropTo.native_revalidate_owed_of_run (StackEffect.Tx.ipMem R MB) bounds0.memLaws
      self.last_now .V4 frames (by rw [ring]; exact owes) (by rw [ring]; exact bounds0.icmpCountHalf)
      stages.recheckV4
    refine ⟨by rw [run.2.2.1, ring], ?_⟩
    rw [← clock]
    exact run.2.2.2.2.2
  have relV4 : IpConfigRel hosts ctor (beforeSix stages) _ h₂ := relK.keeps
    ⟨rfl, rfl, rfl, rfl,
      (by have e := congrArg Host.now rechecked; exact e),
      (by have e := congrArg Host.acquiring4 rechecked; exact e)⟩
    (fun b => by
      have count : stages.recheckedV4.icmp.count = self.ip.host.icmp.count := by
        obtain ⟨_, liveOwed, body⟩ := rel
        exact (answers liveOwed body.live_owed).1
      show IpLiveBounds { stages.configured with host := stages.recheckedV4 }
      rw [rechecked]
      exact ⟨b.memLaws, b.v4Len, b.v6Len, b.routes4Len, b.routes6Len, b.sixLen, b.mtuGe, b.mtuLe,
        b.mtu6Ge, b.mtu6Le, by rw [count]; exact bounds0.icmpCountHalf⟩)
    (fun frames owes => ⟨_, (answers frames (by rw [← ring]; exact owes)).2⟩)
  obtain ⟨s, d, tos, on, gw, keptEq⟩ := keptSame
  have frame : stages.recheckedV4 = { stages.configured.host with
      redirect4_src := s, redirect4_dst := d, redirect4_tos := tos, redirect4_set := on,
      redirect4_gw := gw, icmp := stages.recheckedV4.icmp } := by
    rw [keptEq] at rechecked; exact rechecked
  have len4 : stages.recheckedV4.routes4_len = stages.configured.host.routes4_len := (by have e := congrArg Host.routes4_len frame; exact e)
  have len6 : stages.recheckedV4.routes6_len = stages.configured.host.routes6_len := (by have e := congrArg Host.routes6_len frame; exact e)
  have tab4 : stages.recheckedV4.routes4 = stages.configured.host.routes4 := (by have e := congrArg Host.routes4 frame; exact e)
  have tab6 : stages.recheckedV4.routes6 = stages.configured.host.routes6 := (by have e := congrArg Host.routes6 frame; exact e)
  have sixFrame := IpLayerDropTo.native_configure6_field_frame (StackEffect.Tx.ipMem R MB) self.last_now
    stages.valid6 routing.gateway6 stages.configure6
  refine ⟨⟨_, by simpa only [List.append_assoc] using relV4⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stC.trans ⟨rfl, rfl, rfl, rfl, (by have e := congrArg Host.now frame; exact e), (by have e := congrArg Host.acquiring4 frame; exact e)⟩
  · show stages.recheckedV4.config.gateway4 = _
    have config := congrArg Host.config frame
    rw [config]; exact hgwC.trans (hgwR.trans hgwVal)
  · show stages.recheckedV4.routes4_len.val = _
    rw [len4, hK.2.2.2.2.2.1]; simpa [hRL] using hr4l
  · show stages.recheckedV4.routes6_len.val = _
    rw [len6, hK.2.2.2.2.2.2.1]; simpa [hRL] using hr6l
  · show stages.recheckedV4.routes4.val.take stages.recheckedV4.routes4_len.val =
      routing.routes4.val.take stages.recheckedV4.routes4_len.val
    rw [tab4, len4]; show liveRoutes4 stages.configured = _; rw [hr4C, hr4, hK.2.2.2.2.2.1]
  · show stages.recheckedV4.routes6.val.take stages.recheckedV4.routes6_len.val =
      routing.routes6.val.take stages.recheckedV4.routes6_len.val
    rw [tab6, len6]; show liveRoutes6 stages.configured = _; rw [hr6C, hr6, hK.2.2.2.2.2.2.1]
  · show stages.recheckedV4.redirect4_set = false ∨ redirOf stages.recheckedV4 = _
    rw [rechecked]; exact redirect
  · have whole := stages.keeps_learned_mtu.2.1
    rw [stages.returned_layers.2.1, sixFrame] at whole
    exact whole
  · intro frames owes
    have same : ({ stages.recheckedV4 with icmp := self.ip.host.icmp } : StackHost R MB) = stages.keptRedirect := by
      rw [rechecked, ← ring]
    show Owes _ stages.recheckedV4.icmp (IpLayerDropTo.nativeRechecked _
      { stages.recheckedV4 with icmp := self.ip.host.icmp } .V4 _ frames)
    rw [same]
    exact (answers frames owes).2

/-- The whole IP half of `Stack.configure self ... = ok (true, out)` on `IpConfigRel`,
with static routes installed and messages owed or not: `h₂` and `IpConfigStable` are kept,
and the routes, gateways and IPv6 addresses are those the call asked for. -/
theorem stack_configure_ip_preserves_ipConfigRel
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ es₂,
      IpConfigRel hosts ctor out.ip (g₂ ++ es₂) h₂ ∧
      IpConfigStable self.ip out.ip ∧
      liveGateway4 out.ip = routing.gateway4 ∧
      liveRoutes4 out.ip = routing.routes4.val.take (min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val)) ∧
      liveRoutes6 out.ip = routing.routes6.val.take (min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val)) ∧
      liveAddrs6 out.ip = installedSix out.ip.host.six (min 4 out.ip.host.address_limits.2.val) ∧
      out.ip.host.six.gateway = routing.gateway6 := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  have before := stack_configure_ip_before_six stages rel
  obtain ⟨es5, rel5⟩ := before.rel
  obtain ⟨ip2', h6, -, hgw6, hv6', -, -, hgw4', hr4', hr6', hst6, rel6⟩ :=
    rel5.configure6_step self.last_now stages.valid6 routing.gateway6
  have hip2Eq : ip2' = out.ip := by
    rw [stages.returned_layers.2.1]
    exact Result.ok_injective (h6.symm.trans stages.configure6)
  rw [hip2Eq] at hgw6 hv6' hgw4' hr4' hr6' hst6 rel6
  have limits : (beforeSix stages).host.address_limits = out.ip.host.address_limits := by
    rw [stages.returned_layers.2.1]
    exact (congrArg (fun ip : StackDriven.IpState R MB => ip.host.address_limits)
      (IpLayerDropTo.native_configure6_field_frame (StackEffect.Tx.ipMem R MB) self.last_now
        stages.valid6 routing.gateway6 stages.configure6)).symm
  exact ⟨es5 ++ [.configure6 self.last_now (stages.valid6.val.take (min stages.valid6.length 8)) routing.gateway6],
    by simpa only [List.append_assoc] using rel6, before.stable.trans hst6, hgw4'.trans before.gateway4,
    by rw [hr4', before.routes4, before.routes4Len], by rw [hr6', before.routes6, before.routes6Len],
    by rw [hv6', limits], hgw6⟩

end ConfigureReplay

/-! ## Section 3: Pending Reports, Recorded Answers, End-to-End Witnesses & `IpInv` Re-Entry -/

section ReportsAndWitnesses

variable {R MB : Usize}

/-- Across any `applyIpRoutesCall`, all recorded boundary answers in
`h₂` (`ups`, `downs`, `came`, `aboves`) remain verbatim (`h₂' = h₂`), pending
`failed_v6`/`retry`/`reasm` remain verbatim (`IpConfigStable`), `take_failed_v6`
replays any populated `failed_v6` token onto `h₂`, and `ipTakes.pull` returns
`.Nothing` without erasing populated `host.icmp` (`Owes`). -/
theorem ipConfigRel_preserves_pending_and_replays_reports
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall)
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
  obtain ⟨ip', es₂, hrun, rel', hst⟩ := applyIpRoutesCall_step ic rel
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
    (off : ip₀.host.config.any_ip = false)
    (hV4 : liveAddrs4 ip₀ = [oldCidr4]) (hGw : liveGateway4 ip₀ = oldGw4)
    (hRedir : ip₀.host.redirect4_set = false)
    (hAddrLim : 1 ≤ ip₀.host.address_limits.1.val) (hRouteLim : 1 ≤ ip₀.host.route_limits.1.val)
    {routing : fictionet_layer_ip.given.Routing} (hRoutingLen : routing.routes4_len = 1#usize)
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
  have hRel0 : IpConfigRel hosts ctor ip₀ (log.map .normal) h₂ := IpConfigRel.of_ipRelHosts rel₀ off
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
    host'.has_pmtu6 = host.has_pmtu6 ∧ host'.link_mtu6 = host.link_mtu6 ∧
    host'.has_pmtu4 = host.has_pmtu4 ∧ host'.pmtu4 = host.pmtu4 := by
  rw [IpEffect.add4_eq] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  change ite _ _ _ = _ at hrun
  split at hrun
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
        { q with paths := { q.paths with routes := [] } } := by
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
  obtain ⟨hg4, hg4l, hg6, hg6l, hlim, hlim4, hid4, hid4w, hpm6, hpmE, hhp6, hlm6, hhas4, hrows4⟩ := add4_keeps_aux_fields hadd2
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
    hred4 hlast4 hlast6 (hpm4.trans hhas4) (hAllNo4.trans hrows4)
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
    (hcall : applyIpRoutesCall net.upper ic = ok ip')
    (inv : ChainInv lo up I₁ IpInvEx net H_inner) :
    ChainInv lo up I₁ IpInvEx { net with upper := ip' } H_inner := by
  refine chain_inner_ip_routes_step (oq := none) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step ic rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

theorem unlessoned_ip_config_step
    {net : layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    {H_u : List (Ev Bl StackDriven.IpUp StackDriven.IpReq
      (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Rd Rf
      IpControlCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)}
    (hcall : applyIpRoutesCall net.upper ic = ok ip')
    (inv : Unlessoned ci ai (ChainInv lo up I₁ IpInvEx) net H_u) :
    Unlessoned ci ai (ChainInv lo up I₁ IpInvEx) { net with upper := ip' } H_u := by
  refine unlessoned_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step ic rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

theorem chain_outer_ip_config_step
    {state : layer.Chain (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal) U Rq₃ StackDriven.IpReq
      fictionet_interface_datagrams.SendRefusal}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ fictionet_interface_datagrams.SendRefusal)}
    (hcall : applyIpRoutesCall state.lower.upper ic = ok ip')
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx))
      upperInv state H_outer) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx)) upperInv
      { state with lower := { state.lower with upper := ip' } } H_outer := by
  refine chain_outer_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  obtain ⟨ip'', es₂, hrun, rel', -⟩ := applyIpRoutesCall_step ic rel
  have hEq : ip' = ip'' := Result.ok_injective (hcall.symm.trans hrun)
  subst hEq; exact ⟨g₂ ++ es₂, rel'⟩

/-- Lift the entire 6-stage IP half of `Stack.configure self ... = ok (true, out)`
across the nested four-layer `ChainInv`, leaving `H_outer`, Link, and transports unchanged. -/
theorem chain_outer_stack_configure_ip_step
    {state : layer.Chain (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
      fictionet_interface_datagrams.SendRefusal) U Rq₃ StackDriven.IpReq
      fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ fictionet_interface_datagrams.SendRefusal)}
    (hIpEq : state.lower.upper = self.ip)
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx))
      upperInv state H_outer) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ IpInvEx)) upperInv
      { state with lower := { state.lower with upper := out.ip } } H_outer := by
  refine chain_outer_ip_routes_step (oq := none) (fun _ h => by cases h) inv ?_
  rintro h₂ ⟨g₂, rel⟩
  rw [hIpEq] at rel
  obtain ⟨es₂, rel', -⟩ := stack_configure_ip_preserves_ipConfigRel hcfg rel
  exact ⟨g₂ ++ es₂, rel'⟩

end NestedChain

#print axioms applyIpRoutesCall_step
#print axioms applyDirectIpV4Config_ipRoutesStep
#print axioms applyIpRoutesCall_ipRoutesStep
#print axioms configure_loop1_ip_preserves_ipConfigRel
#print axioms stack_configure_ip_before_six
#print axioms stack_configure_ip_preserves_ipConfigRel
#print axioms ipConfigRel_preserves_pending_and_replays_reports
#print axioms ipConfigRel_replaced_v4_and_route_replay_witness
#print axioms ipConfigRel_replace_v4_unrouted_restores_ipInv
#print axioms chain_inner_ip_config_step
#print axioms unlessoned_ip_config_step
#print axioms chain_outer_ip_config_step
#print axioms chain_outer_stack_configure_ip_step

end StackGlue.Poll
