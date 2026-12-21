import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveLayerOps
import StackProofs.Top.Glue.PollInstalledRoutes

/-! # Installed static-route preservation for non-arrival IP operations

Proves `SameInstalledRoutes` (unchanged `routes4`, `routes4_len`, `routes6`,
`routes6_len`, and `route_limits`) across every non-arrival host and IP layer
operation executed during `InterfaceOf.poll`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section InstalledRoutesPredicate

/-- Two IP hosts have identical installed IPv4/IPv6 static route arrays,
lengths, and route-table limits, and the same `any_ip`: what a configuration and the setters
decide, and no other call of IP changes. -/
def SameInstalledRoutes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.routes4 = h.routes4 ∧ h'.routes4_len = h.routes4_len ∧
  h'.routes6 = h.routes6 ∧ h'.routes6_len = h.routes6_len ∧
  h'.route_limits = h.route_limits ∧ h'.config.any_ip = h.config.any_ip

theorem SameInstalledRoutes.refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    SameInstalledRoutes h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameInstalledRoutes.trans {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h₁ h₂ h₃ : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h12 : SameInstalledRoutes h₁ h₂) (h23 : SameInstalledRoutes h₂ h₃) :
    SameInstalledRoutes h₁ h₃ :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
    h23.2.2.2.2.2.trans h12.2.2.2.2.2⟩

theorem SameInstalledRoutes.anyIp {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (same : SameInstalledRoutes h h') : h'.config.any_ip = h.config.any_ip := same.2.2.2.2.2

theorem SameInstalledRoutes.liveRoutes4_eq {R MB : Usize}
    {s s' : StackDriven.IpState R MB}
    (h : SameInstalledRoutes s.host s'.host) :
    liveRoutes4 s' = liveRoutes4 s := by
  simp only [liveRoutes4, h.1, h.2.1]

theorem SameInstalledRoutes.liveRoutes6_eq {R MB : Usize}
    {s s' : StackDriven.IpState R MB}
    (h : SameInstalledRoutes s.host s'.host) :
    liveRoutes6 s' = liveRoutes6 s := by
  simp only [liveRoutes6, h.2.2.1, h.2.2.2.1]

private def unpackHostRoutes {R MB : Usize}
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Configured6 × Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) :
    StackIpHost R MB :=
  match t with
  | (c, t0, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, six,
     a5, t6, p3, p4) =>
    { config := c, v4 := t0, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := six, acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

private def unpackHostRoutesFlat {R MB : Usize}
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Array Cidr6 8#usize × Usize × Array Bool 8#usize × Array Bool 8#usize × U128 × U128 × U64 ×
      Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) :
    StackIpHost R MB :=
  match t with
  | (c, t0, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, a2,
     i18, a3, a4, i19, i20, i21, a5, t6, p3, p4) =>
    { config := c, v4 := t0, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := Configured6.mk a2 i18 a3 a4 i19 i20 i21,
      acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

variable {R MB : Usize} in
theorem InstalledRoutesFrom.of_same {before after : iface.InterfaceOf R MB}
    {applied : iface.Addressing}
    (h : InstalledRoutesFrom before applied)
    (keep : SameInstalledRoutes before.stack.ip.host after.stack.ip.host) :
    InstalledRoutesFrom after applied := by
  unfold InstalledRoutesFrom InstalledContextRoutes at *
  simp only at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [keep.2.1, keep.2.2.2.2.1]; exact h.1
  · rw [keep.2.2.2.1, keep.2.2.2.2.1]; exact h.2.1
  · rw [keep.1, keep.2.1]; exact h.2.2.1
  · rw [keep.2.2.1, keep.2.2.2.1]; exact h.2.2.2

end InstalledRoutesPredicate

section HostOpsInstalledRoutes

theorem owed_only_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : SameInstalledRoutes h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.routes4) hf, congrArg (·.routes4_len) hf,
    congrArg (·.routes6) hf, congrArg (·.routes6_len) hf, congrArg (·.route_limits) hf,
    congrArg (·.config.any_ip) hf⟩

theorem paths_only_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : SameInstalledRoutes h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.routes4) hf, congrArg (·.routes4_len) hf,
    congrArg (·.routes6) hf, congrArg (·.routes6_len) hf, congrArg (·.route_limits) hf,
    congrArg (·.config.any_ip) hf⟩

theorem host_tick_keeps_installed_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (ht : Host.tick mem h now = ok (t, h')) : SameInstalledRoutes h h' := by
  unfold Host.tick at ht
  pop ht
  split at ht <;> (cases (Library.ok_pair_inj ht).2; exact SameInstalledRoutes.refl h)

theorem host_set_now_keeps_installed_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.set_now mem h now = ok h') : SameInstalledRoutes h h' := by
  unfold Host.set_now at hs
  pop hs; pop hs; pop2 hs
  split at hs <;> (cases Library.ok_inj hs; exact SameInstalledRoutes.refl h)

theorem host_path_mtu_clock_keeps_installed_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hp : Host.path_mtu_clock mem h now = ok h') : SameInstalledRoutes h h' := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hp
  split at hp
  · obtain ⟨⟨_, _⟩, htick, hp⟩ := Library.bind_ok_inv hp
    simp only [Std.uncurry_apply_pair] at hp
    cases Library.ok_inj hp
    exact host_tick_keeps_installed_routes htick
  · cases Library.ok_inj hp
    exact SameInstalledRoutes.refl h

theorem host_settle_owed_keeps_installed_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.settle_owed mem h now = ok h') : SameInstalledRoutes h h' := by
  unfold Host.settle_owed at hs
  pop2 hs; pop hs; pop hs; pop hs; pop2 hs
  split at hs
  · obtain ⟨⟨_, _⟩, htick, hs⟩ := Library.bind_ok_inv hs
    simp only [Std.uncurry_apply_pair] at hs
    cases Library.ok_inj hs
    have hr := host_tick_keeps_installed_routes htick
    exact hr
  · cases Library.ok_inj hs
    exact SameInstalledRoutes.refl h

theorem host_link_parameters_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {params : fictionet_interface_packets.LinkParameters}
    (hp : Host.link_parameters (ipMem R MB) h params = ok h') : SameInstalledRoutes h h' := by
  unfold Host.link_parameters at hp
  pop hp
  split at hp
  · iterate 3 pop hp
    pop2 hp
    cases Library.ok_inj hp
    exact SameInstalledRoutes.refl h
  · cases Library.ok_inj hp
    exact SameInstalledRoutes.refl h

private theorem host_add6_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : Cidr6} {b : Bool}
    (ha : Host.add6 (ipMem R MB) h cidr = ok (b, h')) : SameInstalledRoutes h h' := by
  rw [IpEffect.add6_eq] at ha
  pop ha
  split at ha
  · pop2 ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact SameInstalledRoutes.refl h
    · pop ha; pop ha; cases (Library.ok_pair_inj ha).2; exact SameInstalledRoutes.refl h
  · cases (Library.ok_pair_inj ha).2; exact SameInstalledRoutes.refl h

private theorem host_hold6_loop_keeps_installed_routes {R MB : Usize}
    {h : StackIpHost R MB} {dep : Bool} {at_ : Usize} {res}
    (hl : Host.hold6_loop (ipMem R MB) h dep at_ = ok res) :
    SameInstalledRoutes h (unpackHostRoutesFlat res) := by
  revert h at_ res hl
  apply Host.hold6_loop.fixpoint_induct
    (motive := fun f => ∀ h at_ res, f h at_ = ok res → SameInstalledRoutes h (unpackHostRoutesFlat res))
  · exact Loop.answers_admissible2 _
  · intro f ih h at_ res hl
    dsimp only at hl
    split at hl
    · pop hl; pop hl
      obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
      have hSame : SameInstalledRoutes h h1 := by
        split at hh1
        · pop hh1
          obtain ⟨⟨_, _⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
          cases Library.ok_inj hh1
          exact host_add6_keeps_installed_routes hadd
        · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl h
      obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
      exact hSame.trans (ih h1 at1 res hl)
    · cases Library.ok_inj hl; exact SameInstalledRoutes.refl h

private theorem host_hold6_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {dep : Bool}
    (hh : Host.hold6 (ipMem R MB) h dep = ok h') : SameInstalledRoutes h h' := by
  unfold Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  have hEq : h' = unpackHostRoutesFlat res := by
    cases res; exact (Library.ok_inj hh).symm
  rw [hEq]
  exact host_hold6_loop_keeps_installed_routes hloop

private theorem host_revalidate_owed_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {family : reasm.Version}
    (hr : Host.revalidate_owed (ipMem R MB) h now family = ok h') : SameInstalledRoutes h h' := by
  unfold Host.revalidate_owed at hr
  pop hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  exact SameInstalledRoutes.refl h

theorem ip_apply6_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : SameInstalledRoutes ip.host ip'.host := by
  unfold Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  pop ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  pop ha
  cases Library.ok_inj ha
  have h12 : SameInstalledRoutes ip.host h2 :=
    (host_hold6_keeps_installed_routes hh1).trans (host_hold6_keeps_installed_routes hh2)
  split at hh3
  · have h3 := host_revalidate_owed_keeps_installed_routes hh3
    exact h12.trans h3
  · cases Library.ok_inj hh3; exact h12

theorem v4_timed_out_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameInstalledRoutes h h' := by
  have hEq : v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_installed_routes hEq ht

theorem v6_timed_out_keeps_installed_routes {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameInstalledRoutes h h' := by
  have hEq : v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_installed_routes hEq ht

theorem ip_end_slot_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize} {now : U64}
    (he : Ip.end_slot (ipMem R MB) ip at_ now = ok ip') : SameInstalledRoutes ip.host ip'.host := by
  unfold Ip.end_slot at he
  pop he
  pop he
  obtain ⟨slot, -, he⟩ := Library.bind_ok_inv he
  pop he
  obtain ⟨h1, hh1, he⟩ := Library.bind_ok_inv he
  pop he
  cases Library.ok_inj he
  split at hh1
  · cases hver : slot.key.version with
    | V4 => simp only [hver] at hh1; have hr := v4_timed_out_keeps_installed_routes hh1; exact hr
    | V6 => simp only [hver] at hh1; have hr := v6_timed_out_keeps_installed_routes hh1; exact hr
  · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _

theorem ip_expire_key_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {key : reasm.Key} {now : U64}
    (he : Ip.expire_key (ipMem R MB) ip key now = ok ip') : SameInstalledRoutes ip.host ip'.host := by
  unfold Ip.expire_key at he
  pop he
  split at he
  · obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
    cases b with
    | false => cases Library.ok_inj he; exact SameInstalledRoutes.refl _
    | true => exact ip_end_slot_keeps_installed_routes he
  · cases Library.ok_inj he; exact SameInstalledRoutes.refl _

theorem ip_expire_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : Ip.expire (ipMem R MB) s now = ok s') : SameInstalledRoutes s.host s'.host := by
  have hLoop : ∀ (n1 : U64) (ip : StackEffect.StackIp R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) ip n1 at_ = ok res → SameInstalledRoutes ip.host res.1 := by
    intro n1
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res → SameInstalledRoutes ip.host res.1)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res hrun
      dsimp only at hrun
      split at hrun
      · pop hrun
        obtain ⟨ip1, hend, hrun⟩ := Library.bind_ok_inv hrun
        pop hrun
        have hStep : SameInstalledRoutes ip.host ip1.host := by
          split at hend
          · exact ip_end_slot_keeps_installed_routes hend
          · cases Library.ok_inj hend; exact SameInstalledRoutes.refl _
        exact hStep.trans (ih ip1 _ res hrun)
      · cases Library.ok_inj hrun; exact SameInstalledRoutes.refl _
  unfold Ip.expire at h
  obtain ⟨n1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, hrun, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases Library.ok_inj h
  exact hLoop n1 s 0#usize _ hrun

end HostOpsInstalledRoutes

section LayerOpsInstalledRoutes

theorem ip_unblocked_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : SameInstalledRoutes s.host s'.host := by
  rw [ip_unblocked_keeps_now h]
  exact SameInstalledRoutes.refl _

theorem ip_lower_progress_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : SameInstalledRoutes s.host s'.host := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; exact SameInstalledRoutes.refl _
  · cases Library.ok_inj h; exact SameInstalledRoutes.refl _

theorem ip_deferred_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : (ipTakes R MB).LayerInst.deferred s now = ok s') : SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred (ipMem R MB) s now = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at h
  pop h
  split at h <;> (cases Library.ok_inj h; exact SameInstalledRoutes.refl _)

theorem ip_deferred_for_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s') : SameInstalledRoutes s.host s'.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨s1, hdef, h⟩ := Library.bind_ok_inv h
  have h1 : s1.host = s.host := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at hdef
    pop hdef; split at hdef <;> (cases Library.ok_inj hdef; rfl)
  obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
  cases o <;> (cases Library.ok_inj h; rw [h1]; exact SameInstalledRoutes.refl _)

theorem ip_set_acquiring4_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (h : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s') : SameInstalledRoutes s.host s'.host := by
  unfold Ip.set_acquiring4 at h
  cases enabled <;> (cases Library.ok_inj h; exact SameInstalledRoutes.refl _)

theorem ip_emit_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, _⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop2 h
  cases (Library.ok_pair_inj h).1
  have hr := host_tick_keeps_installed_routes htick
  exact hr

theorem ip_unsent_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipTakes R MB).LayerInst.unsent s now why = ok s') : SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h
  cases Library.ok_inj h
  exact SameInstalledRoutes.refl _

theorem ip_want_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : (ipTakes R MB).LayerInst.want s now rq = ok s') : SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem R MB) s now rq = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at h
  pop h; pop h; pop h
  split at h
  · pop h
    cases hsrc : rq.source with
    | V4 _ =>
      rw [hsrc] at h
      cases hdst : rq.destination with
      | V4 _ =>
        rw [hdst] at h; pop h; pop h; pop h
        obtain ⟨⟨config, _, _⟩, chosen, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have kept : config = s.host.config := by
          split at chosen
          · cases Library.ok_inj chosen; rfl
          · pop chosen
            obtain ⟨⟨_, _⟩, inner, chosen⟩ := Library.bind_ok_inv chosen
            simp only [Std.uncurry_apply_pair] at chosen
            pop chosen
            cases Library.ok_inj chosen
            split at inner
            · split at inner
              · iterate 6 pop inner
                cases Library.ok_inj inner; rfl
              · cases Library.ok_inj inner; rfl
            · cases Library.ok_inj inner; rfl
        subst kept
        split at h
        · cases Library.ok_inj h; exact SameInstalledRoutes.refl _
        · pop h; split at h
          · pop h; cases Library.ok_inj h; exact SameInstalledRoutes.refl _
          · cases Library.ok_inj h; exact SameInstalledRoutes.refl _
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; exact SameInstalledRoutes.refl _
        · cases Library.ok_inj h; exact SameInstalledRoutes.refl _
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; exact SameInstalledRoutes.refl _
      · cases Library.ok_inj h; exact SameInstalledRoutes.refl _
  · cases Library.ok_inj h; exact SameInstalledRoutes.refl _

theorem ip_wrap_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) :
    SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  pop h; pop h
  obtain ⟨⟨config, _⟩, chosen, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have kept : config = s.host.config := by split at chosen <;> (cases Library.ok_inj chosen; rfl)
  subst kept
  cases hsrc : rq.source with
  | V4 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V6 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact SameInstalledRoutes.refl _
    | V4 _ =>
      rw [hdst] at h; pop h; pop h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameInstalledRoutes s.host h1 := by
        split at hh1
        · unfold Host.cache_hop4 at hh1
          pop2 hh1; pop hh1; pop hh1
          split at hh1
          · pop hh1; cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
          · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
        · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
      obtain ⟨df, -, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set => pop2 h; cases (Library.ok_pair_inj h).1; exact h1Same
      | Clear =>
        pop h
        obtain ⟨⟨oid, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases oid with
        | none =>
          pop h; split at h
          · cases (Library.ok_pair_inj h).1; exact h1Same
          · pop h; cases (Library.ok_pair_inj h).1; exact h1Same
        | some _ => pop2 h; cases (Library.ok_pair_inj h).1; exact h1Same
  | V6 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V4 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; exact SameInstalledRoutes.refl _
    | V6 _ =>
      rw [hdst] at h
      obtain ⟨h1, hh1, h⟩ := Library.bind_ok_inv h
      have h1Same : SameInstalledRoutes s.host h1 := by
        split at hh1
        · have hr := host_set_now_keeps_installed_routes hh1; exact hr
        · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
      obtain ⟨⟨h2, _⟩, hw6, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold wrap6 at hw6
      pop hw6; pop hw6; pop hw6; pop2 hw6
      cases (Library.ok_pair_inj hw6).1
      exact h1Same

theorem ip_prepare_keeps_installed_routes {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) :
    SameInstalledRoutes s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = ok (o, s') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  pop h; pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have h0Same : SameInstalledRoutes s.host h0 := by
    split at hh0
    · have hr := host_set_now_keeps_installed_routes hh0; exact hr
    · cases Library.ok_inj hh0; exact SameInstalledRoutes.refl _
  obtain ⟨tup, htup, h⟩ := Library.bind_ok_inv h
  have htupSame : SameInstalledRoutes s.host (unpackHostRoutes tup) := by
    split at htup
    · split at htup
      · obtain ⟨⟨_, _⟩, htick, htup⟩ := Library.bind_ok_inv htup
        simp only [Std.uncurry_apply_pair] at htup
        cases Library.ok_inj htup
        have hr := host_tick_keeps_installed_routes htick
        exact h0Same.trans hr
      · split at htup
        · obtain ⟨⟨_, _⟩, htick, htup⟩ := Library.bind_ok_inv htup
          simp only [Std.uncurry_apply_pair] at htup
          cases Library.ok_inj htup
          have hr := host_tick_keeps_installed_routes htick
          exact h0Same.trans hr
        · cases Library.ok_inj htup; exact h0Same
    · cases Library.ok_inj htup; exact h0Same
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have h1Same : SameInstalledRoutes s.host h1 := by
    cases tup
    have hr := host_path_mtu_clock_keeps_installed_routes hpmtu
    exact htupSame.trans hr
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have h2Same : SameInstalledRoutes s.host h2 := by
    split at hsettle
    · have hr := host_settle_owed_keeps_installed_routes hsettle
      exact h1Same.trans hr
    · cases Library.ok_inj hsettle; exact h1Same
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1Same : SameInstalledRoutes s.host s1.host := by
    split at hexp
    · pop hexp; pop hexp
      split at hexp
      · have hr := ip_expire_keeps_installed_routes hexp
        exact h2Same.trans hr
      · cases Library.ok_inj hexp; exact h2Same
    · cases Library.ok_inj hexp; exact h2Same
  obtain ⟨front, -, h⟩ := Library.bind_ok_inv h
  cases front with
  | none => cases (Library.ok_pair_inj h).2; exact hs1Same
  | some _ =>
    pop h
    cases hret : s1.retry with
    | none =>
      rw [hret] at h; dsimp only at h
      split at h <;> (cases (Library.ok_pair_inj h).2; exact hs1Same)
    | some p5 =>
      rw [hret] at h
      rcases p5 with ⟨_, retry⟩
      dsimp only at h
      pop h
      split at h
      · cases retry with
        | At _ =>
          dsimp only at h
          split at h
          · obtain ⟨_, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact hs1Same.trans (ip_unblocked_keeps_installed_routes hunb)
          · cases (Library.ok_pair_inj h).2; exact hs1Same
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1Same
      · obtain ⟨_, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact hs1Same.trans (ip_unblocked_keeps_installed_routes hunb)

theorem ip_path_too_big_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : Ip.path_too_big (ipMem R MB) ip now t = ok ip') :
    SameInstalledRoutes ip.host ip'.host := by
  unfold Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  have h1Same := host_tick_keeps_installed_routes htick
  cases hdest : t.destination with
  | V4 _ =>
    simp only [hdest] at hp
    pop hp
    obtain ⟨_, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    exact h1Same.trans (paths_only_keeps_installed_routes (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp)
  | V6 _ =>
    simp only [hdest] at hp
    pop hp
    split at hp
    · pop hp
      obtain ⟨_, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      exact h1Same.trans (paths_only_keeps_installed_routes (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb)
    · cases Library.ok_inj hp; exact h1Same

theorem ip_refused_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (hr : (ipTakes R MB).refused ip now why = ok ip') :
    SameInstalledRoutes ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact SameInstalledRoutes.refl _
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have h1Same := host_tick_keeps_installed_routes htick
    pop hr; pop hr
    split at hr
    · obtain ⟨_, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.trans (owed_only_keeps_installed_routes (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)
    · obtain ⟨_, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      exact h1Same.trans (owed_only_keeps_installed_routes (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href)

theorem ip_release_keeps_installed_routes {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refused : Option (Option Refused)}
    (hr : (ipTakes R MB).HoldsInst.release ip now refused = ok ip') :
    SameInstalledRoutes ip.host ip'.host := by
  dsimp only [ipTakes] at hr
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  pop hr
  cases Library.ok_inj hr
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        have h2Same := host_tick_keeps_installed_routes htick
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          exact h2Same.trans (owed_only_keeps_installed_routes (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
        | V6 =>
          simp only [hver] at hh1
          exact h2Same.trans (owed_only_keeps_installed_routes (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1)
  · cases Library.ok_inj hh1; exact SameInstalledRoutes.refl _

end LayerOpsInstalledRoutes

#print axioms SameInstalledRoutes.liveRoutes4_eq
#print axioms SameInstalledRoutes.liveRoutes6_eq
#print axioms ip_apply6_keeps_installed_routes
#print axioms ip_expire_keeps_installed_routes
#print axioms ip_unblocked_keeps_installed_routes
#print axioms ip_lower_progress_keeps_installed_routes
#print axioms ip_deferred_keeps_installed_routes
#print axioms ip_deferred_for_keeps_installed_routes
#print axioms ip_set_acquiring4_keeps_installed_routes
#print axioms ip_emit_keeps_installed_routes
#print axioms ip_unsent_keeps_installed_routes
#print axioms ip_want_keeps_installed_routes
#print axioms ip_wrap_keeps_installed_routes
#print axioms ip_prepare_keeps_installed_routes
#print axioms ip_path_too_big_keeps_installed_routes
#print axioms ip_refused_keeps_installed_routes
#print axioms ip_release_keeps_installed_routes

end StackGlue.Poll
