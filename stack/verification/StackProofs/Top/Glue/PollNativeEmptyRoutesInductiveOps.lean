import StackProofs.Top.Glue.PollConfiguredPublicApplicationsCore
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollInitialIface
import FictionetStack.Groups.iface_InterfaceOf_configure

/-! # Native empty-route state predicates and non-arrival IP operation leaves

Establishes:
1. Equivalence between `IpNativeEmptyRoutes` and `(routes4_len = 0#usize ∧ routes6_len = 0#usize)`.
2. Base cases from `InterfaceOf.new` for both context routing (`EmptyContextRoutes`)
   and IP state (`IpNativeEmptyRoutes`).
3. Empty-route preservation across `Stack.configure` and `InterfaceOf.configure`
   (both completed `true` commits with empty static routes and no-op `false` returns).
4. Unconditional native route-length preservation (`SameRouteLens`) across every
   non-arrival poll-time IP operation (`Host.tick`, `Host.set_now`, `Host.path_mtu_clock`,
   `Host.settle_owed`, `Host.link_parameters`, `Ip.apply6`, `Ip.expire`, `Ip.expire_key`,
   `Ip.prepare`, `Ip.emit`, `Ip.wrap`, `Ip.unsent`, `Ip.want`, `Ip.deferred`, `Ip.unblocked`,
   `Ip.lower_progress`, `Ip.set_acquiring4`, `Ip.path_too_big`, `Ip.refused`, and `Ip.release`). -/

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

section EmptyRoutePredicates

/-- Both static route tables carried in a `Routing` table are empty. -/
def EmptyRouting (routing : Routing) : Prop :=
  routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize

/-- An interface context carries only empty static IPv4 and IPv6 route tables. -/
def EmptyContextRoutes (cx : iface.context.Context) : Prop :=
  EmptyRouting cx.addressing.routing

/-- Two IP hosts have identical live IPv4 and IPv6 static route counts. -/
def SameRouteLens {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.routes4_len = h.routes4_len ∧ h'.routes6_len = h.routes6_len

theorem SameRouteLens.refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    SameRouteLens h h :=
  ⟨rfl, rfl⟩

theorem SameRouteLens.trans {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h₁ h₂ h₃ : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h12 : SameRouteLens h₁ h₂) (h23 : SameRouteLens h₂ h₃) :
    SameRouteLens h₁ h₃ :=
  ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

/-- An empty `liveRoutes6` slice implies `routes6_len = 0#usize` because the
backed IPv6 route table has fixed capacity 8. -/
theorem routes6_len_eq_zero_of_liveRoutes6_nil {R MB : Usize}
    {s : StackDriven.IpState R MB} (hEmpty : liveRoutes6 s = []) :
    s.host.routes6_len = 0#usize := by
  have hLen : s.host.routes6.val.length = 8 := s.host.routes6.property
  have hTake : (s.host.routes6.val.take s.host.routes6_len.val).length = 0 := by
    rw [← liveRoutes6, hEmpty]
    rfl
  rw [List.length_take, hLen] at hTake
  have hZero : s.host.routes6_len.val = 0 := by omega
  exact UScalar.eq_of_val_eq hZero

/-- Exact equivalence between `IpNativeEmptyRoutes` and zero route counts. -/
theorem ipNativeEmptyRoutes_iff_lens_zero {R MB : Usize}
    {s : StackDriven.IpState R MB} :
    IpNativeEmptyRoutes s ↔ s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize := by
  constructor
  · intro h
    exact ⟨routes4_len_eq_zero_of_liveRoutes4_nil h.1, routes6_len_eq_zero_of_liveRoutes6_nil h.2⟩
  · rintro ⟨h4, h6⟩
    exact ⟨by simp [liveRoutes4, h4], by simp [liveRoutes6, h6]⟩

/-- Any native IP operation preserving `routes4_len` and `routes6_len` preserves
`IpNativeEmptyRoutes`. -/
theorem IpNativeEmptyRoutes.of_sameRouteLens {R MB : Usize}
    {s s' : StackDriven.IpState R MB}
    (hEmpty : IpNativeEmptyRoutes s) (hSame : SameRouteLens s.host s'.host) :
    IpNativeEmptyRoutes s' := by
  obtain ⟨h4, h6⟩ := ipNativeEmptyRoutes_iff_lens_zero.1 hEmpty
  exact ipNativeEmptyRoutes_iff_lens_zero.2 ⟨hSame.1.trans h4, hSame.2.trans h6⟩

/-- `InterfaceOf.new` starts with empty context routing (`Addressing.NONE`). -/
theorem emptyContextRoutes_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    EmptyContextRoutes s.cx := by
  have hAddr := (iface_new_initial_facts driver address linkSources ports dev dev' now s ifaceNew).addressingNone
  unfold EmptyContextRoutes EmptyRouting
  rw [hAddr]
  simp [iface.Addressing.NONE, Routing.NONE]

/-- `InterfaceOf.new` starts with empty IPv4 and IPv6 static route tables on `s.stack.ip`. -/
theorem ipNativeEmptyRoutes_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    IpNativeEmptyRoutes s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, _, _, atStart⟩ := ipStart
  have hInit := ipNativeEvolvedRuns_nil_inv atStart.runsInit
  have hR4 : liveRoutes4 s.stack.ip = [] := by
    rw [atStart.inv.routes4Take, ← atStart.routes4Eq, hInit.2.2.1]
  have hR6 : liveRoutes6 s.stack.ip = [] := by
    rw [atStart.inv.routes6Take, ← atStart.routes6Eq, hInit.2.2.2.1]
  exact ⟨hR4, hR6⟩

/-- A rejected `Stack.configure` (`applied = false`) leaves the stack unchanged. -/
theorem stack_configure_false_eq {R MB : Usize}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    (h : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (false, out)) :
    out = before := by
  unfold Stack.configure at h
  pop h; pop h; pop h; pop h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    pop h; pop h; pop h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    pop h; pop h; pop h; pop h; pop h; pop h
    have hp := Library.ok_pair_inj h
    cases hp.1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact (Library.ok_pair_inj h).2.symm

/-- A rejected `InterfaceOf.configure` (`applied = false`) leaves the interface unchanged. -/
theorem iface_configure_false_eq {R MB : Usize}
    {before after : iface.InterfaceOf R MB} {addressing : iface.Addressing}
    (h : iface.InterfaceOf.configure before addressing = ok (false, after)) :
    after = before := by
  unfold iface.InterfaceOf.configure at h
  obtain ⟨⟨applied, s⟩, hCfg, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases applied with
  | true =>
    simp only [↓reduceIte] at h
    cases (Library.ok_pair_inj h).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hEq := (Library.ok_pair_inj h).2.symm
    have hSt := stack_configure_false_eq hCfg
    rw [hEq, hSt]

/-- A completed `Stack.configure = ok (true, out)` with empty static routes produces
an IP state with empty static routes. -/
theorem stack_configure_true_empty_routes {R MB : Usize}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (ipMem R MB) before.ip.host.icmp frames)
    (hEmpty : EmptyRouting routing)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    IpNativeEmptyRoutes out.ip := by
  obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed returned
  have h4 : out.ip.host.routes4_len.val = 0 := by
    rw [post.routes4LenEq, hEmpty.1]
    simp
  have h6 : out.ip.host.routes6_len.val = 0 := by
    rw [post.routes6LenEq, hEmpty.2]
    simp
  exact ipNativeEmptyRoutes_iff_lens_zero.2 ⟨UScalar.eq_of_val_eq h4, UScalar.eq_of_val_eq h6⟩

end EmptyRoutePredicates

section NativeRouteLensPreservation

theorem owed_only_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : SameRouteLens h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.routes4_len) hf, congrArg (·.routes6_len) hf⟩

theorem paths_only_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : SameRouteLens h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.routes4_len) hf, congrArg (·.routes6_len) hf⟩

theorem host_tick_keeps_route_lens {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (ht : Host.tick mem h now = ok (t, h')) : SameRouteLens h h' := by
  unfold Host.tick at ht
  pop ht
  split at ht <;> (cases (Library.ok_pair_inj ht).2; exact SameRouteLens.refl h)

theorem host_set_now_keeps_route_lens {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.set_now mem h now = ok h') : SameRouteLens h h' := by
  unfold Host.set_now at hs
  pop hs; pop2 hs
  split at hs <;> (cases Library.ok_inj hs; exact SameRouteLens.refl h)

theorem host_path_mtu_clock_keeps_route_lens {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hp : Host.path_mtu_clock mem h now = ok h') : SameRouteLens h h' := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hp
  split at hp
  · obtain ⟨⟨_, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
    simp only [Std.uncurry_apply_pair] at hp
    cases Library.ok_inj hp
    exact host_tick_keeps_route_lens htick
  · cases Library.ok_inj hp
    exact SameRouteLens.refl h

theorem host_settle_owed_keeps_route_lens {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.settle_owed mem h now = ok h') : SameRouteLens h h' := by
  unfold Host.settle_owed at hs
  pop2 hs; pop hs; pop hs; pop hs; pop2 hs
  split at hs
  · obtain ⟨⟨_, h1⟩, htick, hs⟩ := Library.bind_ok_inv hs
    simp only [Std.uncurry_apply_pair] at hs
    cases Library.ok_inj hs
    have hT := host_tick_keeps_route_lens htick
    exact ⟨hT.1, hT.2⟩
  · cases Library.ok_inj hs
    exact SameRouteLens.refl h

theorem host_link_parameters_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {params : fictionet_interface_packets.LinkParameters}
    (hp : Host.link_parameters (ipMem R MB) h params = ok h') : SameRouteLens h h' := by
  unfold Host.link_parameters at hp
  pop hp
  split at hp
  · iterate 3 pop hp
    pop2 hp
    cases Library.ok_inj hp
    exact SameRouteLens.refl h
  · cases Library.ok_inj hp
    exact SameRouteLens.refl h

private theorem host_add6_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : Cidr6} {b : Bool}
    (ha : Host.add6 (ipMem R MB) h cidr = ok (b, h')) : SameRouteLens h h' := by
  rw [IpEffect.add6_eq] at ha
  pop ha
  split at ha
  · pop2 ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact SameRouteLens.refl h
    · pop ha; pop ha; cases (Library.ok_pair_inj ha).2; exact SameRouteLens.refl h
  · cases (Library.ok_pair_inj ha).2; exact SameRouteLens.refl h

private theorem host_hold6_loop_keeps_route_lens {R MB : Usize}
    {h : StackIpHost R MB} {dep : Bool} {at_ : Usize} {res}
    (hl : Host.hold6_loop (ipMem R MB) h dep at_ = ok res) :
    res.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes4_len ∧
    res.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6_len := by
  revert h at_ res hl
  apply Host.hold6_loop.fixpoint_induct
    (motive := fun f => ∀ h at_ res, f h at_ = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes4_len ∧
      res.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.routes6_len)
  · exact Loop.answers_admissible2 _
  · intro f ih h at_ res hl
    dsimp only at hl
    split at hl
    · pop hl; pop hl
      obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
      have hSame : SameRouteLens h h1 := by
        split at hh1
        · pop hh1
          obtain ⟨⟨_, h2⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
          cases Library.ok_inj hh1
          exact host_add6_keeps_route_lens hadd
        · cases Library.ok_inj hh1; exact SameRouteLens.refl h
      obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨r4, r6⟩ := ih h1 at1 res hl
      exact ⟨r4.trans hSame.1, r6.trans hSame.2⟩
    · cases Library.ok_inj hl; exact ⟨rfl, rfl⟩

private theorem host_hold6_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {dep : Bool}
    (hh : Host.hold6 (ipMem R MB) h dep = ok h') : SameRouteLens h h' := by
  unfold Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  cases Library.ok_inj hh
  exact host_hold6_loop_keeps_route_lens hloop

private theorem host_revalidate_owed6_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    (hr : Host.revalidate_owed6 (ipMem R MB) h now = ok h') : SameRouteLens h h' := by
  unfold Host.revalidate_owed6 at hr
  pop hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  exact SameRouteLens.refl h

theorem ip_apply6_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : SameRouteLens ip.host ip'.host := by
  unfold Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  pop ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  pop ha
  cases Library.ok_inj ha
  have h12 : SameRouteLens ip.host h2 :=
    (host_hold6_keeps_route_lens hh1).trans (host_hold6_keeps_route_lens hh2)
  split at hh3
  · have hR := host_revalidate_owed6_keeps_route_lens hh3
    exact ⟨hR.1.trans h12.1, hR.2.trans h12.2⟩
  · cases Library.ok_inj hh3; exact ⟨h12.1, h12.2⟩

theorem v4_timed_out_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameRouteLens h h' := by
  have hEq : v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_route_lens hEq ht

theorem v6_timed_out_keeps_route_lens {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameRouteLens h h' := by
  have hEq : v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_route_lens hEq ht

theorem ip_end_slot_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize} {now : U64}
    (he : Ip.end_slot (ipMem R MB) ip at_ now = ok ip') : SameRouteLens ip.host ip'.host := by
  unfold Ip.end_slot at he
  pop he
  obtain ⟨slot, -, he⟩ := Library.bind_ok_inv he
  pop he
  obtain ⟨h1, hh1, he⟩ := Library.bind_ok_inv he
  pop he
  cases Library.ok_inj he
  split at hh1
  · cases hver : slot.key.version with
    | V4 =>
      simp only [hver] at hh1
      have hT := v4_timed_out_keeps_route_lens hh1
      exact ⟨hT.1, hT.2⟩
    | V6 =>
      simp only [hver] at hh1
      have hT := v6_timed_out_keeps_route_lens hh1
      exact ⟨hT.1, hT.2⟩
  · cases Library.ok_inj hh1; exact SameRouteLens.refl _

theorem ip_expire_key_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {key : reasm.Key} {now : U64}
    (he : Ip.expire_key (ipMem R MB) ip key now = ok ip') : SameRouteLens ip.host ip'.host := by
  unfold Ip.expire_key at he
  pop he
  split at he
  · obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
    cases b with
    | false => cases Library.ok_inj he; exact SameRouteLens.refl _
    | true => exact ip_end_slot_keeps_route_lens he
  · cases Library.ok_inj he; exact SameRouteLens.refl _

theorem ip_expire_keeps_route_lens {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : Ip.expire (ipMem R MB) s now = ok s') : SameRouteLens s.host s'.host := by
  have hLoop : ∀ (n1 : U64) (ip : StackEffect.StackIp R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) ip n1 at_ = ok res → SameRouteLens ip.host res.1 := by
    intro n1
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res → SameRouteLens ip.host res.1)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res hrun
      dsimp only at hrun
      split at hrun
      · pop hrun
        obtain ⟨ip1, hend, hrun⟩ := Library.bind_ok_inv hrun
        pop hrun
        have hStep : SameRouteLens ip.host ip1.host := by
          split at hend
          · exact ip_end_slot_keeps_route_lens hend
          · cases Library.ok_inj hend; exact SameRouteLens.refl _
        exact hStep.trans (ih ip1 _ res hrun)
      · cases Library.ok_inj hrun; exact SameRouteLens.refl _
  unfold Ip.expire at h
  obtain ⟨n1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, hrun, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases Library.ok_inj h
  exact hLoop n1 s 0#usize _ hrun


end NativeRouteLensPreservation

#print axioms routes6_len_eq_zero_of_liveRoutes6_nil
#print axioms ipNativeEmptyRoutes_iff_lens_zero
#print axioms emptyContextRoutes_of_iface_new
#print axioms ipNativeEmptyRoutes_of_iface_new
#print axioms stack_configure_false_eq
#print axioms iface_configure_false_eq
#print axioms stack_configure_true_empty_routes
#print axioms ip_apply6_keeps_route_lens
#print axioms ip_expire_keeps_route_lens
#print axioms ip_expire_key_keeps_route_lens

end StackGlue.Poll
