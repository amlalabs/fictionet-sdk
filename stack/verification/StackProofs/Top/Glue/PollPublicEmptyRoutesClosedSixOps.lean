import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit

/-! # Inductive IPv6 table fit (`SixFitBounds`) and non-arrival IP operation leaves

Establishes:
1. Addressing fit predicates (`SixFitAddressing`, `EmptySixFitAddressing`,
   `EmptySixFitContext`) capturing `n6 ≤ 4` and the RFC 8200 `1280`-byte floor
   whenever any IPv6 address is configured.
2. Exact constructor readbacks from `InterfaceOf.new` for `six.len = 0#usize`,
   `address_limits.2 = 4#usize`, `SixFitBounds s.stack.ip`, and `EmptySixFitContext s.cx`.
3. `SixFitBounds` and `4 ≤ address_limits.2` preservation across completed
   `Stack.configure = ok (true, out)` under `SixFitAddressing`.
4. Unconditional `SameSixFit` preservation (`six.len`, `address_limits`, and
   `config.mtu`) across every non-arrival poll-time IP operation (`Host.tick`,
   `Host.set_now`, `Host.path_mtu_clock`, `Host.settle_owed`, `Host.link_parameters`,
   `Ip.apply6`, `Ip.expire`, `Ip.expire_key`, `Ip.prepare`, `Ip.emit`, `Ip.wrap`,
   `Ip.unsent`, `Ip.want`, `Ip.deferred`, `Ip.unblocked`, `Ip.lower_progress`,
   `Ip.set_acquiring4`, `Ip.path_too_big`, `Ip.refused`, and `Ip.release`). -/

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

section SixFitPredicates

/-- Configured IPv6 address count fits the 4-slot native IPv6 address table and
respects the RFC 8200 1280-byte link MTU floor whenever any IPv6 address is present. -/
def SixFitAddressing (deviceMtu : U32) (addressing : iface.Addressing) : Prop :=
  addressing.n6.val ≤ 4 ∧ (addressing.n6.val ≠ 0 → 1280 ≤ deviceMtu.val)

/-- Both static route tables are empty and configured IPv6 addresses fit the table. -/
def EmptySixFitAddressing (deviceMtu : U32) (addressing : iface.Addressing) : Prop :=
  EmptyRouting addressing.routing ∧ SixFitAddressing deviceMtu addressing

/-- An interface context carries empty static routes and table-fitting IPv6 addresses. -/
def EmptySixFitContext (cx : iface.context.Context) : Prop :=
  EmptySixFitAddressing cx.device_ip_mtu cx.addressing

/-- Any addressing with zero IPv6 addresses (`n6 = 0`) satisfies `SixFitAddressing`
at every device MTU. -/
theorem sixFitAddressing_of_n6_zero {deviceMtu : U32} {addressing : iface.Addressing}
    (hZero : addressing.n6 = 0#usize) :
    SixFitAddressing deviceMtu addressing :=
  ⟨by rw [hZero]; decide, fun hne => absurd (by rw [hZero]; rfl) hne⟩

/-- Whenever `1280 ≤ deviceMtu`, `n6 ≤ 4` alone establishes `SixFitAddressing`. -/
theorem sixFitAddressing_of_ge_1280 {deviceMtu : U32} {addressing : iface.Addressing}
    (h1280 : 1280 ≤ deviceMtu.val) (hLe4 : addressing.n6.val ≤ 4) :
    SixFitAddressing deviceMtu addressing :=
  ⟨hLe4, fun _ => h1280⟩

/-- Two IP hosts have identical configured IPv6 count, address limits, and link MTU. -/
def SameSixFit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.six.len = h.six.len ∧ h'.address_limits = h.address_limits ∧ h'.config.mtu = h.config.mtu

theorem SameSixFit.refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    SameSixFit h h :=
  ⟨rfl, rfl, rfl⟩

theorem SameSixFit.trans {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h₁ h₂ h₃ : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h12 : SameSixFit h₁ h₂) (h23 : SameSixFit h₂ h₃) :
    SameSixFit h₁ h₃ :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

theorem SixFitBounds.of_sameSixFit {R MB : Usize}
    {s s' : StackDriven.IpState R MB}
    (hFit : SixFitBounds s) (hSame : SameSixFit s.host s'.host) :
    SixFitBounds s' where
  limit := by rw [hSame.1, hSame.2.1]; exact hFit.limit
  arena := by rw [hSame.1]; exact hFit.arena
  mtu := fun hne => by
    rw [hSame.2.2]
    exact hFit.mtu (by rw [← hSame.1]; exact hne)

/-- `InterfaceOf.new` starts with `EmptySixFitContext` (`Addressing.NONE` has
empty static routes and `n6 = 0`). -/
theorem emptySixFitContext_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    EmptySixFitContext s.cx := by
  have hAddr := (iface_new_initial_facts driver address linkSources ports dev dev' now s ifaceNew).addressingNone
  refine ⟨emptyContextRoutes_of_iface_new ifaceNew, ?_⟩
  apply sixFitAddressing_of_n6_zero
  rw [hAddr]
  simp [iface.Addressing.NONE]

/-- `InterfaceOf.new` initializes `s.stack.ip.host.six.len = 0#usize` and
`s.stack.ip.host.address_limits.2 = 4#usize`, establishing `SixFitBounds`
unconditionally across the entire native `68..65535` MTU range. -/
theorem sixFit_initial_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    s.stack.ip.host.six.len = 0#usize ∧
    s.stack.ip.host.address_limits.2 = 4#usize ∧
    SixFitBounds s.stack.ip := by
  have f := iface_new_initial_facts driver address linkSources ports dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, _, _, limits, ip0, ipCfg, _, _, _, _, _, _, _, _, hLimCfg, _, hIpNew, hIpCfg, hIpEq, _, _⟩ :=
    f.readback
  have hLim6 : limits.addresses6 = 4#usize := by
    unfold StackDifftest.configuredIpLimits at hLimCfg
    pop hLimCfg; pop hLimCfg
    unfold fictionet_layer_ip.memory.Limits.new at hLimCfg
    cases Library.ok_inj hLimCfg
    unfold fictionet_layer_ip.ADDRESSES
    rfl
  obtain ⟨wC, rC⟩ := (IpEffect.configured_effect (ipMem R MB) ip0 ipCfg).mp hIpCfg
  have hNewRun := IpEffect.ip_new_to_run (ipMem R MB) _ limits (StackEffect.stackIpArenas R MB) (some ip0) hIpNew
  cases hNewRun with
  | @created layout _ _ _ _ _ hLayout _ _ hHostNew _ hHostEq _ _ _ _ =>
    have hLay6 : layout.addresses6 = limits.addresses6 := by
      unfold fictionet_layer_ip.memory.layout at hLayout
      pop hLayout; pop hLayout; pop hLayout; pop hLayout; pop hLayout; pop hLayout
      cases Library.ok_inj hLayout
      rfl
    obtain ⟨_, rH⟩ := (IpEffect.host_new_effect _ _ _ _ _ _ _ _ _).mp hHostNew
    have hSixZero : s.stack.ip.host.six.len = 0#usize := by
      rw [hIpEq]; dsimp only
      rw [rC.outEq]; dsimp only [IpEffect.clearedHost]
      rw [hHostEq]; dsimp only
      rw [rH.outEq]; unfold IpEffect.hostNewState NO_CONFIGURED6; rfl
    have hAddrLim : s.stack.ip.host.address_limits.2 = 4#usize := by
      rw [hIpEq]; dsimp only
      rw [rC.outEq]; dsimp only [IpEffect.clearedHost]
      rw [hHostEq]; dsimp only
      rw [hLay6, hLim6]
    exact ⟨hSixZero, hAddrLim, sixFitBounds_of_six_len_zero hSixZero⟩

/-- A completed `Stack.configure = ok (true, out)` preserves `4 ≤ address_limits.2`
and establishes `SixFitBounds out.ip` whenever `addrs6Len ≤ 4` and any nonzero
`addrs6Len` runs on a `1280 ≤ mtu` interface. -/
theorem stack_configure_true_six_fit {R MB : Usize}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (ipMem R MB) before.ip.host.icmp frames)
    (hLim4 : 4 ≤ before.ip.host.address_limits.2.val)
    (hLe4 : addrs6Len.val ≤ 4)
    (hMtu : addrs6Len.val ≠ 0 → 1280 ≤ before.ip.host.config.mtu.val)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    SixFitBounds out.ip ∧ 4 ≤ out.ip.host.address_limits.2.val := by
  obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed returned
  have hLimOut : 4 ≤ out.ip.host.address_limits.2.val := by
    rw [post.aux.addressLimitsEq]; exact hLim4
  have hSixVal : out.ip.host.six.len.val = addrs6Len.val := by
    rw [post.sixLenEq]; omega
  refine ⟨⟨?_, ?_, ?_⟩, hLimOut⟩
  · omega
  · omega
  · intro hne
    rw [post.aux.mtuEq]
    exact hMtu (by omega)

end SixFitPredicates

section NonArrivalSixFitPreservation

theorem owed_only_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : SameSixFit h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.six.len) hf, congrArg (·.address_limits) hf, congrArg (·.config.mtu) hf⟩

theorem paths_only_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : SameSixFit h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.six.len) hf, congrArg (·.address_limits) hf, congrArg (·.config.mtu) hf⟩

theorem host_tick_keeps_six_fit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (ht : Host.tick mem h now = ok (t, h')) : SameSixFit h h' := by
  unfold Host.tick at ht
  pop ht
  split at ht <;> (cases (Library.ok_pair_inj ht).2; exact SameSixFit.refl h)

theorem host_set_now_keeps_six_fit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.set_now mem h now = ok h') : SameSixFit h h' := by
  unfold Host.set_now at hs
  pop hs; pop2 hs
  split at hs <;> (cases Library.ok_inj hs; exact SameSixFit.refl h)

theorem host_path_mtu_clock_keeps_six_fit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hp : Host.path_mtu_clock mem h now = ok h') : SameSixFit h h' := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hp
  split at hp
  · obtain ⟨⟨_, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
    simp only [Std.uncurry_apply_pair] at hp
    cases Library.ok_inj hp
    exact host_tick_keeps_six_fit htick
  · cases Library.ok_inj hp
    exact SameSixFit.refl h

theorem host_settle_owed_keeps_six_fit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (hs : Host.settle_owed mem h now = ok h') : SameSixFit h h' := by
  unfold Host.settle_owed at hs
  pop2 hs; pop hs; pop hs; pop hs; pop2 hs
  split at hs
  · obtain ⟨⟨_, h1⟩, htick, hs⟩ := Library.bind_ok_inv hs
    simp only [Std.uncurry_apply_pair] at hs
    cases Library.ok_inj hs
    have hT := host_tick_keeps_six_fit htick
    exact ⟨hT.1, hT.2.1, hT.2.2⟩
  · cases Library.ok_inj hs
    exact SameSixFit.refl h

theorem host_link_parameters_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {params : fictionet_interface_packets.LinkParameters}
    (hp : Host.link_parameters (ipMem R MB) h params = ok h') : SameSixFit h h' := by
  unfold Host.link_parameters at hp
  pop hp
  split at hp
  · iterate 3 pop hp
    pop2 hp
    cases Library.ok_inj hp
    exact SameSixFit.refl h
  · cases Library.ok_inj hp
    exact SameSixFit.refl h

private theorem host_add6_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : Cidr6} {b : Bool}
    (ha : Host.add6 (ipMem R MB) h cidr = ok (b, h')) : SameSixFit h h' := by
  rw [IpEffect.add6_eq] at ha
  pop ha
  split at ha
  · pop2 ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact SameSixFit.refl h
    · pop ha; pop ha; cases (Library.ok_pair_inj ha).2; exact SameSixFit.refl h
  · cases (Library.ok_pair_inj ha).2; exact SameSixFit.refl h

private theorem host_hold6_loop_keeps_six_fit {R MB : Usize}
    {h : StackIpHost R MB} {dep : Bool} {at_ : Usize} {res}
    (hl : Host.hold6_loop (ipMem R MB) h dep at_ = ok res) :
    let (c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sixLen, _, _, _, _, _, _, _, addrLim, _) := res
    sixLen = h.six.len ∧ addrLim = h.address_limits ∧ c.mtu = h.config.mtu := by
  revert h at_ res hl
  apply Host.hold6_loop.fixpoint_induct (ipMem R MB) dep
    (motive := fun f => ∀ h at_ res, f h at_ = ok res →
      let (c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sixLen, _, _, _, _, _, _, _, addrLim, _) := res
      sixLen = h.six.len ∧ addrLim = h.address_limits ∧ c.mtu = h.config.mtu)
  · exact Loop.answers_admissible2 _
  · intro f ih h at_ res hl
    dsimp only at hl
    split at hl
    · pop hl; pop hl
      obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
      have hSame : SameSixFit h h1 := by
        split at hh1
        · pop hh1
          obtain ⟨⟨_, h2⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
          cases Library.ok_inj hh1
          exact host_add6_keeps_six_fit hadd
        · cases Library.ok_inj hh1; exact SameSixFit.refl h
      obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
      have hRec := ih h1 at1 res hl
      rcases res with ⟨c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sixLen, _, _, _, _, _, _, _, addrLim, _⟩
      exact ⟨hRec.1.trans hSame.1, hRec.2.1.trans hSame.2.1, hRec.2.2.trans hSame.2.2⟩
    · cases Library.ok_inj hl; exact ⟨rfl, rfl, rfl⟩

private theorem host_hold6_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {dep : Bool}
    (hh : Host.hold6 (ipMem R MB) h dep = ok h') : SameSixFit h h' := by
  unfold Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  have hRec := host_hold6_loop_keeps_six_fit hloop
  rcases res with ⟨c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sixLen, _, _, _, _, _, _, _, addrLim, _⟩
  cases Library.ok_inj hh
  exact hRec

private theorem host_revalidate_owed6_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    (hr : Host.revalidate_owed6 (ipMem R MB) h now = ok h') : SameSixFit h h' := by
  unfold Host.revalidate_owed6 at hr
  pop hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  exact SameSixFit.refl h

theorem ip_apply6_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : SameSixFit ip.host ip'.host := by
  unfold Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  pop ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  pop ha
  cases Library.ok_inj ha
  have h12 : SameSixFit ip.host h2 :=
    (host_hold6_keeps_six_fit hh1).trans (host_hold6_keeps_six_fit hh2)
  split at hh3
  · have hR := host_revalidate_owed6_keeps_six_fit hh3
    exact ⟨hR.1.trans h12.1, hR.2.1.trans h12.2.1, hR.2.2.trans h12.2.2⟩
  · cases Library.ok_inj hh3; exact ⟨h12.1, h12.2.1, h12.2.2⟩

theorem v4_timed_out_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameSixFit h h' := by
  have hEq : v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_six_fit hEq ht

theorem v6_timed_out_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameSixFit h h' := by
  have hEq : v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_six_fit hEq ht

theorem ip_end_slot_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize} {now : U64}
    (he : Ip.end_slot (ipMem R MB) ip at_ now = ok ip') : SameSixFit ip.host ip'.host := by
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
      have hT := v4_timed_out_keeps_six_fit hh1
      exact ⟨hT.1, hT.2.1, hT.2.2⟩
    | V6 =>
      simp only [hver] at hh1
      have hT := v6_timed_out_keeps_six_fit hh1
      exact ⟨hT.1, hT.2.1, hT.2.2⟩
  · cases Library.ok_inj hh1; exact SameSixFit.refl _

theorem ip_expire_key_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {key : reasm.Key} {now : U64}
    (he : Ip.expire_key (ipMem R MB) ip key now = ok ip') : SameSixFit ip.host ip'.host := by
  unfold Ip.expire_key at he
  pop he
  split at he
  · obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
    cases b with
    | false => cases Library.ok_inj he; exact SameSixFit.refl _
    | true => exact ip_end_slot_keeps_six_fit he
  · cases Library.ok_inj he; exact SameSixFit.refl _

theorem ip_expire_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : Ip.expire (ipMem R MB) s now = ok s') : SameSixFit s.host s'.host := by
  have hLoop : ∀ (n1 : U64) (ip : StackEffect.StackIp R MB) (at_ : Usize) res,
      Ip.expire_loop (ipMem R MB) ip n1 at_ = ok res → SameSixFit ip.host res.1 := by
    intro n1
    apply Ip.expire_loop.fixpoint_induct (ipMem R MB) n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res → SameSixFit ip.host res.1)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res hrun
      dsimp only at hrun
      split at hrun
      · pop hrun
        obtain ⟨ip1, hend, hrun⟩ := Library.bind_ok_inv hrun
        pop hrun
        have hStep : SameSixFit ip.host ip1.host := by
          split at hend
          · exact ip_end_slot_keeps_six_fit hend
          · cases Library.ok_inj hend; exact SameSixFit.refl _
        exact hStep.trans (ih ip1 _ res hrun)
      · cases Library.ok_inj hrun; exact SameSixFit.refl _
  unfold Ip.expire at h
  obtain ⟨n1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, hrun, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases Library.ok_inj h
  exact hLoop n1 s 0#usize _ hrun

theorem ip_unblocked_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : SameSixFit s.host s'.host := by
  rw [ip_unblocked_keeps_now h]
  exact SameSixFit.refl _

theorem ip_lower_progress_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : SameSixFit s.host s'.host := by
  unfold ipTakes at h; dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; exact SameSixFit.refl _
  · cases Library.ok_inj h; exact SameSixFit.refl _

theorem ip_deferred_keeps_six_fit {R MB : Usize}
    {s s' : StackEffect.StackIp R MB} {now : U64}
    (h : (ipTakes R MB).LayerInst.deferred s now = ok s') : SameSixFit s.host s'.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred (ipMem R MB) s now = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at h
  pop h
  split at h <;> (cases Library.ok_inj h; exact SameSixFit.refl _)


end NonArrivalSixFitPreservation

end StackGlue.Poll
