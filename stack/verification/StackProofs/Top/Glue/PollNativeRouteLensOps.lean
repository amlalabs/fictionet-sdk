import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import IpLayer.Lemmas.NativeApply6Owed

/-! # Host and IP operations that keep both static route counts

`SameRouteLens` for the clock, settling, link parameter, recheck, `Ip.apply6`
and expiry operations, from the native runs alone. -/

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
  pop hs; pop hs; pop2 hs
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

/-- A pass of either family over the owed messages keeps both static route counts. -/
theorem native_revalidate_owed_keeps_route_lens {R MB : Usize} {before after : Stack R MB}
    {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed (ipMem R MB) before.ip.host now family = ok after.ip.host) :
    SameRouteLens before.ip.host after.ip.host := by
  rw [native_revalidate_owed_host_frame run]
  exact ⟨rfl, rfl⟩

/-- The address table, gateway, lookup cache, owed ring and change counter are
all that `Ip.apply6` writes. -/
theorem ip_apply6_keeps_route_lens {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : SameRouteLens ip.host ip'.host := by
  rw [IpLayerDropTo.native_apply6_field_frame (ipMem R MB) now ha]
  exact ⟨rfl, rfl⟩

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

#print axioms native_revalidate_owed_keeps_route_lens
#print axioms ip_apply6_keeps_route_lens
#print axioms ip_expire_keeps_route_lens
#print axioms ip_expire_key_keeps_route_lens

end StackGlue.Poll
