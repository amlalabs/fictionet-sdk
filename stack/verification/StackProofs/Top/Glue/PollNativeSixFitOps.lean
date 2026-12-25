import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Lemmas.Expire
import IpLayer.Top.Join.OwedSameLimit4

/-! # Host and IP operations that keep the IPv6 table fit

`SameSixFit` (configured IPv6 count, table limits, link MTU, `programSet` and
the IPv4 error rate limit) for the clock, settling, link parameter, recheck, `Ip.apply6`,
expiry and progress operations, from the native runs alone. `SameSixRoom` is the same
without the IPv4 error rate limit, which a refused IPv4 datagram counts in. -/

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

/-- What the program set of IP and no protocol event writes: the tables of the groups joined, with their lengths
(all that `has_group4` and `has_group6` read), and `any_ip`. -/
def programSet {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (h.groups4, h.groups4_len, h.groups6, h.groups6_len, h.config.any_ip)

/-- How many addresses and how many routes of each family IP has places for. -/
def tableLimits {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (h.address_limits, h.route_limits)

theorem address_limits_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (same : tableLimits h' = tableLimits h) : h'.address_limits = h.address_limits :=
  congrArg Prod.fst same

/-- Two IP hosts have identical configured IPv6 count, table limits, link MTU and `programSet`. -/
def SameSixRoom {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.six.len = h.six.len ∧ tableLimits h' = tableLimits h ∧ h'.config.mtu = h.config.mtu ∧
    programSet h' = programSet h

theorem SameSixRoom.refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    SameSixRoom h h :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem SameSixRoom.trans {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h₁ h₂ h₃ : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h12 : SameSixRoom h₁ h₂) (h23 : SameSixRoom h₂ h₃) :
    SameSixRoom h₁ h₃ :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1, h23.2.2.2.trans h12.2.2.2⟩

/-- Two IP hosts have identical configured IPv6 count, table limits, link MTU,
`programSet` and IPv4 error rate limit. -/
def SameSixFit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.six.len = h.six.len ∧ tableLimits h' = tableLimits h ∧ h'.config.mtu = h.config.mtu ∧
    programSet h' = programSet h ∧ h'.limit4 = h.limit4

theorem SameSixFit.room {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (same : SameSixFit h h') : SameSixRoom h h' :=
  ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1⟩

theorem SameSixFit.limit4_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (same : SameSixFit h h') : h'.limit4 = h.limit4 :=
  same.2.2.2.2

theorem SameSixFit.refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    SameSixFit h h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameSixFit.trans {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h₁ h₂ h₃ : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h12 : SameSixFit h₁ h₂) (h23 : SameSixFit h₂ h₃) :
    SameSixFit h₁ h₃ :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1, h23.2.2.2.1.trans h12.2.2.2.1,
    h23.2.2.2.2.trans h12.2.2.2.2⟩

theorem owed_only_keeps_six_room {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : SameSixRoom h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.six.len) hf, (congrArg tableLimits hf :), congrArg (·.config.mtu) hf,
    (congrArg programSet hf :)⟩

theorem owed_same_limit4_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwedSameLimit4 h r)))
    (hx : x = ok h') : SameSixFit h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.six.len) hf, (congrArg tableLimits hf :), congrArg (·.config.mtu) hf,
    (congrArg programSet hf :), congrArg (·.limit4) hf⟩

theorem paths_only_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : SameSixFit h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.six.len) hf, (congrArg tableLimits hf :), congrArg (·.config.mtu) hf,
    (congrArg programSet hf :), congrArg (·.limit4) hf⟩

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
  pop hs; pop hs; pop2 hs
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

/-- A pass of either family over the owed messages keeps the configured IPv6 count,
the table limits, the link MTU and the IPv4 error rate limit. -/
theorem native_revalidate_owed_keeps_six_fit {R MB : Usize} {before after : Stack R MB}
    {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed (ipMem R MB) before.ip.host now family = ok after.ip.host) :
    SameSixFit before.ip.host after.ip.host := by
  rw [native_revalidate_owed_host_frame run]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The address table, gateway, lookup cache, owed ring and change counter are
all that `Ip.apply6` writes. -/
theorem ip_apply6_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : SameSixFit ip.host ip'.host := by
  rw [IpLayerDropTo.native_apply6_field_frame (ipMem R MB) now ha]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem v4_timed_out_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameSixFit h h' := by
  have hEq : v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwedSameLimit4 h r)) := by
    unfold v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_same_limit4 _ _ _ _ _)
  exact owed_same_limit4_keeps_six_fit hEq ht

theorem v6_timed_out_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : SameSixFit h h' := by
  have hEq : v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwedSameLimit4 h r)) := by
    unfold v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_same_limit4 _ _ _ _ _ _)
  exact owed_same_limit4_keeps_six_fit hEq ht

theorem ip_end_slot_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize} {now : U64}
    (he : Ip.end_slot (ipMem R MB) ip at_ now = ok ip') : SameSixFit ip.host ip'.host := by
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
      have hT := v4_timed_out_keeps_six_fit hh1
      exact ⟨hT.1, hT.2.1, hT.2.2⟩
    | V6 =>
      simp only [hver] at hh1
      have hT := v6_timed_out_keeps_six_fit hh1
      exact ⟨hT.1, hT.2.1, hT.2.2⟩
  · cases Library.ok_inj hh1; exact SameSixFit.refl _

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

theorem ip_expire_key_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {key : reasm.Key} {now : U64}
    (he : Ip.expire_key (ipMem R MB) ip key now = ok ip') : SameSixFit ip.host ip'.host := by
  rcases ip_expire_key_cases he with he | rfl | ⟨_, he⟩
  · exact ip_expire_keeps_six_fit he
  · exact .refl _
  · exact ip_end_slot_keeps_six_fit he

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

theorem ip_deferred_for_keeps_six_fit {R MB : Usize} {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s') : SameSixFit s.host s'.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨_, deferred, ran⟩ := Library.bind_ok_inv ran
  have first := ip_deferred_keeps_six_fit deferred
  obtain ⟨o, -, ran⟩ := Library.bind_ok_inv ran
  cases o <;> (cases Library.ok_inj ran; exact first)

#print axioms native_revalidate_owed_keeps_six_fit
#print axioms ip_apply6_keeps_six_fit
#print axioms ip_expire_keeps_six_fit
#print axioms ip_lower_progress_keeps_six_fit

end StackGlue.Poll
