import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedExpire
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Arrive.Clock
import IpLayer.Top.Arrive.Settings
import IpLayer.Top.Arrive.Slots

/-! # An arrival at IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem ip_unblocked_timed {R MB : Usize} {now : U64}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : IpTimed now s s' := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
  cases Library.ok_inj h
  exact .of_host (HostTimed.refl _) rfl

theorem ip_lower_progress_timed {R MB : Usize} {now : U64}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : IpTimed now s s' := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
  · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl

theorem ip_apply6_slots {R MB : Usize} {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ran : Ip.apply6 (ipMem R MB) ip now = ok ip') : ip'.reasm.slots = ip.reasm.slots := by
  unfold Ip.apply6 at ran
  iterate 5 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

theorem ip_apply6_timed {R MB : Usize} {ip ip' : StackEffect.StackIp R MB} {t now : U64}
    (ran : Ip.apply6 (ipMem R MB) ip now = ok ip') : IpTimed t ip ip' :=
  .of_host (ip_apply6_kept ran).timed (ip_apply6_slots ran)

theorem ip_arrive_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) : IpTimed now ip ip' := by
  have clock := IpLayerTop.arrive_clock StackDriven.ipMem_laws ha
  obtain ⟨config, -, -, -, -, -, -, -, -, -, -, -, -, -, -, table⟩ :=
    IpLayerTop.arrive_settings StackDriven.ipMem_laws ha
  refine .of_slots (fun early below => ⟨congrArg (·.reassembly_timeout_ms) config, table, clock.1, by omega⟩)
    fun _ _ i slot read used => ?_
  rcases IpLayerTop.arrive_slots (i := i) StackDriven.ipMem_laws ha rfl (by simpa using read) used with
    ⟨_, old, was, had, busy, key, first, timeout, deadline⟩ | ⟨timeout, deadline, after, before⟩
  · cases Library.ok_inj was
    exact .inl ⟨old, by simpa using had, busy, ⟨key, first, timeout, deadline⟩⟩
  · refine .inr ⟨timeout.trans ?_, deadline, after, before⟩
    cases slot.key.version <;> simp [newSlotTimeout, v6.REASSEMBLY_MS]

end StackGlue.Poll
