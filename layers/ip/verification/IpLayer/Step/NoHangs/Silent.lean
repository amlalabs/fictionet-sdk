import IpLayer.Step.NoHangs.Burst
import IpLayer.Step.NoHangs.Prepare
import IpLayer.Effect.Ip.Deferred

/-! # The silent moves of IP at one time lower `silentMeasure`

`silentMeasure now s` is the reassemblies in use, the messages owed, and 1
while the layer below has not deferred at the call's clock. `prepare` keeps
the deferral at the call's clock (`deferredNow_iff`) and frees a slot for
each message an expiry adds (`active_eq`, `owed_len_le`), so it does not
raise the measure. Then `unsent` takes the message off the queue and keeps
the slots and the deferral (`unsent_silent_lt`), and `deferred` sets the
deferral, which `prepare` answering a message shows was not set
(`deferred_silent_lt`). Read by `ip_rel_no_hangs`: IP's silent moves at one
time are at most the slots, the ICMP places and one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerNoHangs

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open scoped Classical in
/-- The measure every silent move of IP at `now` lowers. -/
noncomputable def silentMeasure (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  activeSlots mem s + s.host.icmp.len.val + (if DeferredNow s now then 0 else 1)

/-- **`unsent` after `prepare` lowers the slots and messages owed** and keeps
the deferral at the call's clock. -/
theorem unsent_silent_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hrq : IpRelAt mem c e4 e6 g4 g6 ct (V6ZeroOk (hostOf c e4 e6 g4 g6)) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now why =
      ok s'') :
    activeSlots mem s'' + s''.host.icmp.len.val < activeSlots mem s + s.host.icmp.len.val ∧
      (DeferredNow s'' now ↔ DeferredNow s now) := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  obtain ⟨q1, ag, ds, es, hp⟩ :=
    ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
  have hinv1 := hp.inv
  have hact1 := hp.active_eq
  have hlen1 := hp.owed_len_le
  have hdn1 := hp.deferredNow_iff
  cases hq1 : q1.owed with
  | nil => have := hp.owed_nil_none hq1; cases this
  | cons f rest =>
    obtain ⟨s2, q2, hun⟩ :=
      unsent_spec mem c e4 e6 g4 g6 s' q1 now why f rest hinv1 hq1
    have hunsent0 := hun.unsent_eq
    have hreasm2 := hun.reasm_eq
    have howed2 := hun.owed_eq
    have hinv2 := hun.inv
    have hnow2 := hun.now_eq
    have hdef2 := hun.deferred_eq
    rw [hunsent, Result.ok.injEq] at hunsent0; subst hunsent0
    have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
    have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
      have := hinv1.owed.frames_len; rw [hq1] at this; simpa using this.symm
    have hlen_s'' : s''.host.icmp.len.val = rest.length := by
      have := hinv2.owed.frames_len; rw [howed2] at this; simpa using this.symm
    have hdn2 : DeferredNow s'' now ↔ DeferredNow s' now := by
      unfold DeferredNow; rw [hnow2, hdef2]
    exact ⟨by omega, hdn2.trans hdn1⟩

/-- **`unsent` after `prepare` lowers `silentMeasure`.** -/
theorem unsent_silentMeasure_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hrq : IpRelAt mem c e4 e6 g4 g6 ct (V6ZeroOk (hostOf c e4 e6 g4 g6)) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now why =
      ok s'') :
    silentMeasure mem now s'' < silentMeasure mem now s := by
  obtain ⟨hlt, hdn⟩ := unsent_silent_lt mem hrq hprep hunsent
  unfold silentMeasure
  by_cases h0 : DeferredNow s now
  · have h1 := hdn.mpr h0
    simp only [h0, h1, ↓reduceIte]; omega
  · have h1 : ¬ DeferredNow s'' now := fun h1 => h0 (hdn.mp h1)
    simp only [h0, h1, ↓reduceIte]; omega

/-- **`deferred` after `prepare` lowers `silentMeasure`**: the slots and
messages owed do not rise, and the deferral, not set before, is set. -/
theorem deferred_silentMeasure_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (hrq : IpRelAt mem c e4 e6 g4 g6 ct (V6ZeroOk (hostOf c e4 e6 g4 g6)) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hdeferred : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred mem s' now =
      ok s'') :
    silentMeasure mem now s'' < silentMeasure mem now s := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  obtain ⟨q1, ag, ds, es, hp⟩ :=
    ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
  have hact1 := hp.active_eq
  have hlen1 := hp.owed_len_le
  have hnd1 : ¬ DeferredNow s' now := fun hdn => by cases hp.deferred_none hdn
  have hnd : ¬ DeferredNow s now := fun hdn => hnd1 (hp.deferredNow_iff.mpr hdn)
  obtain ⟨dd, hdd, hddv⟩ := ip_deferred_effect mem s' now
  obtain rfl : s'' = { s' with deferred_at := dd } := by
    have e2 := hdeferred.symm.trans hdd
    rwa [ok.injEq] at e2
  have hdn' : DeferredNow { s' with deferred_at := dd } now := by
    unfold DeferredNow; rw [Machines.callNow_val]; exact hddv
  have hact' : activeSlots mem { s' with deferred_at := dd } = activeSlots mem s' := rfl
  unfold silentMeasure
  simp only [hdn', hnd, ↓reduceIte]
  rw [hact']
  have : s'.host.icmp.len.val + activeSlots mem s' ≤ s.host.icmp.len.val + activeSlots mem s := by
    omega
  show activeSlots mem s' + s'.host.icmp.len.val + 0 < activeSlots mem s + s.host.icmp.len.val + 1
  omega

#print axioms unsent_silentMeasure_lt
#print axioms deferred_silentMeasure_lt

end IpLayerNoHangs
