import IpLayer.Step.NoHangs.Burst
import IpLayer.Step.NoHangs.Prepare
import IpLayer.Effect.Ip.Deferred

/-! # The silent moves of IP at one time lower `silentMeasure`

The measure counts the active reassembly slots, frames owed and one
remaining same-clock deferral. A pending typed retry can become due before
preparation. The same-clock deferral itself is exhausted only when the mark
covers this call and no typed retry supersedes it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerNoHangs

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

def DeferralUsed (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Prop :=
  s.retry = none ∧ s.deferred_at.val = max (Machines.callNow now).val s.host.now.val

theorem _root_.IpLayerExpire.PreparePost.deferral_unused_of_offer
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q q' : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {ag : List Whole.Ev} {ds : List StackBoundary.Frame} {es : List Whole.Ev}
    (P : PreparePost mem c e4 e6 g4 g6 s q now (some hd) s' q' ag ds es) :
    ¬ DeferralUsed s now := by
  rintro ⟨noRetry, mark⟩
  rcases P.deferral with ⟨kept, _⟩ | ⟨_, _, hadRetry, _⟩
  · obtain ⟨before, after⟩ := P.now_between
    have clock : max (Machines.callNow now).val s'.host.now.val =
        max (Machines.callNow now).val s.host.now.val := by
      rw [Machines.callNow_val]
      omega
    have blocked : DeferredNow s' now := Or.inr (by rw [kept, clock, mark])
    cases P.deferred_none blocked
  · exact hadRetry noRetry

open scoped Classical in
/-- The measure every silent move of IP at `now` lowers. -/
noncomputable def silentMeasure (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  activeSlots mem s + framesOwed mem s.host.icmp + (if DeferralUsed s now then 0 else 1)

/-- Dropping an offered frame lowers the queue and reassembly measure.
The old state had a same-clock deferral available. -/
theorem unsent_silent_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem s' now why =
      ok s'') :
    activeSlots mem s'' + framesOwed mem s''.host.icmp < activeSlots mem s + framesOwed mem s.host.icmp ∧
      ¬ DeferralUsed s now := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  obtain ⟨q1, ag, ds, es, hp⟩ :=
    ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
  have hinv1 := hp.inv
  have hact1 := hp.active_eq
  have hlen1 := hp.owed_len_le
  cases hq1 : q1.owed with
  | nil => have := hp.owed_nil_none hq1; cases this
  | cons f rest =>
    obtain ⟨s2, q2, hun⟩ :=
      unsent_spec mem c e4 e6 g4 g6 s' q1 now why f rest hinv1 hq1
    have hunsent0 := hun.unsent_eq
    have hreasm2 := hun.reasm_eq
    have howed2 := hun.owed_eq
    have hinv2 := hun.inv
    rw [hunsent, Result.ok.injEq] at hunsent0; subst hunsent0
    have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
    refine ⟨?_, hp.deferral_unused_of_offer⟩
    have fewer := (List.dropWhile_sublist (l := rest) FictionetSpec.Ip.Host.Whole.laterFragment).length_le
    rw [hinv2.owed.framesOwed, howed2, hinv.owed.framesOwed]
    rw [hq1, List.length_cons] at hlen1
    omega

/-- **`unsent` after `prepare` lowers `silentMeasure`.** -/
theorem unsent_silentMeasure_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem s' now why =
      ok s'') :
    silentMeasure mem now s'' < silentMeasure mem now s := by
  obtain ⟨hlt, hdn⟩ := unsent_silent_lt mem hrq hprep hunsent
  unfold silentMeasure
  simp only [hdn, ↓reduceIte]
  split_ifs <;> omega

/-- **`deferred` after `prepare` lowers `silentMeasure`**: the slots and
frames owed do not rise, and the deferral, not set before, is set. -/
theorem deferred_silentMeasure_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hdeferred : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred mem s' now =
      ok s'') :
    silentMeasure mem now s'' < silentMeasure mem now s := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  obtain ⟨q1, ag, ds, es, hp⟩ :=
    ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
  have hact1 := hp.active_eq
  have hlen1 := hp.owed_len_le
  have hnd := hp.deferral_unused_of_offer
  obtain ⟨dd, hdd, hddv⟩ := ip_deferred_effect mem s' now
  obtain rfl : s'' = { s' with deferred_at := dd, retry := none } := by
    have e2 := hdeferred.symm.trans hdd
    rwa [ok.injEq] at e2
  have hdn' : DeferralUsed { s' with deferred_at := dd, retry := none } now := by
    exact ⟨rfl, by simpa only [Machines.callNow_val] using hddv⟩
  have hact' : activeSlots mem { s' with deferred_at := dd, retry := none } = activeSlots mem s' := rfl
  unfold silentMeasure
  simp only [hdn', hnd, ↓reduceIte]
  rw [hact']
  show activeSlots mem s' + framesOwed mem s'.host.icmp + 0 < activeSlots mem s + framesOwed mem s.host.icmp + 1
  rw [hp.inv.owed.framesOwed, hinv.owed.framesOwed]
  omega

#print axioms unsent_silentMeasure_lt
#print axioms deferred_silentMeasure_lt

end IpLayerNoHangs
