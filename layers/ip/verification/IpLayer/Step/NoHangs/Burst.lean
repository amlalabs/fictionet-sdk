import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import IpLayer.Top.Rfc.IpRelCore

/-! # `emit` and `unsent` lower `ipBurst`

From a related IP, `prepare` answering a message and then `emit` writing it
or `unsent` dropping it takes the message off the owed queue: `ipBurst`
(twice the reassemblies in use plus the messages owed) falls. Read by
`ip_progress_aux` and `ip_no_hangs`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerNoHangs

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`emit` after `prepare` lowers `ipBurst`.** -/
theorem emit_burst_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)} {out out' : Slice U8}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hout_len : out.length = hd.len.val)
    (hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s' now out =
      ok (s'', out')) :
    ipBurst mem s'' < ipBurst mem s := by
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
    obtain ⟨hd0, hsome, hlen_f, _, _, _, _, _, hfit_f⟩ :=
      hp.front f rest hq1 (fun hdn => by cases hp.deferred_none hdn)
    rw [Option.some.injEq] at hsome; subst hsome
    obtain ⟨s2, out2, q2, hem⟩ :=
      emit_spec mem c e4 e6 g4 g6 s' q1 now 0 f rest out hinv1 hq1 (by omega) hfit_f
    have hemit0 := hem.emit_eq
    have hreasm2 := hem.reasm_eq
    have howed2 := hem.owed_eq
    have hinv2 := hem.inv
    rw [hemit, Result.ok.injEq, Prod.mk.injEq] at hemit0
    obtain ⟨rfl, _⟩ := hemit0
    have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
    have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
      have := hinv1.owed.frames_len; rw [hq1] at this; simpa using this.symm
    have hlen_s'' : s''.host.icmp.len.val = rest.length := by
      have := hinv2.owed.frames_len; rw [howed2] at this; simpa using this.symm
    unfold ipBurst; omega

/-- **`unsent` after `prepare` lowers `ipBurst`.** -/
theorem unsent_burst_lt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop}
    {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    {q : Whole.State} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (some hd, s'))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now why =
      ok s'') :
    ipBurst mem s'' < ipBurst mem s := by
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
    have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
      have := hinv1.owed.frames_len; rw [hq1] at this; simpa using this.symm
    have hlen_s'' : s''.host.icmp.len.val = rest.length := by
      have := hinv2.owed.frames_len; rw [howed2] at this; simpa using this.symm
    unfold ipBurst; omega

/-- `unsent` keeps both retry deadlines. -/
theorem unsent_want_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s') :
    s'.host.want_wake = s.host.want_wake ∧ s'.host.ident4_wake = s.host.ident4_wake := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  obtain ⟨i, -, h⟩ := Library.bind_ok_inv h
  rw [ok.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

end IpLayerNoHangs
