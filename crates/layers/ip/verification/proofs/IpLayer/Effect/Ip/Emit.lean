import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_emit
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_unsent
import IpLayer.Effect.Host.Front
import Library

/-! # The fields `Ip::emit` and `Ip::unsent` write

The packet that goes, or is given up, leaves the reports of groups or the ring of messages. `emit` also moves the clock and
notes when the counters of Identifications are free again. Every other field stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem emit_writes {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    ∃ t host icmp ident4 reports, Host.tick mem ip.host now = ok (t, host) ∧
      ip' = { ip with host := { host with icmp, ident4, reports } } := by
  obtain ⟨⟨t, host⟩, tick, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨report, -, ran⟩ := Library.bind_ok_inv ran
  cases report with
  | none =>
    iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨t, host, _, _, _, tick, rfl⟩
  | some _ =>
    iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨t, host, _, _, _, tick, rfl⟩

theorem unsent_writes {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    ∃ icmp reports, ip' = { ip with host := { ip.host with icmp, reports } } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent at ran
  split at ran <;> obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran <;> cases Library.ok_inj ran <;> exact ⟨_, _, rfl⟩

/-- With a packet that goes, or is given up, the first report is owed no more. With none due the reports stay. -/
def FrontGone (before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  (before.reports.len ≠ 0#usize ∧ reports.GroupReports.drop_first before.reports = ok after.reports ∧ after.icmp = before.icmp) ∨
    (before.reports.len = 0#usize ∧ after.reports = before.reports)

theorem emit_gone {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    FrontGone ip.host ip'.host := by
  obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ((IpLayerHost.host_tick_spec mem ip.host now).symm.trans tick)
  simp only [Std.uncurry_apply_pair] at ran
  by_cases none_ : ip.host.reports.len = 0#usize
  · simp only [first_none none_, bind_ok] at ran
    iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inr ⟨none_, rfl⟩
  · simp only [first_some none_, bind_ok] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, dropped, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inl ⟨none_, dropped, rfl⟩

theorem unsent_gone {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    FrontGone ip.host ip'.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent at ran
  split at ran <;> rename_i due
  · obtain ⟨_, dropped, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inl ⟨bne_iff_ne.mp due, dropped, rfl⟩
  · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inr ⟨not_not.mp (mt bne_iff_ne.mpr due), rfl⟩

end IpEffect
