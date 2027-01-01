import IpLayer.Effect.Ip.Emit
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Top.Join.Carries6

/-! # What `emit` and `unsent` leave

`emit_keeps_routing` says that `emit` leaves the largest payloads and the Redirect in force. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- **`emit`** moves the clock to the time of the call, and leaves the IPv6 next hop in use. -/
theorem emit_keeps {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (after, out')) :
    after.host.now.val = max ip.host.now.val (min now.val (U64.max - 1)) ∧
      after.host.last6 = ip.host.last6 ∧ after.host.last6_until = ip.host.last6_until := by
  obtain ⟨_, _, _, _, _, ticked, rfl⟩ := IpEffect.emit_writes ran
  obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val mem ip.host now
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (tick.run.symm.trans ticked)
  rw [tick.host_eq]
  exact ⟨tick.eff_val, rfl, rfl⟩

/-- `emit` leaves the sizes that the IPv6 paths take. -/
theorem emit_sizes {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (after, out')) :
    sizes6 after.host = sizes6 ip.host := by
  obtain ⟨_, _, _, _, _, ticked, rfl⟩ := IpEffect.emit_writes ran
  obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val mem ip.host now
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (tick.run.symm.trans ticked)
  rw [tick.host_eq]
  rfl

/-- **`unsent`** changes only what the host has to send. -/
theorem unsent_keeps {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok after) :
    after = { ip with host := { ip.host with icmp := after.host.icmp, reports := after.host.reports } } := by
  obtain ⟨_, _, rfl⟩ := IpEffect.unsent_writes ran
  rfl

end IpLayerTop
