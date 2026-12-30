import IpLayer.Lemmas.Host.IsDirect4Loop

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
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok (after, out')) :
    after.host.now.val = max ip.host.now.val (min now.val (U64.max - 1)) ∧
      after.host.last6 = ip.host.last6 ∧ after.host.last6_until = ip.host.last6_until := by
  obtain ⟨⟨_, _⟩, ticked, ran⟩ := Library.bind_ok_inv ran
  iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val mem ip.host now
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (tick.run.symm.trans ticked)
  rw [tick.host_eq]
  exact ⟨tick.eff_val, rfl, rfl⟩

/-- **`unsent`** changes only what the host has to send. -/
theorem unsent_keeps {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok after) :
    after = { ip with host := { ip.host with icmp := after.host.icmp } } := by
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

end IpLayerTop
