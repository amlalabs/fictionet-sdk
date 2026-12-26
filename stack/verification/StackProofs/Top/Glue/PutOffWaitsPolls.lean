import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollLayersKept
import StackProofs.Top.Glue.PutOffWaitsLower

/-! # What IP put off, Link still waits for: a configuration and the polls

A configuration that IP takes ends every wait of IP, so what it does to Link's lookups does not matter. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll.PutOffWaits

theorem configure {R MB : Usize} {medium : fictionet_layer_link.Medium} {a b : Stack R MB} {v4 n4 v6 n6 routing applied}
    (held : PutOffWaits medium a.link a.ip) (ran : Stack.configure a v4 n4 v6 n6 routing = ok (applied, b)) :
    PutOffWaits medium b.link b.ip := by
  cases applied with
  | false => rwa [(stack_configure_native_refused ran).1]
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.2.1]
    exact ((idle (configured_no_wait stages.configureIp)).ip (.set_gateway4 stages.setGateway)).ip
      (.configure6 stages.configure6)

theorem polls (p : PublicProfile) (medium : fictionet_layer_link.Medium) : LayersKept p medium (PutOffWaits medium) where
  configure := configure
  maintenance := maintenance
  acquiring := set_acquiring4
  frame := deliver_frame
  lower is reached held ran := by
    rw [← is, reached.medium] at held ⊢
    exact held.lower_step reached ran
  expire held ended := held.ip (.expire StackDriven.ipMem_laws ended)
  unblocked _ heard := .unblocked heard
  turn := ⟨fun ran held => (tcp_step_keeps_ip_property ipKeeper.toIpQuietKeeper _ _ _ _ ran).1
      (tcp_step_keeps_link linkKeeps ran held),
    fun ran held => (udp_step_keeps_ip_property ipKeeper.toIpQuietKeeper _ _ _ _ ran).1
      (udp_step_keeps_link linkKeeps ran held)⟩

#print axioms polls

end StackGlue.Poll.PutOffWaits
