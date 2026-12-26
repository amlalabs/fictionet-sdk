import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.LookupsStayPutOff
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollReturnsPullLeft
import StackProofs.Top.Glue.PutOffWaitsLower
import StackProofs.Top.Glue.SocketsInStep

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

private theorem prepare (p : PublicProfile) (medium : fictionet_layer_link.Medium) :
    PrepareKept p (fun a _ => PutOffHeld medium a) (fun a _ => PutOffHeld medium a) :=
  ⟨fun held _ => held, fun held _ => held, fun held _ => held⟩

theorem polls (p : PublicProfile) (medium : fictionet_layer_link.Medium) :
    PollKept p medium (fun _ => True) (fun a _ => PutOffHeld medium a) (fun a _ => PutOffHeld medium a)
      (fun a _ => PutOffHeld medium a) where
  rest := ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ => trivial⟩
  tcp _ _ held ran := held.imp (tcp_step_lookups_stay_put_off ran) fun held =>
    (tcp_step_keeps_ip_property ipKeeper.toIpSendKeeper _ _ _ _ ran).1 (tcp_step_keeps_link linkKeeps ran held)
  udp _ _ held ran := held.imp (udp_step_lookups_stay_put_off ran) fun held =>
    (udp_step_keeps_ip_property ipKeeper.toIpSendKeeper _ _ _ _ ran).1 (udp_step_keeps_link linkKeeps ran held)
  table held _ := held
  mark := id
  first := prepare p medium
  again := prepare p medium
  synced := id
  pull held ran := held.imp (pull_phase_keeps_lookups ran).trans fun held =>
    have ⟨_, _, maintained⟩ := pull_phase_maintained ran; maintenance held maintained
  acquiring held ran := held.imp (set_acquiring4_keeps_lookups ran).trans (set_acquiring4 · ran)
  frame held ran := held.imp (deliver_frame_keeps_config_gen _ ran).2.trans (deliver_frame · ran)
  lower is reached held ran := by subst is; exact held.lower_step reached ran
  expire held ended := held.imp_right (·.ip (.expire StackDriven.ipMem_laws ended))
  pulled held _ := held
  lookups turned held := by
    cases turned with
    | turn _ stays => exact held.imp_left stays
    | told _ heard _ => exact .inr (.unblocked heard)
  textWaits held _ := held
  runTimers held _ := held
  finish held _ := held

/-- The clock and the routes are set. -/
theorem entered {p : PublicProfile} {medium : fictionet_layer_link.Medium} {s timed cfg : p.Iface} {timestamp eff : time.Instant}
    (held : PutOffWaits medium s.stack.link s.stack.ip)
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    PutOffWaits medium cfg.stack.link cfg.stack.ip := by
  rw [← advance_time_link advance, ← advance_time_keeps_ip advance] at held
  split at routes
  · unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨_, _⟩, configured, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact configure held configured
  · cases Library.ok_inj routes; exact held

#print axioms polls

end StackGlue.Poll.PutOffWaits
