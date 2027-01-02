import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.LookupsStayPutOff
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollReturnsPullLeft
import StackProofs.Top.Glue.PutOffWaitsLower
import StackProofs.Top.Glue.SocketsInStep
import StackProofs.Effect.Iface.RoutesDue

/-! # What IP put off, Link still waits for: a configuration and the polls

A configuration that IP takes ends every wait of IP, so what it does to Link's lookups does not matter. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll.PutOffWaits

theorem configure {im : IpMemory} {medium : fictionet_layer_link.Medium} {a b : stackOn! lm im} {v4 n4 v6 n6 routing applied}
    (held : PutOffWaits medium a.link a.ip) (ran : Stack.configure lm.mem im.mem a v4 n4 v6 n6 routing = ok (applied, b)) :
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
    PollKept p medium (fun a _ => PutOffHeld medium a) (fun a _ => PutOffHeld medium a)
      (fun a _ => PutOffHeld medium a) where
  tcp _ held ran := ((tcp_step_keeps_ip_property ipKeeper.toIpSendKeeper _ _ _ _ ran).1
    (tcp_step_keeps_link linkKeeps ran held)).mono ((tcp_step_lookups_left ran).put_off)
  udp _ held ran := ((udp_step_keeps_ip_property ipKeeper.toIpSendKeeper _ _ _ _ ran).1
    (udp_step_keeps_link linkKeeps ran held)).mono ((udp_step_lookups_left ran).put_off)
  table held _ := held
  reported held _ := held
  mark := id
  first := prepare p medium
  again := prepare p medium
  synced := id
  pull held ran :=
    have ⟨_, _, maintained⟩ := pull_phase_maintained ran
    (maintenance held maintained).mono (congrArg StackEffect.Tx.putOff (pull_phase_keeps_lookups ran)).trans
  acquiring held ran := (set_acquiring4 held ran).mono (congrArg StackEffect.Tx.putOff (set_acquiring4_keeps_lookups ran)).trans
  frame held ran := (deliver_frame held ran).mono (congrArg StackEffect.Tx.putOff (deliver_frame_keeps_config_gen _ ran).2).trans
  lower is reached held ran := by subst is; exact lower_step held reached ran
  inside := fun _ held ⟨call⟩ => by
    have settles := StackEffect.Tx.SettlesInside.of_due call
    have ip := ipKeeper.toIpQuietKeeper.settles settles held
    rw [settles.beside]
    exact ip
  clocks _ held clocked := by
    obtain ⟨linked, _, _⟩ := clocked
    exact (held.ip (.host _)).link (.advance linked)
  gave := id
  begun := id
  place taken held := by
    have kept := taken.keeps_link (Kept := fun _ link => PutOffWaits medium link _ _) linkKeeps.want held
    rw [taken.frame] at kept ⊢
    exact kept
  lookups turned held := by
    cases turned with
    | turn _ stays => exact held.mono fun off => stays.elim (fun same => (congrArg StackEffect.Tx.putOff same).trans off) fun ⟨on, _⟩ => absurd off on
    | told _ _ heard _ => exact .unblocked heard
  textWaits held _ := held
  runTimers _ held _ := held
  finish held _ _ := held

/-- The clock and the routes are set. -/
theorem entered {p : PublicProfile} {medium : fictionet_layer_link.Medium} {s timed cfg : p.Iface} {timestamp eff : fictionet_core.Time}
    (held : PutOffWaits medium s.stack.link s.stack.ip)
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    PutOffHeld medium cfg.stack := by
  refine .mono (off := False) ?_ False.elim
  rw [← advance_time_link advance, ← advance_time_keeps_ip advance] at held
  split at routes
  · rw [StackEffect.routes_due_eq] at routes
    obtain ⟨⟨_, _⟩, configured, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact configure held configured
  · cases Library.ok_inj routes; exact held

#print axioms polls

end StackGlue.Poll.PutOffWaits
