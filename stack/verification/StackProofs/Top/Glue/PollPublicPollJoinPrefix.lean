import StackProofs.Top.Glue.PollPublicPollJoinIngress
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! # A poll up to its egress: clock, configure, first sync, pulls and received frames -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Steps that take no device, one after the other. -/
abbrev PublicQuiet (p : PublicProfile) (a b : p.State) (m : PublicModel p) (extra : PublicModel p → Prop) : Prop :=
  PublicPollRan p a b m (PublicNoDevice a b) extra

theorem PublicQuiet.then {a b c : p.State} {m : PublicModel p} {e₁ e₂ : PublicModel p → Prop}
    (first : PublicQuiet p a b m e₁) (next : ∀ m', PublicPollAt p b m' → e₁ m' → PublicQuiet p b c m' e₂) :
    PublicQuiet p a c m e₂ :=
  PublicPollRan.then first next fun _ _ ⟨x, dev⟩ ⟨y, dev'⟩ => ⟨by rw [x, y]; rfl, dev'.trans dev⟩

/-- Sockets whose generation is the stack's, or differs in the high mark alone, have
synced before, so TCP has the device MTU. -/
theorem PublicPollAt.synced_of_settled {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (settled : facade.needs_config_sync state.sockets.config_gen state.ifaceState.stack.config_gen = ok false ∨
      state.sockets.config_gen = state.ifaceState.stack.config_gen) : PublicSynced p state m := by
  rcases at_.synced with mtu | cold
  · exact mtu
  · have fresh := cold_config_gen_needs_sync cold at_.lower.marked
    rcases settled with tested | equal
    · rw [fresh.2.2] at tested; exact Bool.noConfusion (Library.ok_inj tested)
    · exact (fresh.1 equal).elim

variable (laws : PublicPollStepLaws p)

include laws

/-- The clock, and the configure when the interface was marked. -/
theorem public_poll_clock_ran {before : p.State} {timestamp eff : time.Instant} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) {m : PublicModel p}
    (at_ : PublicPollAt p before m) : PublicQuiet p before (before.withIface cfg) m fun _ => True := by
  refine PublicQuiet.then (laws.clock advance m at_) fun m' at_ _ => ?_
  cases marked : timed.changed with
  | false =>
    rw [marked] at routes
    obtain rfl := Library.ok_inj routes
    exact .still at_ trivial
  | true =>
    rw [marked] at routes
    exact (laws.routes (before := before.withIface timed) marked routes m' at_).alone

/-- The sync a generation asks for, which calls IP not at all. After it, or without it, TCP
has the device MTU. -/
theorem public_sync_ran_alone {state : p.State} {needs : Bool} {next : p.Sockets}
    (test : facade.needs_config_sync state.sockets.config_gen state.ifaceState.stack.config_gen = ok needs)
    (sync : (if needs then iface.InterfaceOf.sync_sockets_slow p.tcp p.udp state.ifaceState state.sockets
      else ok state.sockets) = ok next) {m : PublicModel p} (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m
      (fun last => PublicSynced p (state.withSockets next) last ∧ PublicBookStill m last) := by
  cases needs with
  | true => exact laws.slowSync sync m at_
  | false =>
    obtain rfl := Library.ok_inj sync
    exact .still at_ ⟨at_.synced_of_settled (.inl test), rfl, rfl⟩

theorem public_sync_ran {state : p.State} {needs : Bool} {next : p.Sockets}
    (test : facade.needs_config_sync state.sockets.config_gen state.ifaceState.stack.config_gen = ok needs)
    (sync : (if needs then iface.InterfaceOf.sync_sockets_slow p.tcp p.udp state.ifaceState state.sockets
      else ok state.sockets) = ok next) {m : PublicModel p} (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicSynced p (state.withSockets next)) :=
  (public_sync_ran_alone laws test sync at_).weaken (fun _ h => h) fun _ _ _ h => h.1

theorem public_prepare_ran {state : p.State} {active : Bool} {next : p.Sockets}
    (run : iface.InterfaceOf.prepare_sockets_bootstrap p.tcp p.udp state.ifaceState state.sockets = ok (active, next))
    {m : PublicModel p} (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicSynced p (state.withSockets next)) := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  rw [Stack.impl.config_gen, Std.bind_ok] at run
  obtain ⟨needs, test, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, sync, refresh⟩ := Library.bind_ok_inv run
  exact (public_sync_ran laws test sync at_).then fun _ at_ synced =>
    (laws.bootstrapRead (before := state.withSockets mid) refresh _ at_ synced).first

theorem public_first_sync_ran {state : p.State} {next : p.Sockets}
    (sync : FirstSocketSync p.tcp p.udp state.ifaceState state.sockets next) {m : PublicModel p}
    (at_ : PublicPollAt p state m) :
    PublicQuiet p state (state.withSockets next) m (PublicSynced p (state.withSockets next)) := by
  cases sync with
  | matched generation => exact .still at_ (at_.synced_of_settled (.inr generation))
  | regular _ _ run => exact (laws.slowSync run m at_).weaken (fun _ h => h) fun _ _ _ h => h.1
  | bootstrap _ _ test run => exact public_sync_ran laws test run at_

theorem public_pull_phase_ran {state : p.State} {quiet : Bool} {next : p.Iface} {set : p.Sockets}
    (run : iface.InterfaceOf.pull_phase p.tcp p.udp state.ifaceState state.sockets = ok (quiet, next, set))
    {m : PublicModel p} (at_ : PublicPollAt p state m) (synced : PublicSynced p state m) :
    PublicQuiet p state ⟨next, state.dev, set⟩ m (PublicSynced p ⟨next, state.dev, set⟩) :=
  (laws.pullPhase run m at_ synced).first

/-- The literal `pollBeforeEgress`: what it took from the device, and the state egress
starts from. -/
theorem public_poll_before_egress_ran {start : p.State} {timestamp : time.Instant}
    {input : PollEgressInput p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) {m : PublicModel p}
    (at_ : PublicPollAt p start m) :
    PublicPollRan p start input.state m (PublicDeviceTook p input.now start input.state)
      (PublicSynced p input.state) := by
  obtain ⟨eff, timed, cfg, synced, advance, routes, sync, next⟩ :=
    pollBeforeEgress_first_socket_phase p.driver p.tcp p.udp run
  have entered := (public_poll_clock_ran laws advance routes at_).then fun _ at_ _ =>
    public_first_sync_ran laws (state := start.withIface cfg) sync at_
  have quietFirst {a b c : p.State} {m : PublicModel p} {e₁ e₂ : PublicModel p → Prop} {now : time.Instant}
      (first : PublicQuiet p a b m e₁) (then_ : ∀ m', PublicPollAt p b m' → e₁ m' →
        PublicPollRan p b c m' (PublicDeviceTook p now b c) e₂):
      PublicPollRan p a c m (PublicDeviceTook p now a c) e₂ :=
    PublicPollRan.then first then_ fun _ _ ⟨x, dev⟩ ⟨frames, trace, y⟩ => ⟨frames, dev ▸ trace, by rw [x, y]; rfl⟩
  have quietAfter {a b c : p.State} {m : PublicModel p} {e₁ e₂ : PublicModel p → Prop} {now : time.Instant}
      (first : PublicPollRan p a b m (PublicDeviceTook p now a b) e₁) (then_ : ∀ m', PublicPollAt p b m' → e₁ m' →
        PublicQuiet p b c m' e₂) : PublicPollRan p a c m (PublicDeviceTook p now a c) e₂ :=
    PublicPollRan.then first then_ fun _ _ ⟨frames, trace, x⟩ ⟨y, dev⟩ =>
      ⟨frames, dev ▸ trace, by rw [x, y, List.append_nil]⟩
  have medium := (pollBeforeEgress_medium_and_isIp run).2.1
  have base : ∀ {m' : PublicModel p}, PublicPollAt p start m → m'.base = m.base →
      isIpMediumBool start.ifaceState.stack.link.medium = isIpMediumBool m'.base.medium := fun at_ eq => by
    rw [at_.lower.medium, eq]
  cases next with
  | @regular isIp received quiet rxIface final rxDev rxSockets finalSockets rx pull =>
    have atSync := entered.weaken (fun _ h => h) (e' := fun next => next.base = m.base ∧
      PublicSynced p ((start.withIface cfg).withSockets synced) next) fun _ base _ h => ⟨base, h⟩
    exact quietFirst atSync fun m' at_' h => quietAfter
      (public_receive_frames_ran laws (before := (start.withIface cfg).withSockets synced)
        (after := ⟨rxIface, rxDev, rxSockets⟩)
        (fun _ => medium.trans ((base at_ h.1).trans (by rw [← at_'.lower.medium]))) rx at_' h.2)
      fun _ at_ synced => public_pull_phase_ran laws (state := ⟨rxIface, rxDev, rxSockets⟩) pull at_ synced
  | @bootstrap firstActive beforeRx active received afterRx isIp firstSockets beforeRxSockets waiting rxSockets
      finalSockets beforeRxIface rxIface finalIface rxDev acquiring cleared refresh firstPull prepare acquire rx clear
      lastPull _ =>
    have ready := ((entered.then fun _ at_ synced_ =>
      (laws.bootstrapRead (before := (start.withIface cfg).withSockets synced) refresh _ at_ synced_).first).then
        fun _ at_ synced => public_pull_phase_ran laws (state := (start.withIface cfg).withSockets firstSockets)
          firstPull at_ synced).then fun _ at_ _ =>
        public_prepare_ran laws (state := ⟨beforeRxIface, start.dev, beforeRxSockets⟩) prepare at_
    have opened := ready.then fun _ at_ synced =>
      (laws.acquiring (before := ⟨beforeRxIface, start.dev, waiting⟩) acquire _ at_ synced).first
    refine quietFirst opened fun _ at_ synced => quietAfter (quietAfter
      (public_receive_frames_ran laws (before := ⟨{ beforeRxIface with stack := acquiring }, start.dev, waiting⟩)
        (after := ⟨rxIface, rxDev, rxSockets⟩) (fun off => by cases off) rx at_ synced)
      fun _ at_ synced => (laws.acquiring (before := ⟨rxIface, rxDev, rxSockets⟩) clear _ at_ synced).first)
      fun _ at_ synced => ?_
    exact public_pull_phase_ran laws (state := ⟨{ rxIface with stack := cleared }, rxDev, rxSockets⟩) lastPull at_
      synced

#print axioms public_poll_before_egress_ran

end StackGlue.Poll
