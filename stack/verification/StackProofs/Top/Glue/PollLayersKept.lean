import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollRefusedLoop

/-! # What a poll keeps of Link and IP together

One walk through the four polls, for a fact `Held` of Link and IP. The sockets and the rest of the interface are not
in it, so the steps that touch those alone say nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What each part of a poll does to a fact of Link and IP. A step below the transports is made at a state that
public calls reach. -/
structure LayersKept (p : PublicProfile) (medium : fictionet_layer_link.Medium)
    (Held : StackDriven.LinkState → StackDriven.IpState p.R p.MB → Prop) : Prop where
  configure : ∀ {a b : Stack p.R p.MB} {v4 n4 v6 n6 routing applied}, Held a.link a.ip →
    Stack.configure a v4 n4 v6 n6 routing = ok (applied, b) → Held b.link b.ip
  maintenance : ∀ {V : Type} {upper : Upper V} {a b : Stack p.R p.MB} {u u' : V} {changed}, Held a.link a.ip →
    Stack.poll_maintenance_now upper a u = ok (changed, b, u') → Held b.link b.ip
  acquiring : ∀ {a b : Stack p.R p.MB} {active}, Held a.link a.ip → Stack.set_acquiring4 a active = ok b → Held b.link b.ip
  frame : ∀ {V : Type} {upper : Upper V} {a b : Stack p.R p.MB} {u u' : V} {octets}, Held a.link a.ip →
    Stack.deliver_frame upper a u octets = ok (b, u') → Held b.link b.ip
  lower : ∀ {s : p.Iface} {m : PublicModel p} {stack : Stack p.R p.MB} {dev dev' : p.D} {went now},
    s.stack.link.medium = medium → PublicLowerReached p s m → Held s.stack.link s.stack.ip →
    iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (went, stack, dev') → Held stack.link stack.ip
  expire : ∀ {link : StackDriven.LinkState} {ip ip' : StackDriven.IpState p.R p.MB} {now : U64}, Held link ip →
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.R p.MB) ip now = ok ip' → Held link ip'
  unblocked : ∀ {link : StackDriven.LinkState} {ip ip' : StackDriven.IpState p.R p.MB}, Held link ip →
    (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.unblocked ip = ok ip' → Held link ip'
  turn : ∀ {isIp now}, TurnStepsKeep (fun s _ => Held s.stack.link s.stack.ip) isIp p.driver now p.tcp p.udp

namespace LayersKept

variable {p : PublicProfile} {medium : fictionet_layer_link.Medium}
  {Held : StackDriven.LinkState → StackDriven.IpState p.R p.MB → Prop} (kept : LayersKept p medium Held)

include kept

private theorem configured {s timed cfg : p.Iface} {timestamp eff : time.Instant} (held : Held s.stack.link s.stack.ip)
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    Held cfg.stack.link cfg.stack.ip := by
  rw [← advance_time_link advance, ← advance_time_keeps_ip advance] at held
  split at routes
  · unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨_, _⟩, configured, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact kept.configure held configured
  · cases Library.ok_inj routes; exact held

private theorem pull {s s' : p.Iface} {ss after : p.Sockets} {quiet : Bool} (held : Held s.stack.link s.stack.ip)
    (ran : iface.InterfaceOf.pull_phase p.tcp p.udp s ss = ok (quiet, s', after)) : Held s'.stack.link s'.stack.ip :=
  have ⟨_, _, maintained⟩ := pull_phase_maintained ran
  kept.maintenance held maintained

private theorem received {isIp acquiring received : Bool} {s s' : p.Iface} {now : time.Instant} {dev dev' : p.D}
    {ss after : p.Sockets} (held : Held s.stack.link s.stack.ip)
    (medium : acquiring = false → isIp = isIpMediumBool s.stack.link.medium)
    (ran : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.driver p.tcp p.udp s now dev ss =
      ok (received, s', dev', after)) : Held s'.stack.link s'.stack.ip := by
  have loop : ∀ {s0 d0 b0 rec0 res}, ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s0 d0 b0 rec0 res →
      (acquiring = false → isIp = isIpMediumBool s0.stack.link.medium) → Held s0.stack.link s0.stack.ip →
      Held res.2.1.stack.link res.2.1.stack.ip := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact fun _ => id
    | step _ delivered _ _ ih =>
      intro medium held
      rw [deliver_branch_eq _ _ _ _ _ _ _ fun plain =>
        have is := medium_of_isIpMediumBool (medium plain); ⟨is.1, is.2.1⟩] at delivered
      exact ih (by rwa [(deliver_frame_keeps_fields _ delivered).2.2]) (kept.frame held delivered)
  exact loop ((receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now s dev ss false _).mp ran) medium held

private theorem looped {isIp udpEmpty before changed : Bool} {now : time.Instant} {start mid : p.State}
    (here : PublicLoopState p isIp start) (is : start.ifaceState.stack.link.medium = medium)
    (held : Held start.ifaceState.stack.link start.ifaceState.stack.ip)
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid before changed) :
    Held mid.ifaceState.stack.link mid.ifaceState.stack.ip := by
  let Loop (s : p.State) := s.ifaceState.stack.link.medium = medium ∧ Held s.ifaceState.stack.link s.ifaceState.stack.ip
  have turns : TurnStepsKeep (fun s dev => Loop ⟨s, dev, start.sockets⟩) isIp p.driver now p.tcp p.udp :=
    ⟨fun ran loop => ⟨(tcp_step_keeps_medium _ _ _ _ ran).trans loop.1, kept.turn.tcp_step ran loop.2⟩,
      fun ran loop => ⟨(udp_step_keeps_medium _ _ _ _ ran).trans loop.1, kept.turn.udp_step ran loop.2⟩⟩
  have lower {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : Stack p.R p.MB} {went : iface.Went}
      (here : PublicLoopState p isIp ⟨s, dev, set⟩) (loop : Loop ⟨s, dev, set⟩)
      (step : iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (went, stack, dev')) :
      Loop ⟨{ s with stack }, dev', set⟩ :=
    have ⟨_, at_, _⟩ := here
    ⟨(lower_step_keeps_medium step).trans loop.1, kept.lower loop.1 at_.lower loop.2 step⟩
  have ⟨_, answered, _⟩ := egress_loop_answered run
  refine (answered.keeps (public_poll_step_laws p) here (Between := fun _ => Loop) (Turn := fun _ => Loop) ⟨fun _ _ => {
    lower := lower
    drained := fun here loop drain => drain.keeps (public_poll_step_laws p) lower here loop
    pull := fun loop _ => loop
    pullTurn := fun loop _ => loop
    quiet := fun loop _ => loop
    turn := fun _ loop _ turn => ⟨turns.turn turn loop, fun _ => turns.turn turn loop⟩
    expire := fun loop ended => ⟨loop.1, kept.expire loop.2 ended⟩ },
    fun loop settled => by
      obtain ⟨_, _, same, rfl | heard⟩ := EgressEnd.settle_iface settled
      · exact same ▸ loop
      · exact same ▸ ⟨loop.1, kept.unblocked loop.2 heard⟩,
    fun _ loop pulled => ⟨(pull_phase_keeps_medium _ _ pulled).trans loop.1, kept.pull loop.2 pulled⟩⟩
    fun _ _ => ⟨is, held⟩).2.2

variable {before after : p.State} {m : PublicModel p} {timestamp : time.Instant} (is : m.base.medium = medium)
  (held : Held before.ifaceState.stack.link before.ifaceState.stack.ip)

include held

/-- **`poll_maintenance`.** -/
theorem poll_maintenance {next : p.Iface} {told : p.Sockets}
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets = ok (next, told)) :
    Held next.stack.link next.stack.ip := by
  rw [poll_maintenance_eq] at ran
  obtain ⟨⟨_, _⟩, advance, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, routes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, maintained, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact kept.maintenance (kept.configured held advance routes) maintained

/-- **`poll_ingress_single`.** -/
theorem poll_ingress_single {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : Held after.ifaceState.stack.link after.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 ran
  have first : Held asked.ifaceState.stack.link asked.ifaceState.stack.ip := by
    cases entry with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull _ =>
      exact kept.pull (kept.configured held advance routes) pull
  cases receive with
  | empty _ => exact first
  | @frame _ _ _ opened delivered closed _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine kept.pull (s := { asked.ifaceState with stack := closed }) ?_ pull
    have into : Held opened.link opened.ip := by
      split at enter
      · exact kept.acquiring first enter
      · cases Library.ok_inj enter; exact first
    split at leave
    · exact kept.acquiring (kept.frame into deliver) leave
    · cases Library.ok_inj leave; exact kept.frame into deliver

include is

/-- **`poll`.** -/
theorem poll (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : Held after.ifaceState.stack.link after.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, entry, loop, _, _, same, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).1 ran
  obtain ⟨_, _, _, _, saw, synced, _⟩ := public_poll_before_egress_ran (public_poll_step_laws p) entry reached
  obtain ⟨medium, isIp, _⟩ := pollBeforeEgress_medium_and_isIp entry
  rw [← same]
  refine kept.looped ⟨_, saw.there, synced, by rw [isIp, ← medium, saw.there.lower.medium]⟩
    (by rw [saw.there.lower.medium, saw.follows.base, is]) ?_ loop
  obtain ⟨_, _, _, _, _, _, advance, routes, _, receive, _⟩ := poll_before_egress_steps entry
  have held := kept.configured held advance routes
  cases receive with
  | regular asks firstPull _ frames _ pull =>
    refine kept.pull (kept.received (kept.pull held firstPull) (fun _ => ?_) frames) pull
    rw [pull_phase_keeps_medium _ _ firstPull]
    exact Library.ok_inj (asks.symm.trans (stack_is_ip_medium_spec _).1)
  | acquiring firstPull _ _ enter frames _ leave lastPull =>
    exact kept.pull (kept.acquiring (kept.received (acquiring := true)
      (kept.acquiring (kept.pull held firstPull) enter) nofun frames) leave) lastPull

/-- **`poll_egress`.** -/
theorem poll_egress (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : Held after.ifaceState.stack.link after.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  obtain ⟨_, _, _, _, saw, synced, _⟩ := public_standalone_egress_entered (public_poll_step_laws p) reached run
  rw [run.final]
  refine kept.looped ⟨_, saw.there, synced, (public_is_ip_medium run.medium).trans (by rw [saw.there.lower.medium])⟩
    (by rw [saw.there.lower.medium, saw.follows.base, is]) ?_ run.loop
  cases run.entered with
  | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ =>
    exact kept.pull (kept.configured held run.advance run.routes) pull

end LayersKept

#print axioms LayersKept.poll
#print axioms LayersKept.poll_egress
#print axioms LayersKept.poll_ingress_single
#print axioms LayersKept.poll_maintenance

end StackGlue.Poll
