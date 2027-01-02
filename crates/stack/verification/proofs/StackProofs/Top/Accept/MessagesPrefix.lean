import StackProofs.Top.Accept.MessagesBegin
import StackProofs.Top.Accept.MessagesWalk
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun

/-! # The two polls that send, up to their egress loop

After `poll` read plain frames, IP owes the answers to them behind those it owed, in their order, and nothing else (`poll_answers`).
`poll_egress` reads nothing (`egress_answers`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {most : Nat} {start : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}
  {owed : List StackBoundary.Frame}

local notation "held" => heldBy start.ifaceState.cx.asked false
local notation "past" => g.got.map (·.2)

theorem poll_answers {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) (rest : StillOwes g most owed start m)
    {frames : List (Slice U8)} (trace : RxDeviceTrace p.driver input.now start.dev frames input.state.dev)
    (plain : ∀ f ∈ frames, AsksAnswer g held most f.val)
    (errors : ∀ f ∈ frames, ¬ PlainEcho held most f.val → ((past ++ frames.map (·.val)).filter notEcho).length ≤ 10)
    (few : owed.length + frames.length ≤ 4) :
    LinkAtRest input.state ∧ ∃ asked more next, AnswersTo g held input.now.micros.val (frames.map (·.val)) asked more ∧
      AnsweringAt g input.now.micros.val held most (past ++ frames.map (·.val)) (owed ++ more) start.ifaceState.stack.own_last
        input.state next := by
  have laws := public_poll_step_laws p
  obtain ⟨eff, timed, cfg, synced, advance, routes, sync, last⟩ := pollBeforeEgress_first_socket_phase p.driver p.tcp p.udp run
  obtain ⟨_, at0⟩ := rest.begun advance routes sync
  have received {isIp acquiring received s s' dev' set set' m'}
      (rx : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp s eff start.dev set = ok (received, s', dev', set'))
      (medium : acquiring = false → isIp = true) (at_ : AnsweringAt g eff.micros.val held most past owed start.ifaceState.stack.own_last
        ⟨s, start.dev, set⟩ m')
      (trace : RxDeviceTrace p.driver eff start.dev frames dev') :
      ∃ asked more next, AnswersTo g held eff.micros.val (frames.map (·.val)) asked more ∧
        AnsweringAt g eff.micros.val held most (past ++ frames.map (·.val)) (owed ++ more) start.ifaceState.stack.own_last
          ⟨s', dev', set'⟩ next :=
    receive_answers ((receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp eff s start.dev set false
      (received, s', dev', set')).1 rx) medium at_ trace plain errors few
  cases last with
  | regular pull rx last =>
    have isIp := (pollBeforeEgress_medium_and_isIp run).2.1
    obtain ⟨_, at1⟩ := at0.pull pull
    obtain ⟨asked, more, _, answers, at2⟩ := received rx
      (fun _ => isIp.trans (by rw [rest.reached.lower.medium.trans rest.bare]; rfl)) at1 trace
    obtain ⟨next, at3⟩ := at2.pull last
    exact ⟨at2.link_rests last, asked, more, next, answers, at3⟩
  | bootstrap refresh pull prepare enter rx leave last =>
    obtain ⟨-, _, at1⟩ := at0.bootstrap refresh pull prepare
    obtain ⟨_, at2⟩ := at1.acquiring enter
    obtain ⟨asked, more, _, answers, at3⟩ := received rx nofun at2 trace
    obtain ⟨_, at4⟩ := at3.acquiring leave
    obtain ⟨next, at5⟩ := at4.pull last
    exact ⟨at4.link_rests last, asked, more, next, answers, at5⟩

theorem egress_answers {eff : fictionet_core.Time} {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool}
    {entry mid out : p.State} {answer : iface.PollResult} (rest : StillOwes g most owed start m)
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp start eff timed cfg synced isIp entry mid changed swept answer out) :
    LinkAtRest entry ∧ ∃ next, AnsweringAt g eff.micros.val held most past owed start.ifaceState.stack.own_last entry next := by
  obtain ⟨last, dev, set⟩ := entry
  obtain rfl : dev = start.dev := run.device
  have begun {set} := rest.begun (synced := set) run.advance run.routes
  cases run.entered with
  | matched same pull =>
    obtain ⟨_, at_⟩ := begun (.matched same)
    exact ⟨at_.link_rests pull, at_.pull pull⟩
  | regular other none_ sync pull =>
    obtain ⟨_, at_⟩ := begun (.regular other none_ sync)
    exact ⟨at_.link_rests pull, at_.pull pull⟩
  | acquiring other some_ test sync refresh pull prepare =>
    obtain ⟨_, at_⟩ := begun (.bootstrap other some_ test sync)
    exact at_.bootstrap refresh pull prepare

#print axioms poll_answers
#print axioms egress_answers

end StackAccept
