import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollNetTraceIpSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls

/-! # The native states along the steps of the egress loop

`EgressWalk p isIp now Rel`: a relation between two native states, of the interface and the sockets, that each part of the
egress loop keeps. Then it holds from the start of the loop to the state that each step starts with, and to the one that
a transport's step returned (`EgressSteps.along`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time}
  {steps a b : List (IpStepMade p.ip p.TransportTurn)} {Rel : p.Iface × p.Sockets → p.Iface × p.Sockets → Prop}

/-- The interface and the sockets of a native state. -/
abbrev EgressState.held {m : Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
    (s : EgressState m im D TM UM TE UE B G C O U P Rows Addr) :
    ifaceOn! m im × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr := (s.ifaceState, s.sockets)

structure EgressWalk (p : PublicProfile) (isIp : Bool) (now : fictionet_core.Time)
    (Rel : p.Iface × p.Sockets → p.Iface × p.Sockets → Prop) : Prop where
  trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c
  /-- A change of what the interface counts of its turns and its frames, and one of the sockets that leaves the host of TCP. -/
  counted : ∀ {face : p.Iface} {local_turns : U8} {sent : Bool} {set set' : p.Sockets},
    set'.tcp.host = set.tcp.host → Rel (face, set) ({ face with local_turns, stack.sent := sent }, set')
  lower_step : ∀ {face : p.Iface} {stack : stackOn! p.link p.ip} {set : p.Sockets} {dev dev' : p.D} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver face.stack now dev = ok (went, stack, dev') →
      Rel (face, set) ({ face with stack }, set)
  /-- The clocks are set before the transports' turn between two frames. -/
  clocks : ∀ {s start : p.State}, BetweenClocked s start → Rel s.held start.held
  between : ∀ {s : p.State}, Rel s.held s.gaveBetween.held
  /-- What IP owed the host itself, settled at the head of a phase. -/
  settles : ∀ {s settled : p.State}, PhaseSettles p.tcp p.udp s settled → Rel s.held settled.held
  tcp_step : ∀ {s after : p.State} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Rel s.held after.held
  udp_step : ∀ {s after : p.State} {went : iface.Went},
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Rel s.held after.held
  tcp_turn : ∀ {s after : p.State} {may before changed : Bool} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets may before =
      ok (went, after.ifaceState, after.dev, after.sockets, changed) → Rel s.held after.held
  udp_turn : ∀ {s after : p.State} {due before changed : Bool} {went : iface.Went},
    iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due before =
      ok (went, after.ifaceState, after.dev, after.sockets, changed) → Rel s.held after.held
  turn : ∀ {s after : p.State} {one due may before changed : Bool} {went : iface.Went},
    iface.egress.InterfaceOf.turn isIp one p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, may) before =
      ok (went, after.ifaceState, after.dev, after.sockets, changed) → Rel s.held after.held
  round : ∀ {udpEmpty tcpIdle : Bool} {s : p.State} {before : Bool} {advance : EgressAdvance p.State},
    egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before = ok advance →
      Rel s.held (EgressStepsKeep.reached advance).held
  phase : ∀ {udpEmpty tcpIdle : Bool} {s out : p.State} {before changed resume : Bool},
    PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume → Rel s.held out.held
  pull : ∀ {face face' : p.Iface} {set set' : p.Sockets} {quiet : Bool},
    iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp face set = ok (quiet, face', set') → Rel (face, set) (face', set')

/-- What the calls that send keep of Link, the loop keeps. -/
theorem LinkSends.walk {Kept : U64 → p.link.State → Prop} (K : LinkSends Kept) :
    EgressWalk p isIp now fun a b => Kept a.1.stack.last_now a.1.stack.link → Kept b.1.stack.last_now b.1.stack.link where
  trans first second := second ∘ first
  counted _ := id
  lower_step := K.steps.lower_step (tcp := p.tcp) (udp := p.udp)
  clocks := K.steps.clocks (driver := p.driver) (now := now) (tcp := p.tcp) (udp := p.udp)
  between := id
  settles := fun {s _} ⟨settles⟩ => K.steps.settle (driver := p.driver) (now := now) (dev := s.dev) (.of_due settles)
  tcp_step := K.steps.tcp_step
  udp_step := K.steps.udp_step
  tcp_turn := K.steps.tcpTurn
  udp_turn := K.steps.udpTurn
  turn := K.steps.turn
  round := K.steps.round
  phase := K.steps.phase
  pull := pull_phase_keeps_link K.pull

/-- No step took a frame. `Rel` holds from `s` to the native states that each step started with, and to those that a
transport's step returned. -/
def TurnsAlong (Rel : p.Iface × p.Sockets → p.Iface × p.Sockets → Prop) (s : p.Iface × p.Sockets)
    (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop :=
  ∀ step ∈ steps, (∀ octets turn, step.kind ≠ .frame octets turn) ∧
    (∀ turn, step.kind.states = some turn → Rel s (turn.iface, turn.sockets)) ∧
    ∀ turn, step.kind.turn = some turn → Rel s (turn.nextIface, turn.nextSockets)

namespace TurnsAlong

variable {s : p.Iface × p.Sockets}

theorem append (first : TurnsAlong Rel s a) (second : TurnsAlong Rel s b) : TurnsAlong Rel s (a ++ b) :=
  List.forall_mem_append.mpr ⟨first, second⟩

theorem when {asked : Prop} {made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (steps_ : StepsWhen asked made steps) (one : asked → made steps → TurnsAlong Rel s steps) : TurnsAlong Rel s steps := by
  by_cases yes : asked
  · exact one yes (steps_.1 yes)
  · rw [steps_.2 yes]; exact fun _ mem => nomatch mem

end TurnsAlong

namespace EgressWalk

theorem still (walk : EgressWalk p isIp now Rel) (s : p.Iface × p.Sockets) : Rel s s := walk.counted rfl

theorem after (walk : EgressWalk p isIp now Rel) {s start : p.Iface × p.Sockets} (kept : TurnsAlong Rel s steps)
    (before : Rel start s) : TurnsAlong Rel start steps := fun step mem =>
  let ⟨frame, starts, ends⟩ := kept step mem
  ⟨frame, fun turn is => walk.trans before (starts turn is), fun turn is => walk.trans before (ends turn is)⟩

theorem lower (walk : EgressWalk p isIp now Rel) {s out : p.State} {went : iface.Went}
    (ran : lowerFrame p.driver now s = ok (went, out)) : Rel s.held out.held := by
  obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj same
  exact walk.lower_step step

theorem transports (walk : EgressWalk p isIp now Rel) {s out : p.State} {went : iface.Went}
    (ran : transportsFirst isIp p.driver now p.tcp p.udp s = ok (went, out)) : Rel s.held out.held := by
  unfold transportsFirst at ran
  split at ran
  · exact between_keeps (Holds := fun t => Rel s.held t.held) (Turn := fun t => Rel s.held t.held) ran (walk.still _) walk.clocks
      (fun before _ turned => walk.trans before (walk.turn turned))
      (fun before => walk.trans before walk.between) id
  · cases Library.ok_inj ran; exact walk.still _

theorem step (walk : EgressWalk p isIp now Rel) {s out : p.State} {went : iface.Went}
    (ran : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) : Rel s.held out.held := by
  obtain ⟨⟨gave, _⟩, first, ran⟩ := Library.bind_ok_inv ran
  have turned := walk.transports first
  cases gave with
  | Nothing => exact walk.trans turned (walk.lower ran)
  | _ => cases Library.ok_inj ran; exact turned

theorem drain (walk : EgressWalk p isIp now Rel) {s out : p.State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed) : Rel s.held out.held := by
  induction run with
  | idle ran | stop ran => exact walk.step ran
  | dropped ran _ _ ih | sent ran _ ih => exact walk.trans (walk.step ran) ih

theorem rounds (walk : EgressWalk p isIp now Rel) {s out : p.State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) s before out changed ended) :
    Rel s.held out.held := by
  induction run with
  | stop done => exact walk.round done
  | next advanced _ ih => exact walk.trans (walk.round advanced) ih

end EgressWalk

private theorem PullSteps.along {s : stackOn! p.link p.ip} {set : p.Sockets} (made : PullSteps p s set steps)
    (from_ : p.Iface × p.Sockets) : TurnsAlong Rel from_ steps := by
  obtain ⟨_, -, rfl⟩ := made
  simp [TurnsAlong]

section

variable (walk : EgressWalk p isIp now Rel)
include walk

private theorem LowerStepMade.along {s : p.State} (made : LowerStepMade p now s steps) : TurnsAlong Rel s.held steps := by
  obtain ⟨_, _, _, _, -, -, rfl⟩ := made
  exact List.forall_mem_singleton.mpr ⟨fun _ _ => by simp, fun turn is => Option.some.inj is ▸ walk.still s.held,
    fun turn is => nomatch (is : none = some turn)⟩

private theorem TcpTurnSteps.along {may : Bool} {s : p.State} (made : TcpTurnSteps p isIp now may s steps) :
    TurnsAlong Rel s.held steps := by
  induction made with
  | last ran =>
    exact List.forall_mem_singleton.mpr
      ⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _, fun turn is => by cases is; exact walk.tcp_step ran⟩
  | sent ran _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr
      ⟨⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _, fun turn is => by cases is; exact walk.tcp_step ran⟩,
        walk.after ih (walk.trans (walk.tcp_step ran) (walk.counted rfl))⟩

private theorem UdpTurnSteps.along {due : Bool} {s : p.State} (made : UdpTurnSteps p isIp now due s steps) :
    TurnsAlong Rel s.held steps := by
  induction made with
  | last ran =>
    exact List.forall_mem_singleton.mpr
      ⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _, fun turn is => by cases is; exact walk.udp_step ran⟩
  | sent ran _ _ _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _, fun turn is => by cases is; exact walk.udp_step ran⟩,
        walk.after ih (walk.udp_step ran)⟩

private theorem TurnSteps.along {one due may changed : Bool} {start : p.State}
    (made : TurnSteps p isIp one now due may changed start steps) : TurnsAlong Rel start.held steps := by
  cases made with
  | @tcpFirst mid _ _ _ _ _ ran tcp udp =>
    refine .append (.when tcp fun _ made => made.along walk) (.when udp fun _ made => walk.after (made.along walk) ?_)
    split at ran
    · exact walk.tcp_turn ran
    · cases mid; cases Library.ok_inj ran; exact walk.still _
  | @udpFirst mid _ _ _ _ _ ran udp tcp =>
    refine .append (.when udp fun _ made => made.along walk) (.when tcp fun _ made => walk.after (made.along walk) ?_)
    split at ran
    · exact walk.udp_turn ran
    · cases mid; cases Library.ok_inj ran; exact walk.still _

private theorem BetweenSteps.along {s : p.State} (made : BetweenSteps p isIp now s steps) : TurnsAlong Rel s.held steps := by
  cases made with
  | still => simp [TurnsAlong]
  | turn _ _ _ clocked made =>
    exact List.forall_mem_cons.mpr ⟨⟨fun _ _ => by simp, fun _ is => (by cases is), fun _ is => (by cases is)⟩,
      walk.after (made.along walk) (walk.clocks clocked)⟩

private theorem DrainSteps.along {s : p.State} (made : DrainSteps p isIp now s steps) : TurnsAlong Rel s.held steps := by
  have one {s : p.State} {steps} (made : DrainStepMade p isIp now s steps) : TurnsAlong Rel s.held steps := by
    obtain ⟨_, _, _, _, first, between, lower, rfl⟩ := made
    exact .append (.when between fun _ made => made.along walk)
      (.when lower fun _ made => walk.after (made.along walk) (walk.transports first))
  induction made with
  | last _ _ made => exact one made
  | next ran _ made _ ih => exact .append (one made) (walk.after ih (walk.step ran))

private theorem RoundSteps.along {start : p.State} {before : Bool}
    (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong Rel start.held steps := by
  cases made with
  | idle => simp [TurnsAlong]
  | turn _ _ made => exact walk.after (made.along walk) (walk.counted (face := start.ifaceState) rfl)

private theorem RoundsSteps.along {start : p.State} {before : Bool}
    (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong Rel start.held steps := by
  induction made with
  | stop _ made => exact made.along walk
  | next advanced made _ ih => exact .append (made.along walk) (walk.after ih (walk.round advanced))

private theorem UntilBlockedSteps.along {start : p.State} {before : Bool}
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong Rel start.held steps := by
  obtain ⟨_, _, _, _, _, drained, made, rounds, rfl⟩ := made
  exact .append (made.along walk) (.when rounds fun _ rounds => walk.after (rounds.along walk) (walk.drain drained))

private theorem PhaseSteps.along {start : p.State} {before : Bool}
    (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong Rel start.held steps := by
  obtain ⟨_, _, _, _, _, _, _, _, settles, run, first, -, -, rfl⟩ := made
  have lookups {s out : p.State} {calls} : TurnsAlong Rel s.held [lookupsStep p s out calls] :=
    List.forall_mem_singleton.mpr
      ⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _, fun turn is => nomatch (is : none = some turn)⟩
  refine List.forall_mem_cons.mpr ⟨⟨fun _ _ => by simp, fun turn is => by cases is; exact walk.still _,
    fun turn is => nomatch (is : none = some turn)⟩, walk.after (.append (first.along walk) (walk.after lookups
      (run.keeps (Rel := fun a b => Rel a.held b.held) walk.trans walk.drain walk.rounds))) (walk.settles settles)⟩

private theorem ResumeSteps.along {start : p.State} (made : ResumeSteps p isIp now start steps) :
    TurnsAlong Rel start.held steps := by
  induction made with
  | stop pulled listed _ made => exact .append (listed.along _) (walk.after (made.along walk) (walk.pull pulled))
  | again pulled listed phase made _ ih =>
    exact .append (.append (listed.along _) (walk.after (made.along walk) (walk.pull pulled)))
      (walk.after ih (walk.trans (walk.pull pulled) (walk.phase phase)))

/-- **`Rel` holds along the egress loop.** -/
theorem EgressSteps.along {start : p.State} {before : Bool}
    (made : EgressSteps p isIp udpEmpty now start before steps) : TurnsAlong Rel start.held steps := by
  obtain ⟨_, _, _, _, _, _, -, blocking, phase, resumed, rfl⟩ := made
  exact walk.after (.append (phase.along walk) (.when resumed fun _ made =>
    walk.after (made.along walk) (walk.phase blocking))) (walk.counted (face := start.ifaceState) rfl)

end

/-- No step of the loop takes a frame. -/
theorem EgressSteps.no_frames {start : p.State} {before : Bool} (made : EgressSteps p isIp udpEmpty now start before steps) :
    ∀ step ∈ steps, ∀ octets turn, step.kind ≠ .frame octets turn := fun step here =>
  (made.along (Rel := fun _ _ => True) (by constructor <;> intros <;> trivial) step here).1

end StackGlue.Poll
