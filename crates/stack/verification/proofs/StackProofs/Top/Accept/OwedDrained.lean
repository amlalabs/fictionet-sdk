import StackProofs.Top.Accept.OwedTurns
import StackProofs.Top.Accept.PollSettlement
import StackProofs.Top.Accept.RecordedOrder
import StackProofs.Top.Accept.RoutesInForce
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollRefusedLoop
import StackProofs.Top.Accept.TransportsRest

/-! # A poll on bare IP sends the messages IP owes, in order

Each phase of the egress loop starts with a drain that sends them one after the other, and between two of them a transport may send
one frame. The drain goes on until none is left, until the device refuses the length of the next one, or until a
transport ends it: the device refused its frame, or it has more to ask and the loop takes the phase again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {start s out : p.State} {rest : List StackBoundary.Frame}
  {now : fictionet_core.Time} {isIp udpEmpty tcpIdle before changed : Bool} {went : iface.Went}

/-- What a poll that sends has at `s` of the messages `rest`, which IP owed at `start`. -/
def Sending (start : p.State) (rest : List StackBoundary.Frame) (s : p.State) : Prop :=
  ∃ calls left, Owing start rest calls left s.ifaceState.stack.own_last s

/-- The transports' turn that a step of the drain starts with. -/
private theorem owed_first (gave : transportsFirst isIp p.driver now p.tcp p.udp s = ok (went, out)) (here : PublicLowerState p isIp s)
    (sending : Sending start rest s) :
    PublicLowerState p isIp out ∧ Sending start rest out ∧
      (TransportsRest s → went = .Nothing ∧ TransportsRest out) := by
  unfold transportsFirst at gave
  split at gave
  next own =>
    have still := fun rests : TransportsRest s => rests.between here gave
    cases between_ran.mp gave with
    | still => exact ⟨here, sending, still⟩
    | @turn _ _ _ _ sent _ _ _ clocked turned =>
      have there := here.clocks (public_poll_step_laws p) clocked
      obtain ⟨_, _, owing⟩ := sending
      have after := (Owing.given start rest).turn there
        ⟨by cases clocked; exact own, _, _, (own ▸ owing).clocks here.1.1.choose_spec.1.lower clocked⟩ turned
      replace there := there.turn (public_poll_step_laws p) turned
      refine ⟨?_, ?_, still⟩
      · cases sent
        · exact there.below
        · exact there.gave
      · cases sent
        · obtain ⟨own, _, _, owing⟩ := after
          exact ⟨_, _, own ▸ owing⟩
        · obtain ⟨_, _, owing⟩ := after
          exact ⟨_, _, owing.at_ { owing.owes with } rfl rfl⟩
  next => cases Library.ok_inj gave; exact ⟨here, sending, fun rests => ⟨rfl, rests⟩⟩

/-- What a step of the drain, or the whole drain, leaves of the messages: none when it found nothing to send, and when the
transports have nothing to send and it stopped, none before one that the device refused. -/
private def Drained (start : p.State) (rest : List StackBoundary.Frame) (s : p.State) (went : iface.Went)
    (out : p.State) : Prop :=
  ∃ calls left, Owing start rest calls left out.ifaceState.stack.own_last out ∧ (went = .Nothing → left = []) ∧
    (TransportsRest s → TransportsRest out ∧ (went ≠ .Sent → left = [] ∨ went = .Full ∧ RefusedNext calls left))

private theorem owed_step (step : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (here : PublicLowerState p isIp s)
    (sending : Sending start rest s) : PublicLowerState p isIp out ∧ Drained start rest s went out := by
  obtain ⟨⟨first, mid⟩, gave, step⟩ := Library.bind_ok_inv step
  obtain ⟨there, ⟨_, _, owing⟩, still⟩ := owed_first gave here sending
  cases first with
  | Nothing =>
    obtain ⟨⟨_, _, _⟩, ran, same⟩ := Library.bind_ok_inv step
    cases Library.ok_inj same
    obtain ⟨_, _, -, owing, none_, refused⟩ := owing.lower there.1.1.choose_spec.1.lower.ip_reached there.1.1.choose_spec.1.lower.ready ran
    refine ⟨there.lower_step (public_poll_step_laws p) ran, _, _, owing, none_, fun rests =>
      ⟨(TransportsRest.phase _).lower rfl there.1.1.choose_spec.1.lower (still rests).2 ran, refused⟩⟩
  | _ =>
    cases Library.ok_inj step
    exact ⟨there, _, _, owing, nofun, fun ask => nomatch (still ask).1⟩

/-- **The drain.** -/
private theorem owed_drain (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed)
    (here : PublicLowerState p isIp s) (sending : Sending start rest s) :
    PublicLowerState p isIp out ∧ Drained start rest s went out := by
  induction run with
  | idle step | stop step => exact owed_step step here sending
  | dropped step _ _ ih | sent step _ ih =>
    obtain ⟨there, _, _, owing, -, asks⟩ := owed_step step here sending
    obtain ⟨there, _, _, owing, none_, refused⟩ := ih there ⟨_, _, owing⟩
    exact ⟨there, _, _, owing, none_, fun ask => refused (asks ask).1⟩

/-- Every message is sent. -/
private def AllSent (start : p.State) (rest : List StackBoundary.Frame) (s : p.State) : Prop :=
  ∃ calls, Owing start rest calls [] true s

/-- After that no step owes one again. -/
private theorem all_sent_kept (start : p.State) (rest : List StackBoundary.Frame) :
    PhaseKept p .Ip (AllSent start rest) where
  lower _ reached held ran := by
    obtain ⟨_, owing⟩ := held
    obtain ⟨_, _, fewer, owing, -⟩ := owing.any.lower reached.ip_reached reached.ready ran
    cases List.suffix_nil.mp fewer
    exact ⟨_, owing.any⟩
  tcp {_ _ _ _ went} here held ran := by
    obtain ⟨_, owing⟩ := held
    obtain ⟨_, unsent, sent⟩ := owing.tcp here ran
    by_cases is : went = .Sent
    · exact ⟨_, (sent is).any⟩
    · exact ⟨_, unsent is⟩
  udp {_ _ _ _ went} here held ran := by
    obtain ⟨_, owing⟩ := held
    obtain ⟨_, unsent, sent⟩ := owing.udp here ran
    by_cases is : went = .Sent
    · exact ⟨_, (sent is).any⟩
    · exact ⟨_, unsent is⟩
  withTcp held _ := have ⟨_, owing⟩ := held; ⟨_, owing.at_ owing.owes rfl rfl⟩
  inside here held run := have ⟨_, owing⟩ := held; ⟨_, (owing.inside here nofun run).1⟩
  clocks here held clocked := have ⟨_, owing⟩ := held; ⟨_, owing.clocks here.1.1.choose_spec.1.lower clocked⟩
  gave held := have ⟨_, owing⟩ := held; ⟨_, owing.at_ { owing.owes with } rfl rfl⟩

/-- A message to a neighbour stays one through the loop, which sets no address. -/
private theorem goes_still {m₀ : PublicModel p} (reached : PublicPollAt p start m₀) (clear : start.ifaceState.changed = false)
    (here : PublicLoopState p isIp s) (beside : apart s.ifaceState = apart start.ifaceState)
    (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f) : ∀ f ∈ rest, ToNeighbour s.ifaceState.stack.ip.host f := by
  obtain ⟨⟨_, there, -⟩, -⟩ := here
  obtain ⟨context, still, -⟩ := Prod.mk.inj beside |>.imp_right Prod.mk.inj
  have same : (ipAdmissionView s.ifaceState.stack.ip.host).addresses4 = (ipAdmissionView start.ifaceState.stack.ip.host).addresses4 :=
    (there.lower.routes_in_force (still.trans clear)).1.trans (by rw [context]; exact (reached.lower.routes_in_force clear).1.symm)
  unfold ToNeighbour at goes ⊢
  rw [same]
  exact goes

section Loop

variable {m₀ : PublicModel p} (reached : PublicPollAt p start m₀) (clear : start.ifaceState.changed = false)
  (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f)

include reached clear goes

/-- **One phase.** Messages are left only when the phase is taken again or when the device refused a frame. When the transports have
nothing to send, it was the next message that the device refused. -/
private theorem owed_phase {resume noFull : Bool}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp true udpEmpty tcpIdle s before out changed resume noFull)
    (here : PublicLoopState p true s) (sending : Sending start rest s) :
    PublicLoopState p true out ∧ ∃ calls left, Owing start rest calls left out.ifaceState.stack.own_last out ∧
      (left = [] ∨ resume = true ∨ noFull = false) ∧ (TransportsRest s → left = [] ∨ resume = false ∧ RefusedNext calls left) := by
  have laws := public_poll_step_laws p
  have begin_ {begins : p.State} (inside : PhaseSettles p.tcp p.udp s begins) : Sending start rest begins := by
    obtain ⟨_, _, owing⟩ := sending
    obtain ⟨owing', own⟩ := owing.inside here
      (fun f left => goes_still reached clear here owing.beside goes f (owing.fewer.subset left)) inside
    exact ⟨_, _, own ▸ owing'⟩
  cases phase with
  | full inside lower place settled =>
    obtain ⟨there, _, _, owing, -, refused⟩ := owed_drain lower (here.inside laws inside) (begin_ inside)
    obtain ⟨owing, own⟩ := owing.settle there.1 settled
    exact ⟨there.1.settle laws settled, _, _, own ▸ owing, .inr (.inr (Bool.eq_false_iff.mpr fun none_ =>
      have ⟨left, held⟩ := place none_
      left (there.1.no_place held))), fun ask => ((refused ((TransportsRest.phase .Ip).inside here ask inside)).2 nofun).imp_right fun ⟨_, next⟩ => ⟨rfl, next⟩⟩
  | again inside lower settled =>
    obtain ⟨there, _, _, owing, -, refused⟩ := owed_drain lower (here.inside laws inside) (begin_ inside)
    cases Library.ok_inj settled
    exact ⟨there.1, _, _, owing, .inr (.inl rfl), fun ask => ((refused ((TransportsRest.phase .Ip).inside here ask inside)).2 nofun).imp_right nofun⟩
  | ready inside lower turns settled =>
    have begun := here.inside laws inside
    obtain ⟨-, _, _, owing, none_, -⟩ := owed_drain lower begun (begin_ inside)
    cases none_ rfl
    obtain ⟨there, ⟨_, sent⟩, -⟩ := rounds_kept laws ((all_sent_kept start rest).loop rfl) turns (begun.drained laws lower)
      ⟨_, owing.any⟩
    exact ⟨there.settle laws settled, _, [], (sent.settle there settled).1.any, .inl rfl, fun _ => .inl rfl⟩

/-- The phases that are taken again. -/
private theorem owed_resume {noFull : Bool} (run : EgressResumeAnswered p.driver now p.tcp p.udp true s out noFull)
    (here : PublicLoopState p true s) (sending : Sending start rest s) :
    ∃ calls left, Owing start rest calls left out.ifaceState.stack.own_last out ∧ (left = [] ∨ noFull = false) := by
  induction run with
  | stop pulled phase =>
    obtain ⟨_, _, owing⟩ := sending
    obtain ⟨owing, own⟩ := owing.pull pulled
    obtain ⟨-, _, _, owing, all, -⟩ := owed_phase reached clear goes phase (here.pull_phase (public_poll_step_laws p) pulled)
      ⟨_, _, own ▸ owing⟩
    exact ⟨_, _, owing, all.imp_right (·.resolve_left nofun)⟩
  | again pulled phase _ ih =>
    obtain ⟨_, _, owing⟩ := sending
    obtain ⟨owing, own⟩ := owing.pull pulled
    obtain ⟨there, _, _, owing, -⟩ := owed_phase reached clear goes phase (here.pull_phase (public_poll_step_laws p) pulled)
      ⟨_, _, own ▸ owing⟩
    obtain ⟨_, _, owing, all⟩ := ih there ⟨_, _, owing⟩
    exact ⟨_, _, owing, all.imp_right fun refused => by simp [refused]⟩

omit reached clear goes in
/-- Once all are sent the rest of the loop owes none. -/
private theorem all_sent_carried (start : p.State) (rest : List StackBoundary.Frame) :
    LoopCarries p true now (fun _ => AllSent start rest) (fun _ => AllSent start rest) where
  phase _ _ := (all_sent_kept start rest).loop rfl
  ended here held settled := have ⟨_, owing⟩ := held; ⟨_, (owing.settle here settled).1⟩
  again _ held pulled := have ⟨_, owing⟩ := held; ⟨_, (owing.pull pulled).1⟩

private theorem owed_loop_on {noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp true udpEmpty start out before changed noFull)
    (here : PublicLoopState p true start) (owes : BareOwes rest start.ifaceState.stack) :
    ∃ calls left, Owing start rest calls left out.ifaceState.stack.own_last out ∧ (left = [] ∨ noFull = false) ∧
      (TransportsRest start → RefusedNext calls left) := by
  have begun : Sending start rest start.begun := ⟨_, _, (Owing.begun owes).at_ { owes with } rfl rfl⟩
  cases run with
  | once _ phase =>
    obtain ⟨-, _, _, owing, all, ask⟩ := owed_phase reached clear goes phase here.begun begun
    exact ⟨_, _, owing, all.imp_right (·.resolve_left nofun), fun none_ => (ask ⟨none_.tcp, none_.udp⟩).elim .inl And.right⟩
  | resumed _ phase tail =>
    obtain ⟨there, _, left, owing, -, ask⟩ := owed_phase reached clear goes phase here.begun begun
    by_cases all : left = []
    · subst all
      obtain ⟨-, ⟨_, owing⟩, -⟩ := tail.keeps (public_poll_step_laws p) (all_sent_carried start rest) there ⟨_, owing.any⟩
      exact ⟨_, [], owing.any, .inl rfl, fun _ => .inl rfl⟩
    · obtain ⟨_, _, owing, some_⟩ := owed_resume reached clear goes tail there ⟨_, _, owing⟩
      exact ⟨_, _, owing, some_.imp_right fun refused => by simp [refused], fun none_ => nomatch ((ask ⟨none_.tcp, none_.udp⟩).resolve_left all).1⟩

end Loop

/-- **The egress loop on bare IP**, for the entries that the recording device leaves. Of the messages owed when it started none is
left when the device refused no frame, and none before the first that it refused when the transports had nothing to send. While any is left
the frames of the transports go in turns with the others. -/
theorem owed_loop {m : PublicModel p} (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty start out before changed)
    (reached : PublicPollAt p start m) (synced : PublicSynced p start m) (clear : start.ifaceState.changed = false)
    (rests : LinkAtRest start) (owes : BareOwes rest start.ifaceState.stack)
    (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f) :
    ∃ entries calls, PublicDeviceOrder p.driver start.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (start.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ left, SendsOwed rest calls left ∧ BareOwes left out.ifaceState.stack ∧ (left = [] ∨ refusedIn calls ≠ []) ∧
        (TransportsRest start → RefusedNext calls left) ∧
        (left = [] ∨ ∀ past, InTurns start.ifaceState.stack.own_last past →
          InTurns out.ifaceState.stack.own_last (past ++ wroteIn calls)) := by
  obtain ⟨_, -, entries, -, -, -, -, -, again⟩ := egress_loop_answered run
  obtain ⟨_, answered, _, _, order, -, -, full, -⟩ := egress_loop_answered (again [])
  have here : PublicLoopState p.recording true (start.recorded []) :=
    ⟨⟨m.recording, reached.recording [], synced, congrArg isIpMediumBool (owes.link.medium.symm.trans reached.lower.medium)⟩, rests⟩
  obtain ⟨_, left, ⟨⟨_, native⟩, ⟨sent, all, wrote⟩, owes, turns, -⟩, refused, next⟩ :=
    owed_loop_on (p := p.recording) (start := start.recorded []) (reached.recording []) clear goes answered here owes
  obtain ⟨_, _, same, shown, -, -, refusals'⟩ := recorded_order order
  cases same
  obtain ⟨_, plain, same, order, -, writes, refusals⟩ := recorded_order native
  cases same
  rw [← writes] at wrote turns
  refine ⟨entries, plain, order, again, left, ⟨sent, all, wrote⟩, owes, refused.imp_right fun some_ none_ => ?_,
    fun ask => by unfold RefusedNext; rw [refusals]; exact next ⟨ask.tcp, ask.udp⟩, turns⟩
  rw [(deviceLists_unique order shown).2.2, refusals', none_refused, full, some_] at none_
  cases none_

#print axioms owed_loop

end StackAccept
