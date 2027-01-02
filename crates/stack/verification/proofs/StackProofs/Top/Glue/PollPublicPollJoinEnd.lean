import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinSent

/-! # The end of a phase, with its steps

The lookups have their turn, in one step that sends nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What holds between two rounds, besides the state. -/
structure PublicInLoop (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) : Prop where
  synced : PublicSynced p state m
  medium : isIp = isIpMediumBool m.base.medium

/-- The same in a phase, where nothing that IP owes is for the host itself. -/
structure PublicInPhase (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) : Prop
    extends PublicInLoop p isIp state m where
  settled : InsideSettled state.ifaceState.stack

theorem PublicAtTurn.inPhase {isIp : Bool} {state : p.State} {m : PublicModel p} (turn : PublicAtTurn p isIp state m) :
    PublicInPhase p isIp state m := ⟨⟨turn.synced, turn.medium⟩, turn.ready.settled⟩

/-- A step of the stack and the device keeps what the loop knows of the sockets. -/
theorem PublicInLoop.keep {isIp : Bool} {a b : p.State} {m next : PublicModel p}
    (here : PublicInLoop p isIp a m) (sockets : b.sockets = a.sockets) (base : next.base = m.base) : PublicInLoop p isIp b next :=
  ⟨by unfold PublicSynced; rw [sockets, base]; exact here.synced, by rw [base]; exact here.medium⟩

/-- A step with native states that is no transport's starts with the model of the state it started from. -/
theorem state_stands {start : p.State} {face : p.Iface} {set : p.Sockets} {step : IpStepMade p.ip p.TransportTurn}
    {m next : PublicModel p} (at_ : PublicPollAt p start m)
    (states : step.kind.states = some ⟨start.ifaceState, start.sockets, face, set⟩) (other : step.kind.turn = none)
    (settled : ∀ turn, step.kind = .lower turn → InsideSettled turn.iface.stack) (sent : PublicSentBy m next [step])
    (unasked : PublicUnasked m next) :
    PublicStepRow.Stands ⟨step, m, next⟩ where
  starts _ is_ := Option.some.inj (states.symm.trans is_) ▸ ⟨start.dev, at_⟩
  transport _ is_ := nomatch other.symm.trans is_
  alone _ is_ := nomatch other.symm.trans (congrArg IpStepKind.turn is_)
  inside _ is_ := nomatch other.symm.trans is_
  gave _ is_ := nomatch other.symm.trans (congrArg IpStepKind.turn is_)
  tcp _ is_ := nomatch other.symm.trans is_
  settled
  sent
  took _ _ is_ := by rw [is_] at states; cases states
  still plain := nomatch states.symm.trans (IpStepKind.states_of_plain plain)
  unasked _ := unasked

variable {now : fictionet_core.Time} {m : PublicModel p}

/-- A turn of the lookups is one step, which sends nothing. -/
private theorem lookups_sent {start out : p.State} {calls : List (IpCallAt p.ip)} {e : PublicModel p → Prop}
    (at_ : PublicPollAt p start m)
    (ran : PublicPollRan p start out m (PublicNoDevice start out) fun next => e next ∧ PublicNoneSent m next)
    (chain : IpCallsRan calls start.ifaceState.stack.ip out.ifaceState.stack.ip) (idle : ∀ call ∈ calls, call.Idle)
    (keep : ∀ (next : PublicModel p) owed, e next → e { next with owed := owed }) :
    PublicSent p now start out m (· = [lookupsStep p start out calls]) e :=
  .quiet (PublicPollRan.idle_ at_ ran (by rwa [ipCallsOf_one]) (by rwa [ipCallsOf_one]) rfl keep
    fun saw _ unasked units sent unsent => ⟨_, rfl,
      .one saw.follows (state_stands at_ rfl rfl (fun _ is_ => by cases is_) sent unasked)
      (.inl (NoFrameCame.noDevice.unread saw.device saw.frames)),
      .none units (by rw [saw.follows.ended]; exact List.prefix_append ..) (at_.accepted_grows saw.there saw.follows) unsent
        (by simp)⟩)

variable (laws : PublicPollStepLaws p)

include laws

/-- TCP's two calls for the text it holds back, where its deadline has come. -/
private theorem TextWaits.step {mid out : p.State} (waits : TextWaits p.tcp mid out) :
    PublicSyncedStep p PublicNoneSent mid out := by
  cases waits with
  | early => exact fun m at_ synced => .still at_ ⟨synced, PublicBookStill.sent .same⟩
  | ran _ waits timers => exact .then .trans (laws.textWaits waits).sent (laws.runTimers timers).sent

/-- **What a phase does last**, with its step. -/
theorem public_end_sent {isIp : Bool} {start out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (run : ended.settle p.tcp p.udp start marked = ok (answer, out)) (at_ : PublicPollAt p start m)
    (here : PublicInLoop p isIp start m) :
    PublicSent p now start out m (fun steps => ∃ calls, ended.ipCalls p.udp start = ok calls ∧ steps = [lookupsStep p start out calls])
      (PublicInLoop p isIp out) := by
  obtain ⟨calls, listed, chain⟩ := EgressEnd.settle_calls run
  obtain ⟨_, _, taken, -, turn, last⟩ := EgressEnd.settle_ran run
  have ran : PublicSyncedStep p PublicNoneSent start out := by
    refine .then .trans (laws.place taken) ?_
    obtain ⟨-, waits⟩ | ⟨-, rfl⟩ := last
    · exact .then .trans (laws.lookups turn) (waits.step laws)
    · exact laws.lookups turn
  refine (lookups_sent at_ ((ran m at_ here.synced).weaken (fun _ h => h) fun _ base _ h =>
      ⟨PublicInLoop.mk h.1 (by rw [base]; exact here.medium), h.2⟩) chain (fun call among => ?_)
    fun _ _ h => ⟨h.synced, h.medium⟩).map fun _ same => ⟨calls, listed, same⟩
  obtain rfl | ⟨_, rfl⟩ := EgressEnd.ipCalls_told listed
  · cases among
  · obtain rfl := List.mem_singleton.mp among
    exact IpOp.plain.idle trivial

end StackGlue.Poll
