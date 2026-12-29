import Http1Engine.Effect.Http1.Command
import Http1Engine.Effect.Http1.Emit
import Http1Engine.Effect.Http1.New
import Http1Engine.Effect.Http1.GiveDown
import Http1Engine.Effect.Http1.Send
import Http1Engine.Effect.Http1.SettleLoop
import Http1Engine.Effect.Http1.TakeBelow
import Http1Engine.Effect.Http1.Time
import Http1Engine.Effect.Http1.Unpark
import FictionetEngineHttp1.Groups.Http1_give_above
import FictionetEngineHttp1.Groups.Http1_give_below
import FictionetEngineHttp1.Groups.Http1_step
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- Both queues hold their items in order within the allocated slots. -/
def RetryQueues (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  (∃ events, QueueProofs.Holds s.user events) ∧ (∃ writes, QueueProofs.Holds s.wire writes)

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem new_retryQueues {opened : fictionet_core.Time} {config : Config} {server : Bool} {knowledge : K} {clock : C}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config server knowledge clock =
      ok (some s)) : RetryQueues s := by
  cases (Http1EngineRuns.http1_new_iff aR aM cB hH kK cC opened config server knowledge clock _).mp made with
  | unfit _ none | noDecoder _ _ none => cases none
  | created _ _ _ _ _ _ _ _ _ _ wire _ user initial same fields =>
    have eq := Option.some.inj same
    subst initial
    obtain ⟨_, userNew, userHeld⟩ := QueueProofs.new_spec (Event B) USER
    obtain ⟨_, wireNew, wireHeld⟩ := QueueProofs.new_spec (Wire B) WIRE
    rw [RetryQueues, fields.user_eq, fields.wire_eq,
      Result.ok_injective (user.symm.trans userNew), Result.ok_injective (wire.symm.trans wireNew)]
    exact ⟨⟨[], userHeld⟩, ⟨[], wireHeld⟩⟩

theorem pop_queue_holds {T : Type} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {item : Option T} (held : ∃ items, QueueProofs.Holds q items)
    (popped : fictionet_core.queue.Queue.pop q = ok (item, q')) :
    ∃ items, QueueProofs.Holds q' items := by
  obtain ⟨items, held⟩ := held
  obtain ⟨after, pop, afterHeld⟩ := QueueProofs.pop_spec q items held
  have eq := (Prod.mk.inj (Result.ok_injective (pop.symm.trans popped))).2
  exact ⟨items.tail, eq ▸ afterHeld⟩

theorem give_above_retryQueues {out : Option (Event B)} (held : RetryQueues s)
    (run : Http1.give_above aR aM cB hH kK cC s = ok (out, next)) : RetryQueues next := by
  unfold Http1.give_above at run
  obtain ⟨⟨item, q⟩, popped, run⟩ := bind_eq_ok.mp run
  have userHeld := pop_queue_holds held.1 popped
  have keepUnpark (unpark : rules.Http1.unpark aR aM cB hH kK cC { s with user := q } = ok next) :
      RetryQueues next := by
    cases (Http1EngineRuns.unpark_iff aR aM cB hH kK cC _ _).mp unpark with
    | dec _ _ _ eq | zero _ eq => subst next; exact ⟨userHeld, held.2⟩
  cases item with
  | none =>
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    subst next
    exact ⟨userHeld, held.2⟩
  | some event =>
    cases event
    case' EndMessage number trailers =>
      change (if trailers > 0#usize then
          (do
            let after ← rules.Http1.unpark aR aM cB hH kK cC { s with user := q }
            ok (some (Event.EndMessage (B := B) number trailers), after))
        else ok (some (Event.EndMessage (B := B) number trailers), { s with user := q })) = _ at run
      split at run
    all_goals
      first
      | obtain ⟨after, unpark, read⟩ := bind_eq_ok.mp run
        have same := (Prod.mk.inj (Result.ok_injective read)).2
        subst after
        exact keepUnpark unpark
      | obtain ⟨_, _, read⟩ := bind_eq_ok.mp run
        obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
        have same := (Prod.mk.inj (Result.ok_injective read)).2
        subst next
        exact ⟨userHeld, held.2⟩
      | have same := (Prod.mk.inj (Result.ok_injective run)).2
        subst next
        exact ⟨userHeld, held.2⟩

theorem give_below_retryQueues {out : Option (fictionet_interface_byte_stream.Command B)}
    (held : RetryQueues s) (run : Http1.give_below aR aM cB hH kK cC s = ok (out, next)) :
    RetryQueues next := by
  have down := (Http1EngineRuns.give_down_iff aR aM cB hH kK cC s next out).mp run
  cases down with
  | empty _ _ same | octetsSplit _ _ _ _ _ _ _ _ _ _ _ _ _ same =>
    subst next
    exact held
  | octetsWhole _ _ _ _ _ _ _ _ _ _ popped _ same
  | finish _ _ _ popped _ same | close _ _ _ popped _ same =>
    subst next
    exact ⟨held.1, pop_queue_holds held.2 popped⟩

private theorem time_retryQueues {now : fictionet_core.Time} (held : RetryQueues s)
    (run : rules.Http1.time aR aM cB hH kK cC s now = ok next) : RetryQueues next := by
  rw [Http1EngineRuns.http1_time_eq, ok_eq_ok] at run
  subst next
  split <;> exact held

private theorem receive_stream_retryQueues {event : fictionet_interface_byte_stream.Event B}
    (held : RetryQueues s) (run : rules.Http1.receive_stream aR aM cB hH kK cC s event = ok next) :
    RetryQueues next := by
  cases (Http1EngineRuns.http1_take_below_iff aR aM cB hH kK cC s next event).mp run <;>
    subst next <;> exact held

section Advance

variable (advanceKeeps : ∀ {before after : Http1 B H K C HEAD LINES PENDING USER WIRE} {did},
  RetryQueues before → rules.Http1.advance aR aM cB hH kK cC before = ok (did, after) →
    RetryQueues after)

include advanceKeeps

private theorem settle_retryQueues {did : Bool} (held : RetryQueues s)
    (run : Http1.settle aR aM cB hH kK cC s = ok (did, next)) : RetryQueues next := by
  rw [Http1EngineLengthBody.settle_eq] at run
  let preserves (before : Http1 B H K C HEAD LINES PENDING USER WIRE) (_ : Nat) (_ : Bool)
      (after : Http1 B H K C HEAD LINES PENDING USER WIRE) := RetryQueues before → RetryQueues after
  obtain ⟨_, turns, kinds⟩ := Http1EngineLengthBody.settle_loop_run aR aM cB hH kK cC preserves id
    (fun _ _ _ read good => advanceKeeps good read) s false _ run
  change Http1EngineLengthBody.Run preserves s _ next at turns
  clear run kinds
  induction turns with
  | nil => exact held
  | cons keep _ ih => exact ih (keep held)

theorem step_retryQueues_of_advance {now : fictionet_core.Time} {did : Bool} (held : RetryQueues s)
    (run : Http1.step aR aM cB hH kK cC s now = ok (did, next)) : RetryQueues next := by
  unfold Http1.step at run
  obtain ⟨_, tick, settle⟩ := bind_eq_ok.mp run
  exact settle_retryQueues aR aM cB hH kK cC advanceKeeps (time_retryQueues aR aM cB hH kK cC held tick) settle

theorem take_below_retryQueues_of_advance {now : fictionet_core.Time}
    {event : fictionet_interface_byte_stream.Event B} {answer : core.result.Result Unit _}
    (held : RetryQueues s) (run : Http1.take_below aR aM cB hH kK cC s now event = ok (answer, next)) :
    RetryQueues next := by
  unfold Http1.take_below at run
  obtain ⟨room, _, run⟩ := bind_eq_ok.mp run
  cases room with
  | false =>
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    subst next
    exact held
  | true =>
    obtain ⟨_, tick, run⟩ := bind_eq_ok.mp run
    obtain ⟨_, received, run⟩ := bind_eq_ok.mp run
    obtain ⟨⟨_, after⟩, settle, done⟩ := bind_eq_ok.mp run
    have same := (Prod.mk.inj (Result.ok_injective done)).2
    subst after
    have timed := time_retryQueues aR aM cB hH kK cC held tick
    have queued := receive_stream_retryQueues aR aM cB hH kK cC timed received
    exact settle_retryQueues aR aM cB hH kK cC advanceKeeps queued settle

end Advance

theorem take_above_retryQueues_of_command {now : fictionet_core.Time} {command : Command B H}
    {answer : core.result.Result Unit (CommandRefused B H)} (held : RetryQueues s)
    (commandKeeps : ∀ {before after : Http1 B H K C HEAD LINES PENDING USER WIRE},
      RetryQueues before → rules.Http1.command aR aM cB hH kK cC before command = ok after →
        RetryQueues after)
    (run : Http1.take_above aR aM cB hH kK cC s now command = ok (answer, next)) : RetryQueues next := by
  unfold Http1.take_above at run
  obtain ⟨room, _, run⟩ := bind_eq_ok.mp run
  cases room with
  | false =>
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    subst next
    exact held
  | true =>
    obtain ⟨short, _, run⟩ := bind_eq_ok.mp run
    cases short with
    | some _ =>
      have same := (Prod.mk.inj (Result.ok_injective run)).2
      subst next
      exact held
    | none =>
      obtain ⟨_, tick, run⟩ := bind_eq_ok.mp run
      obtain ⟨after, called, done⟩ := bind_eq_ok.mp run
      have same := (Prod.mk.inj (Result.ok_injective done)).2
      subst after
      exact commandKeeps (time_retryQueues aR aM cB hH kK cC held tick) called

private theorem push_holds {T : Type} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {item : T} {answer : core.result.Result Unit T} (held : ∃ items, QueueProofs.Holds q items)
    (pushed : fictionet_core.queue.Queue.push q item = ok (answer, q')) :
    ∃ items, QueueProofs.Holds q' items := by
  obtain ⟨items, held⟩ := held
  obtain ⟨_, after, push, outcome⟩ := QueueProofs.push_spec q items held item
  have same := (Prod.mk.inj (Result.ok_injective (push.symm.trans pushed))).2
  subst after
  rcases outcome with ⟨_, _, afterHeld⟩ | ⟨_, _, rfl⟩
  · exact ⟨items ++ [item], afterHeld⟩
  · exact ⟨items, held⟩

theorem send_retryQueues {wire : Wire B} (held : RetryQueues s)
    (run : rules.Http1.send aR aM cB hH kK cC s wire = ok next) : RetryQueues next := by
  cases (Http1EngineRuns.send_iff aR aM cB hH kK cC s next wire).mp run with
  | front _ _ same => subst next; exact held
  | queued _ _ _ _ pushed same | overrun _ _ _ _ _ pushed same =>
    subst next
    exact ⟨held.1, push_holds held.2 pushed⟩

theorem emit_retryQueues {event : Event B} (held : RetryQueues s)
    (run : rules.Http1.emit aR aM cB hH kK cC s event = ok next) : RetryQueues next := by
  cases (Http1EngineRuns.emit_iff aR aM cB hH kK cC s next event).mp run with
  | parked _ _ _ pushed _ _ _ _ _ same | unparked _ _ _ pushed _ _ _ same
  | overrun _ _ _ _ pushed same =>
    subst next
    exact ⟨push_holds held.1 pushed, held.2⟩

theorem command_retryQueues_of_dispatch {command : Command B H} (held : RetryQueues s)
    (dispatchKeeps : ∀ {after done},
      Http1EngineRuns.CommandStepRun aR aM cB hH kK cC s after command done → RetryQueues after)
    (run : rules.Http1.command aR aM cB hH kK cC s command = ok next) : RetryQueues next := by
  cases (Http1EngineRuns.command_iff aR aM cB hH kK cC s next command).mp run with
  | dead _ emit => exact emit_retryQueues aR aM cB hH kK cC held emit
  | accepted _ dispatch => exact dispatchKeeps dispatch
  | refused _ after encoder dispatch _ emit =>
    have queued := dispatchKeeps dispatch
    exact emit_retryQueues aR aM cB hH kK cC (s := { after with encoder := encoder })
      queued emit

end Http1EnginePorts
