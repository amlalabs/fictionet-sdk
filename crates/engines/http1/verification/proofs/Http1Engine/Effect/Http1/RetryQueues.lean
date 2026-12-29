import Http1Engine.Effect.Http1.New
import Http1Engine.Effect.Http1.GiveDown
import Http1Engine.Effect.Http1.Unpark
import FictionetEngineHttp1.Groups.Http1_give_above
import FictionetEngineHttp1.Groups.Http1_give_below
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- Both queues hold their items in order within the allocated slots. -/
def RetryQueues (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  (∃ events, QueueProofs.Holds s.user events) ∧ (∃ writes, QueueProofs.Holds s.wire writes)

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem new_retryQueues {config : Config} {server : Bool} {knowledge : K} {clock : C}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server knowledge clock =
      ok (some s)) : RetryQueues s := by
  cases (Http1EngineRuns.http1_new_iff aR aM cB hH kK cC config server knowledge clock _).mp made with
  | unfit _ none | noDecoder _ _ none => cases none
  | created _ _ _ _ _ _ _ _ _ _ wire _ user initial same fields =>
    have eq := Option.some.inj same
    subst initial
    obtain ⟨_, userNew, userHeld⟩ := QueueProofs.new_spec (Event B) USER
    obtain ⟨_, wireNew, wireHeld⟩ := QueueProofs.new_spec (Wire B) WIRE
    rw [RetryQueues, fields.user_eq, fields.wire_eq,
      Result.ok_injective (user.symm.trans userNew), Result.ok_injective (wire.symm.trans wireNew)]
    exact ⟨⟨[], userHeld⟩, ⟨[], wireHeld⟩⟩

private theorem pop_holds {T : Type} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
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
  have userHeld := pop_holds held.1 popped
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
    exact ⟨held.1, pop_holds held.2 popped⟩

end Http1EnginePorts
