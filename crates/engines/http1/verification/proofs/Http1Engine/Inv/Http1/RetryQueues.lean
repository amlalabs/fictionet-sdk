import Http1Engine.Effect.Http1.New
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- Both queues hold their items in order within the allocated slots. -/
def RetryQueues (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  (∃ events, QueueProofs.Holds s.user events) ∧ (∃ writes, QueueProofs.Holds s.wire writes)

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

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

end Http1EnginePorts
