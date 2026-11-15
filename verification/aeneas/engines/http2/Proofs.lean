import Http2Engine
import Spec

open Aeneas Aeneas.Std Result
open http2_engine

namespace Http2Proofs

def state : http2.State → Http2Spec.State
  | .Idle => .idle
  | .ReservedLocal => .reservedLocal
  | .ReservedRemote => .reservedRemote
  | .Open => .opened
  | .HalfClosedLocal => .halfClosedLocal
  | .HalfClosedRemote => .halfClosedRemote
  | .Closed => .closed

def direction : http2.Direction → Http2Spec.Direction
  | .Send => .send
  | .Receive => .receive

def message : http2.Message → Http2Spec.Message
  | .Headers flag => .headers flag
  | .Data flag => .data flag
  | .PushPromise _ => .promise
  | .Reset => .reset
  | .Priority => .priority
  | .WindowUpdate => .window

theorem active_exact (s : http2.State) :
    http2.active s = ok (decide (Http2Spec.Active (state s))) := by
  cases s <;> rfl

theorem end_exact (s : http2.State) (d : http2.Direction) (flag : Bool) :
    ∃ next, http2.end s d flag = ok next ∧
      state next = Http2Spec.Finish (state s) (direction d) flag := by
  cases flag <;> cases s <;> cases d <;> exact ⟨_, rfl, rfl⟩

theorem transition_refines (s : http2.State) (d : http2.Direction)
    (m : http2.Message) (next : http2.State)
    (h : http2.transition s d m = ok (.Ok next)) :
    Http2Spec.Step (state s) (direction d) (message m) (state next) := by
  cases m with
  | Headers flag =>
    cases flag <;> cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message]
    all_goals subst next
    all_goals first
      | exact Http2Spec.Step.openHeaders _ _
      | exact Http2Spec.Step.localHeaders _
      | exact Http2Spec.Step.remoteHeaders _
      | exact Http2Spec.Step.closedHeaders _
      | apply Http2Spec.Step.headers; simp
  | Data flag =>
    cases flag <;> cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message]
    all_goals subst next
    all_goals first
      | exact Http2Spec.Step.closedData _
      | apply Http2Spec.Step.data; simp
  | PushPromise id =>
    cases s <;> cases d <;>
      simp_all [http2.transition, state, direction, message]
    all_goals subst next
    all_goals apply Http2Spec.Step.promise; simp
  | Reset =>
    cases s <;> cases d <;>
      simp_all [http2.transition, state, direction, message]
    all_goals subst next
    all_goals apply Http2Spec.Step.reset <;> simp
  | Priority =>
    simp only [http2.transition, ok.injEq, core.result.Result.Ok.injEq] at h
    subst next
    exact Http2Spec.Step.priority _ _
  | WindowUpdate =>
    cases s <;> cases d <;>
      simp_all [http2.transition, state, direction, message]
    all_goals subst next
    all_goals apply Http2Spec.Step.window; simp [Http2Spec.Active]

theorem reset_closes (s : http2.State) (d : http2.Direction) (next : http2.State)
    (h : http2.transition s d .Reset = ok (.Ok next)) : next = .Closed := by
  cases s <;> cases d <;> simp_all [http2.transition]

theorem local_refusal_preserves_every_field {N : Usize}
    (s : http2.Http2 N) (id : U32) :
    http2.Http2.refuse s .Send id = ok (.Refused, s) := by
  simp [http2.Http2.refuse, http2.Direction.Insts.CoreCmpPartialEqDirection.eq,
    http2.Direction.read_discriminant]

theorem peer_limit_refuses_an_idle_local_stream {N : Usize}
    (s : http2.Http2 N) (id count : U32) (flag : Bool)
    (client : s.role = .Client)
    (odd : id % 2#u32 = ok 1#u32)
    (idle : http2.Http2.state s id = ok (.Ok .Idle))
    (counted : http2.Http2.active_streams s true = ok count)
    (full : count >= s.peer_limit) :
    http2.Http2.frame s .Send id (.Headers flag) = ok (.Refused, s) := by
  have fullval : ¬ count.val < s.peer_limit.val := by scalar_tac
  cases flag <;>
    simp [http2.Http2.frame, idle, client, odd, http2.Http2.local,
      http2.transition, http2.end, counted, fullval,
      http2.State.Insts.CoreCmpPartialEqState.eq, http2.State.read_discriminant,
      local_refusal_preserves_every_field]

theorem output_backpressure_preserves_machine_and_source {N : Usize} {I : Type}
    (source : fictionet_core.Source I http2.Input) (s : http2.Http2 N)
    (now : U64) (inputs : I) (pending : http2.Output) (h : s.output = some pending) :
    http2.Http2.Insts.Fictionet_coreSMInput.step source s now inputs =
      ok (none, s, inputs) := by
  simp [http2.Http2.Insts.Fictionet_coreSMInput.step, h,
    core.option.Option.is_some]

theorem source_drains_only_the_decision {N : Usize} (s : http2.Http2 N) :
    http2.Http2.Insts.Fictionet_coreSourceOutput.next s =
      ok (s.output, { s with output := none }) := by
  rfl

/- Statements still requiring table invariants and loop induction. They are
   propositions, not assumed facts or completed theorems. -/
def AdmissionRefusalPreservesState : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (id : U32) (flag : Bool),
    http2.Http2.frame s .Send id (.Headers flag) = ok (.Refused, after) → after = s

def ResetDoesNotGrowTheTable : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (d : http2.Direction) (id : U32),
    http2.Http2.frame s d id .Reset = ok (.Accepted, after) →
      (after.streams.val.filter (fun entry => entry.id != 0#u32)).length ≤
        (s.streams.val.filter (fun entry => entry.id != 0#u32)).length

def StoredTransitionsRefineSpec : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (d : http2.Direction)
    (id : U32) (m : http2.Message),
    http2.Http2.frame s d id m = ok (.Accepted, after) →
      ∃ beforeState afterState,
        http2.Http2.state s id = ok (.Ok beforeState) ∧
        http2.Http2.state after id = ok (.Ok afterState) ∧
        Http2Spec.Step (state beforeState) (direction d) (message m) (state afterState) ∧
        ∀ promised, m = .PushPromise promised →
          ∃ reserved, http2.Http2.state after promised = ok (.Ok reserved) ∧
            Http2Spec.Reserve (direction d) .idle (state reserved)

end Http2Proofs
