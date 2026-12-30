import Http1Engine.Effect.Timeout.Wait
import Http1Engine.Effect.Refusal.Progress
import Http1Engine.Effect.Http1.DirectedStep

/-! # A decoder refusal reaches the application queue -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineReturns Http1EnginePorts Http1Timeout

set_option autoImplicit false

namespace Http1Reports

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

private theorem advance {did} (inv : RunInv s)
    (ran : rules.Http1.advance aR aM cB hH kK cC s = ok (did, next)) :
    Rule aR aM cB hH kK cC driver s next := by
  intro server
  cases inv with
  | server held =>
    obtain ⟨post⟩ := server_advance_step aR aM cB hH kK cC held did ran
    exact ⟨post.report, progress aR aM cB hH kK cC server ran post.report⟩
  | client held => rw [held.is_client] at server; cases server

private theorem turn {did} (moves : Turn driver Checked s did next) (inv : RunInv s) :
    Turn driver (Rule aR aM cB hH kK cC driver) s did next := by
  induction moves with
  | done stop _ => exact .done stop (advance aR aM cB hH kK cC inv stop)
  | more move _ _ rest =>
    exact .more move (advance aR aM cB hH kK cC inv move)
      (rest (inv.advance aR aM cB hH kK cC move))

private theorem command {t cmd}
    (call : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) :
    Reports s next (ok none) := by
  obtain ⟨_, timed, time, action⟩ :=
    Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ call
  rw [time_max, ok.injEq] at time
  subst timed
  rcases Http1EngineLengthBody.command_spec aR aM cB hH kK cC _ cmd next action with
    ⟨_, calm, events⟩ | ⟨rd, es, stop⟩
  · exact .benign calm.user events
  · apply Reports.quiet stop.calm.user
    change refusals es = []
    exact ordinary fun e mem => ordinary_of_benign (stop.benign e mem)

private theorem account {cfg opened turns action}
    (run : Run driver cfg opened turns s) (call : Returned driver s action next) :
    Accounted aR aM cB hH kK cC driver s action next := by
  have inv := public_invariant aR aM cB hH kK cC run
  cases action with
  | above => exact command aR aM cB hH kK cC call
  | step =>
    exact turn aR aM cB hH kK cC (checked_step aR aM cB hH kK cC run call)
      (inv.time aR aM cB hH kK cC (time_max ..))
  | below t _ =>
    cases checked_input aR aM cB hH kK cC run call with
    | fed fed did _ feed moves =>
      have timed := inv.time aR aM cB hH kK cC (time_max aR aM cB hH kK cC s t)
      have start := timed.stream aR aM cB hH kK cC feed
      refine Exists.intro fed ⟨did, feed, ?_, turn aR aM cB hH kK cC moves start⟩
      cases http1_take_below_effect aR aM cB hH kK cC _ _ _ feed with
      | sameCore _ user => exact user
      | loaded _ _ _ eq => rw [eq]
  | refusedAbove =>
    exact congrArg Http1.user (Http1EnginePortIntake.take_above_refused aR aM cB hH kK cC call).1
  | refusedBelow =>
    exact congrArg Http1.user (Http1EnginePortIntake.take_below_refused aR aM cB hH kK cC call).2
  | giveAbove => exact (drain aR aM cB hH kK cC call).1
  | giveBelow item => exact (http1_give_down_core aR aM cB hH kK cC s (r := (item, next)) call).2
  | rest =>
    change next.user = s.user
    rw [rest_frame aR aM cB hH kK cC call]
    split <;> rfl

theorem rejected_heads : RejectedHeads aR aM cB hH kK cC driver rules.error_for rules.error_status := by
  refine ⟨reply_agrees, ?_⟩
  refine ⟨?_, fun _ _ _ _ run _ _ call => account aR aM cB hH kK cC run call, ?_⟩
  · intro opened cfg server knowledge clock s made
    cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made with
    | unfit _ eq | noDecoder _ _ eq => cases eq
    | created _ _ _ _ _ _ _ _ _ _ _ _ user _ eq fields =>
      cases Option.some.inj eq
      obtain ⟨_, fresh, empty⟩ := QueueProofs.new_spec (Event B) USER
      rw [fields.user_eq, Result.ok_injective (user.symm.trans fresh), empty.1]
      rfl
  · intro s q n status reason pop
    refine ⟨{s with user := q}, ?_, rfl⟩
    apply (pull_iff ..).mpr
    exact .other _ _ pop rfl (by simp) rfl rfl

#print axioms rejected_heads

end Http1Reports
