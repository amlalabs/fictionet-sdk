import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Http1.WakeStep
import Http1Engine.Effect.Http1.RetryQueues

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem stays_true (s : Engine) (did : Bool) :
    Http1EngineLengthBody.Ok (Http1.settle_loop aR aM cB hH kK cC s did)
      (fun r => did = true → r.1 = true) := by
  revert s did
  apply Http1.settle_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s did, Http1EngineLengthBody.Ok (f s did)
      (fun r => did = true → r.1 = true))
  · exact Http1EngineLengthBody.Ok.admissible2 (fun _ did (r : Bool × Engine) => did = true → r.1 = true)
  · intro f ih before b r run same
    dsimp only at run
    obtain ⟨⟨progress, mid⟩, _, run⟩ := bind_eq_ok.mp run
    cases progress with
    | true => exact ih mid true r run rfl
    | false =>
      have eq : (b, mid) = r := Result.ok_injective run
      rw [← eq]
      exact same

theorem clock_step (s : Engine) (now : Time) :
    Http1.step aR aM cB hH kK cC s now =
      Http1.settle_loop aR aM cB hH kK cC { s with now := max s.now now.micros } false := by
  rw [Http1.step, http1_time_eq, bind_ok, Http1EngineLengthBody.settle_eq]
  split
  · rename_i later
    rw [max_eq_right (le_of_lt later)]
  · rename_i early
    rw [max_eq_left (le_of_not_gt early)]

theorem first_rule {now : Time} {effect : Engine → Prop}
    (ran : rules.Http1.advance aR aM cB hH kK cC { s with now := max s.now now.micros } =
      ok (true, next)) (post : effect next) : First driver s now effect := by
  refine ⟨next, ran, post, ?_⟩
  intro did final
  change Http1.step aR aM cB hH kK cC s now = _ ↔
    did = true ∧ ∃ more, Http1.step aR aM cB hH kK cC next (Machines.moment 0#u64) = ok (more, final)
  have zero : max next.now 0#u64 = next.now := max_eq_left (by scalar_tac)
  simp only [clock_step, zero]
  rw [Http1.settle_loop.eq_1, ran, bind_ok, uncurry_apply_pair, ite_eq_left rfl]
  have forward := stays_true aR aM cB hH kK cC next true
  constructor
  · intro run
    have yes : did = true := forward _ run rfl
    refine ⟨yes, ?_⟩
    rw [Http1.settle_loop.eq_1] at run
    obtain ⟨⟨progress, mid⟩, step, tail⟩ := bind_eq_ok.mp run
    cases progress
    · have same : (true, mid) = (did, final) := Result.ok_injective tail
      exact ⟨false, by rw [Http1.settle_loop.eq_1, step, bind_ok, uncurry_apply_pair]; rw [(Prod.mk.inj same).2]; rfl⟩
    · exact ⟨did, by rw [Http1.settle_loop.eq_1, step, bind_ok, uncurry_apply_pair]; exact tail⟩
  · rintro ⟨rfl, more, run⟩
    rw [Http1.settle_loop.eq_1] at run ⊢
    obtain ⟨⟨progress, mid⟩, step, tail⟩ := bind_eq_ok.mp run
    rw [step, bind_ok, uncurry_apply_pair]
    cases progress
    · have same : (false, mid) = (more, final) := Result.ok_injective tail
      rw [(Prod.mk.inj same).2]
      rfl
    · have eq : more = true := stays_true aR aM cB hH kK cC mid true _ tail rfl
      subst more
      exact tail

theorem quiet_advance {now : Time}
    (run : Http1.step aR aM cB hH kK cC s now = ok (false, next)) :
    rules.Http1.advance aR aM cB hH kK cC { s with now := max s.now now.micros } = ok (false, next) := by
  rw [clock_step, Http1.settle_loop.eq_1] at run
  obtain ⟨⟨progress, mid⟩, step, run⟩ := bind_eq_ok.mp run
  cases progress
  · have eq : (false, mid) = (false, next) := Result.ok_injective run
    rw [eq] at step
    exact step
  · exact False.elim <| Bool.false_ne_true (stays_true aR aM cB hH kK cC mid true _ run rfl)

end Http1Timeout
