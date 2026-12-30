import Http1Engine.Effect.Timeout.Drive
import Http1Engine.Lemmas.LengthBody.Commands

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EnginePorts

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

def ReadsBody (s : Engine) := s.connection.live = true → Delivers s.read

theorem dead_advance {b} (dead : s.connection.live = false)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b,next)) :
    next.connection.live = false ∧ next.write = s.write := by
  cases (advance_iff ..).mp run
  case deadRelease =>
    rename_i call
    cases http1_release_segment_effect aR aM cB hH kK cC _ _ _ _ call <;>
      subst next <;> exact ⟨dead,rfl⟩
  all_goals grind only

theorem mark_of_read {b} (clean : ReadsBody s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b,next)) : Mark s next := by
  cases live : s.connection.live
  · obtain ⟨gone, same⟩ := dead_advance aR aM cB hH kK cC live run
    exact ⟨.same same, by simp [gone]⟩
  exact advance_mark aR aM cB hH kK cC (clean live) run

theorem feed_read {ev}
    (run : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok next) :
    ReadsBody s → ReadsBody next := by
  cases http1_take_below_effect aR aM cB hH kK cC _ _ _ run with
  | sameCore sc _ => unfold ReadsBody; rw [sc.read, sc.connection]; exact id
  | loaded _ _ _ eq => subst next; exact id

private theorem command_read {cmd}
    (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next) :
    ReadsBody s → ReadsBody next := by
  have frame : ∃ es, Http1EngineLengthBody.Calm s next es := by
    refine (Http1EngineLengthBody.command_spec aR aM cB hH kK cC s cmd next run).elim
      (fun quiet => ?_) (fun closing => ?_)
    · obtain ⟨es, calm, _⟩ := quiet
      exact ⟨es, calm⟩
    · obtain ⟨_, _, post⟩ := closing
      exact ⟨_, post.calm⟩
  obtain ⟨_, calm⟩ := frame
  intro clean live
  have before := clean (calm.live live)
  cases calm.read <;> grind only [Delivers]

private theorem input_read (call : RetryQueueInput aR aM cB hH kK cC s next) :
    ReadsBody s → ReadsBody next :=
  input_preserves aR aM cB hH kK cC ReadsBody
    (fun ran => by rw [time_max,ok.injEq] at ran; subst_vars; exact id)
    (fun ran => feed_read aR aM cB hH kK cC ran)
    (fun ran => settle_preserves aR aM cB hH kK cC ReadsBody
      (fun step clean live => ((mark_of_read aR aM cB hH kK cC clean step).2 live).1) ran)
    (fun ran => command_read aR aM cB hH kK cC ran) call

theorem reads_body {cfg opened turns} (run : Run driver cfg opened turns s) : ReadsBody s := by
  induction run with
  | start made =>
    obtain ⟨_, _, _, h⟩ := http1_new_effect aR aM cB hH kK cC _ _ _ _ _ made
    simp [ReadsBody, h.read_eq, Delivers]
  | more prior ran ih =>
    rename_i action _
    cases action with
    | above | refusedAbove => exact input_read aR aM cB hH kK cC (.above ran) ih
    | below | refusedBelow => exact input_read aR aM cB hH kK cC (.below ran) ih
    | step => exact input_read aR aM cB hH kK cC (.step ran) ih
    | rest =>
      rw [rest_frame aR aM cB hH kK cC ran]
      split <;> exact ih
    | giveAbove ev =>
      have h := http1_pull_core aR aM cB hH kK cC _ (r := (ev, _)) ran
      unfold ReadsBody
      rw [h.read, h.connection]
      exact ih
    | giveBelow ev =>
      have h := (http1_give_down_core aR aM cB hH kK cC _ (r := (ev, _)) ran).1
      unfold ReadsBody
      rw [h.read, h.connection]
      exact ih

end Http1Timeout
