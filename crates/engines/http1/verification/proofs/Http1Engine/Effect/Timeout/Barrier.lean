import Http1Engine.Effect.Timeout.Wait
import Http1Engine.Effect.Http1.TimeoutIdle
import Http1Engine.StepEffects

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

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

theorem Writer.ended (h : Writer s next) (w : s.write = .Ended) : next.write = .Ended := by
  cases h with
  | same eq => exact eq.trans w
  | stop ended => exact ended
  | release _ body _ _ => rw [w] at body; contradiction

private theorem end_discard {b} (read : s.read = .Discard) (write : s.write = .Ended)
    (free : s.user.len.val + 6 ≤ USER.val) (live : next.connection.live = true)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, next)) : next = s := by
  cases (end_of_stream_iff ..).mp run
  case ran =>
    rename_i mid _ first tail eq
    rw [(Prod.mk.inj eq).2] at live
    have same : mid.read = .Discard ∧ mid.write = .Ended := by
      cases first
      case decEvent =>
        rename_i step _ ended ev he call
        have facts := decoder_end_meta s.decoder ended
        have kind : ev = .EndBody ∨ ∃ err, ev = .RejectedHead err := by
          by_cases head : s.decoder.state = .Head
          · have := facts.head_event head
            grind only
          · have := facts.non_head_event head
            grind only
        rcases kind with rfl | ⟨err,rfl⟩
        · cases (decoded_iff ..).mp call <;> grind only
        · cases (decoded_iff ..).mp call
          case rejHead =>
            rename_i reject
            have h := rejected_receipt aR aM cB hH kK cC (by exact free) reject
            exact ⟨h.2.1, h.1.1.ended write⟩
          all_goals contradiction
      all_goals rename_i eq; rw [eq]; exact ⟨read,write⟩
    cases tail
    case discardEof =>
      rename_i call
      cases (finish_closure_iff ..).mp (discard_eof_effect aR aM cB hH kK cC _ _ call) with
      | keep no _ => exact (no ⟨rfl,same.2⟩).elim
      | close _ _ close =>
        exact (Bool.false_ne_true ((closed aR aM cB hH kK cC close).1.symm.trans live)).elim
    all_goals grind only
  all_goals rename_i eq; exact (Prod.mk.inj eq).2

def Barrier (s next : Engine) : Prop :=
  next.read = .Discard ∧ next.front = s.front ∧ next.wire = s.wire

private theorem read_barrier {b} (read : s.read = .Discard) (write : s.write = .Ended)
    (live : next.connection.live = true)
    (call : rules.Http1.receive aR aM cB hH kK cC s = ok (b,next)) : Barrier s next := by
  cases (receive_iff ..).mp call
  case discardUnread =>
    rename_i discard eq
    rw [(Prod.mk.inj eq).2]
    cases (discard_iff ..).mp discard <;> rename_i active <;>
      rw [active_eq, ok.injEq] at active <;> rw [← active] <;> exact ⟨read,rfl,rfl⟩
  case discardRelease =>
    rename_i release
    cases http1_release_segment_effect aR aM cB hH kK cC _ _ _ _ release <;>
      subst next <;> exact ⟨read,rfl,rfl⟩
  case discardEos ready _ _ eos =>
    rw [end_discard aR aM cB hH kK cC read write (readable_room aR aM cB hH kK cC _ ready) live eos]
    exact ⟨read,rfl,rfl⟩
  all_goals grind only [Barrier]

private theorem drive_closed (write : s.write = .Ended)
    (call : rules.Http1.drive aR aM cB hH kK cC s = ok (true,next)) :
    next.connection.live = false := by
  cases (drive_iff ..).mp call
  case none => contradiction
  case timeout _ own stop =>
    have h := stop_result aR aM cB hH kK cC (due_space aR aM cB hH kK cC own) stop
    obtain ⟨r⟩ := stop_effect aR aM cB hH kK cC _ _ stop
    cases (finish_closure_iff ..).mp r.finish_closure with
    | close _ _ close => exact (closed aR aM cB hH kK cC close).1
    | keep no eq => exact (no ⟨by simp [write,writeEnded], eq ▸ h.1⟩).elim
  case tick _ own _ =>
    cases (own_work_iff ..).mp own <;> grind only [writeTickDue]
  all_goals
    have h : ∃ job, rules.Http1.own_work aR aM cB hH kK cC s = ok (some job) ∧
        job ≠ .Tick ∧ job ≠ .Timeout := by
      first
      | exact ⟨.FinishServer, by assumption, by simp, by simp⟩
      | exact ⟨.SendError, by assumption, by simp, by simp⟩
      | exact ⟨.ContinueNow, by assumption, by simp, by simp⟩
    obtain ⟨_, job, a, b⟩ := h
    rw [(duty aR aM cB hH kK cC job b a).2] at write
    contradiction

theorem barrier_step {b} (write : s.write = .Ended) (read : s.read = .Discard)
    (live : next.connection.live = true)
    (call : rules.Http1.advance aR aM cB hH kK cC s = ok (b,next)) : Barrier s next := by
  cases (advance_iff ..).mp call
  case transportFailed =>
    rename_i failed _
    obtain ⟨post⟩ := (transport_failed_iff ..).mp failed
    exact (Bool.false_ne_true ((closed aR aM cB hH kK cC post.hcl).1.symm.trans live)).elim
  case drove =>
    rename_i drive _
    exact (Bool.false_ne_true ((drive_closed aR aM cB hH kK cC write drive).symm.trans live)).elim
  case received =>
    rename_i mid drive received
    have same : mid = s := by cases (drive_iff ..).mp drive <;> grind only
    subst mid
    exact read_barrier aR aM cB hH kK cC read write live received
  case deadRelease =>
    rename_i dead _ _
    exact (Bool.false_ne_true ((dead_advance aR aM cB hH kK cC dead call).1.symm.trans live)).elim
  all_goals subst next; exact ⟨read,rfl,rfl⟩

end Http1Timeout
