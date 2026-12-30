import Http1Engine.Effect.Timeout.Decoded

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

theorem eof_tail_receipt {mid : Http1 B H K C HEAD LINES PENDING USER WIRE} {ending}
    (first : Receipt s mid)
    (tail : EosGeneralTail aR aM cB hH kK cC mid next ending) : Receipt s next := by
  cases tail with
  | serverHead _ _ call =>
    obtain ⟨_, _, rfl⟩ := server_eof_effect aR aM cB hH kK cC _ _ call
    exact first.after rfl id (by simp [Delivers]) rfl rfl rfl (.refl _) (by simp)
  | pausedEof _ call =>
    obtain ⟨_, _, rfl⟩ := paused_eof_effect aR aM cB hH kK cC _ _ call
    exact first.after rfl id (by simp [Delivers]) rfl rfl rfl (.refl _) (by simp)
  | clientHead _ _ call =>
    obtain ⟨post⟩ := (client_eof_iff ..).mp call
    have stop := closed aR aM cB hH kK cC post.hcl
    exact .close stop.1 stop.2
  | closeBodyClean rd _ _ _ call =>
    obtain ⟨_, _, close⟩ := close_body_eof_effect aR aM cB hH kK cC _ _ rd call
    have stop := closed aR aM cB hH kK cC close
    exact .close stop.1 stop.2
  | closeBodyBroken rd _ _ _ call =>
    have broken := close_body_broken_effect aR aM cB hH kK cC _ _ rd call
    exact failed_tail aR aM cB hH kK cC (by exact first) broken
  | bodyEof rd _ _ call =>
    obtain ⟨_, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC _ _ rd call
    have result := failed_tail aR aM cB hH kK cC first failed
    exact result.after rfl id (by simp [Delivers]) rfl rfl rfl (.refl _) (by simp)
  | discardEof _ call =>
    cases (finish_closure_iff ..).mp (discard_eof_effect aR aM cB hH kK cC _ _ call) with
    | close _ _ close =>
      have stop := closed aR aM cB hH kK cC close
      exact .close stop.1 stop.2
    | keep _ eq =>
      subst next
      exact first.after rfl id (by simp [Delivers]) rfl rfl rfl (.refl _) (by simp)
  | endedEof _ eq => subst next; exact first

theorem eof_receipt {b} (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, next)) : Receipt s next := by
  cases (end_of_stream_iff ..).mp run
  case ran =>
    rename_i first tail eq
    rw [(Prod.mk.inj eq).2]
    refine eof_tail_receipt aR aM cB hH kK cC ?_ tail
    cases first
    case decEvent =>
      rename_i call
      have := decoded_receipt aR aM cB hH kK cC (by exact clean) (by exact free) call
      exact this
    all_goals rename_i frame; rw [frame]; exact .same rfl clean rfl rfl rfl rfl
  all_goals rename_i eq; rw [(Prod.mk.inj eq).2]; exact .id clean

theorem release_receipt {whole b} (clean : Delivers s.read)
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b, next)) :
    Receipt s next := by
  cases http1_release_segment_effect aR aM cB hH kK cC _ _ _ _ run <;>
    subst next <;> exact .same rfl clean rfl rfl rfl rfl

private theorem dispatch {held at_ d event started}
    (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : StepDispatchOutcome aR aM cB hH kK cC s next held at_ d event started) :
    Receipt s next := by
  cases run with
  | noneStay _ _ eq => subst next; exact .same rfl clean rfl rfl rfl rfl
  | noneGaveUp _ _ call =>
    have := gave_up_receipt aR aM cB hH kK cC (by exact clean) call
    exact this
  | someEvent _ _ call =>
    have := decoded_receipt aR aM cB hH kK cC (by exact clean) (by exact free) call
    exact this

theorem read_receipt {b} (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, next)) : Receipt s next := by
  cases (read_message_iff ..).mp run
  case eos => rename_i call; exact eof_receipt aR aM cB hH kK cC clean free call
  case release => rename_i call; exact release_receipt aR aM cB hH kK cC clean call
  case extra =>
    rename_i call eq
    rw [(Prod.mk.inj eq).2]
    have stop := closed aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)
    exact .close stop.1 stop.2
  all_goals
    rename_i turn eq
    rw [(Prod.mk.inj eq).2]
    have := dispatch aR aM cB hH kK cC (by exact clean) (by exact free) turn.disp
    exact this

end Http1Timeout
