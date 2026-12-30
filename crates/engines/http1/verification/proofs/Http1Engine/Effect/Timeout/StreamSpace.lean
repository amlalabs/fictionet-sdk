import Http1Engine.Effect.Timeout.DecodedSpace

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

theorem ReadSpace.safe (room : ReadSpace s) : Safe s := Cost.safe (by simp [Cost]) room

private theorem broken_safe {rd reason status} (safe : Safe s) (read : s.read = .Body rd)
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    Safe next := by
  intro live
  have post := failed_space aR aM cB hH kK cC run
  obtain ⟨up, events, writes⟩ := post.1 live
  obtain ⟨done, write⟩ := post.2 live
  have room := safe up
  simp only [Reserve, done, read, write] at room ⊢
  constructor <;> omega

private theorem eof_safe {ending} (safe : Safe s)
    (tail : EosGeneralTail aR aM cB hH kK cC s next ending) : Safe next := by
  intro live
  cases tail with
  | serverHead _ read call =>
    obtain ⟨_, _, rfl⟩ := server_eof_effect aR aM cB hH kK cC _ _ call
    simpa only [Reserve, read] using safe live
  | pausedEof read call =>
    obtain ⟨_, _, rfl⟩ := paused_eof_effect aR aM cB hH kK cC _ _ call
    simpa only [Reserve, read] using safe live
  | clientHead _ _ call =>
    obtain ⟨post⟩ := (client_eof_iff ..).mp call
    cases (closed aR aM cB hH kK cC post.hcl).1.symm.trans live
  | closeBodyClean rd _ _ _ call =>
    obtain ⟨_, _, close⟩ := close_body_eof_effect aR aM cB hH kK cC _ _ rd call
    cases (closed aR aM cB hH kK cC close).1.symm.trans live
  | closeBodyBroken rd read _ _ call =>
    have broken := close_body_broken_effect aR aM cB hH kK cC _ _ rd call
    exact broken_safe aR aM cB hH kK cC (by exact safe) (by exact read) broken live
  | bodyEof rd read _ call =>
    obtain ⟨_, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC _ _ rd call
    have stop := ((failed_space aR aM cB hH kK cC failed).2 live).1
    simpa only [Reserve, stop] using broken_safe aR aM cB hH kK cC safe read failed live
  | discardEof read call =>
    have eq := finish_live aR aM cB hH kK cC (discard_eof_effect aR aM cB hH kK cC _ _ call) live
    rw [eq] at live
    rw [eq]
    simpa only [Reserve, read] using safe live
  | endedEof _ eq => subst next; exact safe live

theorem stream_safe {b} (room : ReadSpace s)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, next)) : Safe next := by
  cases (end_of_stream_iff ..).mp run
  case ran =>
    rename_i first tail eq
    rw [(Prod.mk.inj eq).2]
    refine eof_safe aR aM cB hH kK cC ?_ tail
    cases first
    case decEvent =>
      rename_i call
      have h := decoded_space aR aM cB hH kK cC (by exact room) call
      exact h
    all_goals rename_i frame; rw [frame]; exact room.safe
  all_goals rename_i eq; rw [(Prod.mk.inj eq).2]; exact room.safe

end Http1Timeout
