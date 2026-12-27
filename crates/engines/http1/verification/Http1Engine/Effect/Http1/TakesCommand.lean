module
public import Http1Engine.Effect.Http1.CommandRoom
import all FictionetEngineHttp1.Groups.rules_Http1_takes_command
import all FictionetEngineHttp1.Groups.rules_RULE_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.takes_command` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.takes_command`. -/
theorem takes_command_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.takes_command aR aM cB hH kK cC s =
      if s.connection.live then
        rules.Http1.command_room aR aM cB hH kK cC s
      else
        rules.Http1.room aR aM cB hH kK cC s 1#usize 0#usize := by rfl

theorem takes_command_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.takes_command aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 1 ≤ USER.val := by
  rw [takes_command_eq] at h
  split at h
  · cases (command_room_iff aR aM cB hH kK cC s true).mp h with
    | noRoom _ _ _ hb | wireOver _ _ _ _ hb | pieceShort _ _ _ _ _ _ _ hb => cases hb
    | checked _ _ hroom _ _ _ _ _ _ _ =>
      have := room_spec aR aM cB hH kK cC s _ _ true hroom rfl
      simp [rules.RULE_EVENTS] at this
      omega
  · have := room_spec aR aM cB hH kK cC s 1#usize 0#usize true h rfl
    simp at this
    omega

end Http1EngineRuns
