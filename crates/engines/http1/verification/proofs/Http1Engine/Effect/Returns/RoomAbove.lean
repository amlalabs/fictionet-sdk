import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TakesCommand
import Http1Engine.Effect.Http1.WakeRead
import Table

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns

theorem reserve_writes : rules.RULE_WRITES + rules.READ_WRITES = ok 6#usize := by
  rw [rules.RULE_WRITES, rules.READ_WRITES]
  obtain ⟨n, sum, eq⟩ := Http1Bridge.usize_add_ok 4#usize 2#usize (by scalar_tac)
  rw [sum, UScalar.eq_of_val_eq (show n.val = (6#usize).val by scalar_tac)]

theorem command_room_returns :
    Returns (rules.Http1.command_room aR aM cB hH kK cC s) := by
  have writes := reserve_writes
  obtain ⟨space, room⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS 6#usize
  simp only [Returns, command_room_iff]
  cases space
  · exact ⟨_, .noRoom _ writes room rfl⟩
  by_cases over : s.wire_octets > s.config.transport_octets
  · exact ⟨_, .wireOver _ writes room over rfl⟩
  obtain ⟨left, sub, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := s.config.transport_octets) (y := s.wire_octets) (by scalar_tac))
  by_cases short : left < s.config.piece
  · exact ⟨_, .pieceShort _ writes room over _ sub short rfl⟩
  exact ⟨_, .checked _ writes room over _ sub short _ (Http1EngineRules.rules_full_eq _) rfl⟩

theorem room_above_returns : Returns (rules.Http1.room_above aR aM cB hH kK cC s) := by
  rw [rules.Http1.room_above, takes_command_eq]
  split
  · exact command_room_returns aR aM cB hH kK cC s
  · exact wake_room aR aM cB hH kK cC s _ _

end Http1EngineReturns
