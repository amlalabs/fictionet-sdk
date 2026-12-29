import Http1Engine.Effect.Rules.Full
import Http1Engine.Effect.Http1.Readable
import Http1Engine.Effect.Core.Octets
import Http1BridgeSend

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1EngineRules

theorem wake_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (events writes : Usize) :
    ∃ b, rules.Http1.room aR aM cB hH kK cC s events writes = ok b := by
  simp only [rules.Http1.room, fictionet_core.queue.Queue.impl.len, bind_ok]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨_, user, _⟩ := Http1ChunkLine.of_spec
    (Usize.sub_spec (x := USER) (y := s.user.len) (by scalar_tac))
  obtain ⟨_, wire, _⟩ := Http1ChunkLine.of_spec
    (Usize.sub_spec (x := WIRE) (y := s.wire.len) (by scalar_tac))
  simp only [user, wire, bind_ok]
  split <;> exact ⟨_, rfl⟩

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem wake_releasable (whole : Bool) :
    ∃ b, rules.Http1.releasable aR aM cB hH kK cC s whole = ok b := by
  simp only [rules.Http1.releasable, OctetsProofs.len_spec, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

private theorem wake_end_ready :
    ∃ b, rules.Http1.end_ready aR aM cB hH kK cC s = ok b := by
  cases below : s.below <;> simp [rules.Http1.end_ready, below]

private theorem wake_message_ready :
    ∃ b, rules.Http1.message_ready aR aM cB hH kK cC s = ok b := by
  obtain ⟨_, release⟩ := wake_releasable aR aM cB hH kK cC s false
  obtain ⟨_, ended⟩ := wake_end_ready aR aM cB hH kK cC s
  simp only [rules.Http1.message_ready, OctetsProofs.len_spec, bind_ok, rules_full_eq, ended, release]
  repeat' first | exact ⟨_, rfl⟩ | split

/-- The read reservation adds two events to the pending count. -/
theorem wake_readable (budget : s.rules.pending.val + 2 ≤ Usize.max) :
    ∃ b, rules.Http1.readable aR aM cB hH kK cC s = ok b := by
  obtain ⟨ends, add, _⟩ := Http1Bridge.usize_add_ok s.rules.pending 2#usize (by simpa using budget)
  obtain ⟨b, room⟩ := wake_room aR aM cB hH kK cC s (readRoomEvents ends) rules.READ_WRITES
  have space : ∃ yes, rules.Http1.read_room aR aM cB hH kK cC s = ok yes := by
    by_cases parked : s.parked = 0#usize
    · exact ⟨b, (read_room_iff aR aM cB hH kK cC _ _).mpr (.checked parked ends add room)⟩
    · exact ⟨false, (read_room_iff aR aM cB hH kK cC _ _).mpr (.parked parked rfl)⟩
  obtain ⟨_, checked⟩ := space
  obtain ⟨_, release⟩ := wake_releasable aR aM cB hH kK cC s true
  obtain ⟨_, ended⟩ := wake_end_ready aR aM cB hH kK cC s
  obtain ⟨_, message⟩ := wake_message_ready aR aM cB hH kK cC s
  simp only [rules.Http1.readable, checked, bind_ok, OctetsProofs.len_spec, release, ended, message]
  repeat' first | exact ⟨_, rfl⟩ | split

end Http1EngineRuns
