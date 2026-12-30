import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.SettleLoop
import Http1Engine.Effect.Http1.WakeRead
import Http1Engine.Effect.Http1.ReleaseSegment

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem stopped (last : rules.Http1.advance aR aM cB hH kK cC s = ok (false, next))
    (did : Bool) : Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  rw [Http1.settle_loop.eq_1, last, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

theorem advanced (more : rules.Http1.advance aR aM cB hH kK cC s = ok (true, next))
    (did : Bool) : Returns (Http1.settle_loop aR aM cB hH kK cC s did) ↔
      Returns (Http1.settle_loop aR aM cB hH kK cC next true) := by
  rw [Http1.settle_loop.eq_1, more, bind_ok, uncurry_apply_pair]
  rfl

/-- A closed connection can release the held segment just once. -/
theorem settle_dead (dead : s.connection.live = false) (did : Bool) :
    Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  cases handed : s.handed
  case true =>
    exact stopped aR aM cB hH kK cC ((advance_iff _ _ _ _ _ _ _ _ _).mpr
      (.deadHanded dead handed rfl rfl)) did
  obtain ⟨ready, release⟩ := wake_releasable aR aM cB hH kK cC s true
  cases ready
  case false =>
    exact stopped aR aM cB hH kK cC ((advance_iff _ _ _ _ _ _ _ _ _).mpr
      (.deadRelease dead handed ((release_segment_iff _ _ _ _ _ _ _ _ _ _).mpr
        (.kept release rfl rfl)))) did
  let after := { s with segment := none, carry := none, reading := { s.reading with again := false } }
  have first : rules.Http1.advance aR aM cB hH kK cC s = ok (true, after) :=
    (advance_iff _ _ _ _ _ _ _ _ _).mpr (.deadRelease dead handed
      ((release_segment_iff _ _ _ _ _ _ _ _ _ _).mpr (.cleared release rfl rfl)))
  rw [advanced aR aM cB hH kK cC first]
  exact stopped aR aM cB hH kK cC ((advance_iff _ _ _ _ _ _ after after _).mpr
    (.deadRelease dead handed ((release_segment_iff _ _ _ _ _ _ _ _ _ _).mpr
      (.kept rfl rfl rfl)))) true

end Http1EngineReturns
