module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_room_below
@[expose] public section

/-! # Effect lemma for `rules.Http1.room_below` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `room_below` is `true` iff the connection has not been handed over and no segment is held. -/
theorem room_below_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.room_below aR aM cB hH kK cC s = ok (!s.handed && s.segment.isNone) := by
  unfold rules.Http1.room_below
  cases s.handed <;> cases s.segment <;> rfl

end Http1EngineRuns
