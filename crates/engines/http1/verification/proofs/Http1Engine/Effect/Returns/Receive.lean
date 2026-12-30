import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ReceiveData
import Http1Engine.Effect.Returns.Underway
import Http1Engine.Effect.Http1.Discard

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}

theorem release_returns (s : Engine) (whole : Bool) :
    Returns (rules.Http1.release_segment aR aM cB hH kK cC s whole) := by
  obtain ⟨yes, ready⟩ := wake_releasable aR aM cB hH kK cC s whole
  cases yes
  · exact ⟨_, (release_segment_iff ..).mpr (.kept ready rfl rfl)⟩
  · exact ⟨_, (release_segment_iff ..).mpr (.cleared ready rfl rfl)⟩

private theorem discard_returns (ready : rules.Http1.readable aR aM cB hH kK cC s = ok true)
    (discard : s.read = .Discard) {piece} (held : s.segment = some piece) :
    Returns (rules.Http1.receive aR aM cB hH kK cC s) := by
  have size := OctetsProofs.len_spec aR piece.bytes
  have check : Returns (rules.Http1.unread aR aM cB hH kK cC s) := by
    simp only [rules.Http1.unread, held, size, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨yes, unread⟩ := check
  simp only [Returns, receive_iff]
  cases yes
  · obtain ⟨_, release⟩ := release_returns aR aM cB hH kK cC s true
    exact ⟨_, .discardRelease ready discard _ held unread release⟩
  · have ran := (discard_iff aR aM cB hH kK cC s _).mpr
      (.someSegment _ _ held size (active_eq ..))
    exact ⟨_, .discardUnread ready discard _ held unread _ ran rfl⟩

/-- The two remaining receive operations, only when selected by the reader. -/
def ReadTasks (s : Engine) : Prop :=
  match s.read with
  | .Head => Returns (rules.Http1.read_message aR aM cB hH kK cC s)
  | .Body _ => s.carry = none → Returns (rules.Http1.read_message aR aM cB hH kK cC s)
  | .Paused => Returns (rules.Http1.end_of_stream aR aM cB hH kK cC s)
  | .Discard => s.segment = none → Returns (rules.Http1.end_of_stream aR aM cB hH kK cC s)
  | .Ended => True

theorem receive_iff_tasks (ops : Supplied aR aM cB hH kK cC)
    (path : Underway aR aM cB hH kK cC s did)
    (ready : rules.Http1.readable aR aM cB hH kK cC s = ok true) :
    Returns (rules.Http1.receive aR aM cB hH kK cC s) ↔ ReadTasks aR aM cB hH kK cC s := by
  cases read : s.read with
  | Head | Paused => simp only [rules.Http1.receive, ready, bind_ok, ↓reduceIte, read, ReadTasks]
  | Ended =>
    simp only [rules.Http1.receive, ready, bind_ok, ↓reduceIte, read, ReadTasks, iff_true]
    exact release_returns aR aM cB hH kK cC s true
  | Body rd =>
    cases carry : s.carry
    · simp only [rules.Http1.receive, ready, bind_ok, ↓reduceIte, read, ReadTasks, carry, true_implies]
    · simp only [rules.Http1.receive, ready, bind_ok, ↓reduceIte, read, ReadTasks, carry,
        reduceCtorEq, false_implies, iff_true]
      exact receive_data_returns aR aM cB hH kK cC ops path.safe.left path.safe.right.left.1 rd
  | Discard =>
    cases held : s.segment
    · simp only [rules.Http1.receive, ready, bind_ok, ↓reduceIte, read, ReadTasks, held,
        core.option.Option.is_none, Option.isNone, true_implies]
    · simp only [ReadTasks, read, held, reduceCtorEq, false_implies, iff_true]
      exact discard_returns aR aM cB hH kK cC ready read held

end Http1EngineReturns
