import Http1Engine.Effect.Http1.EndOfStream
import Http1Engine.Effect.Http1.TimeoutFirst
import Http1Engine.Effect.Http1.ReadMessage
import Http1Engine.Effect.Http1.ReceiveData

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- Clock fields left alone by a rule which reports no work. -/
def Unchanged (s next : Engine) : Prop :=
  next.config = s.config ∧ next.write = s.write ∧ next.last_activity = s.last_activity

private theorem release {whole}
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (false, next)) :
    Unchanged s next := by
  cases (release_segment_iff aR aM cB hH kK cC _ _ _ _).mp run <;> grind only [Unchanged]

private theorem eof (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (false, next)) :
    Unchanged s next := by
  cases (end_of_stream_iff aR aM cB hH kK cC _ _).mp run <;> grind only [Unchanged]

private theorem read_message (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (false, next)) :
    Unchanged s next := by
  cases (read_message_iff aR aM cB hH kK cC _ _).mp run <;> grind only [→ eof, → release]

private theorem data {rd}
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (false, next)) :
    Unchanged s next := by
  cases (receive_data_iff aR aM cB hH kK cC _ _ _).mp run <;> grind only [Unchanged]

private theorem receive (run : rules.Http1.receive aR aM cB hH kK cC s = ok (false, next)) :
    Unchanged s next := by
  cases (receive_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Unchanged, → read_message, → release, → data, → eof]

theorem quiet {now} (run : Http1.step aR aM cB hH kK cC s now = ok (false, next)) :
    Unchanged s next := by
  have first := quiet_advance aR aM cB hH kK cC run
  cases (advance_iff aR aM cB hH kK cC _ _ _).mp first
  case received mid drive read =>
    cases (drive_iff aR aM cB hH kK cC _ _ _).mp drive <;>
      grind only [Unchanged, → receive]
  all_goals grind only [Unchanged, → release]

end Http1Timeout
