import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Rank

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem release_less {whole : Bool}
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (true, next)) :
    Less next s := by
  cases (release_segment_iff ..).mp run with
  | kept _ impossible _ => contradiction
  | cleared ready _ eq =>
    apply Less.segment
    cases held : s.segment with
    | none => simp [rules.Http1.releasable, held] at ready
    | some piece => simp [eq, segmentLeft]

theorem discard_less (unread : rules.Http1.unread aR aM cB hH kK cC s = ok true)
    (run : rules.Http1.discard aR aM cB hH kK cC s = ok next) : Less next s := by
  cases (discard_iff ..).mp run with
  | noSegment held _ => simp [rules.Http1.unread, held] at unread
  | someSegment piece len held size active =>
    have after := (active_core aR aM cB hH kK cC _ _ active).1.segment
    rw [OctetsProofs.len_spec] at size
    simp only [rules.Http1.unread, held, OctetsProofs.len_spec, bind_ok, ok_eq_ok,
      decide_eq_true_eq] at unread
    have lt := (UScalar.lt_equiv _ _).mp unread
    have limit : (OctetsProofs.length piece.bytes).val ≤ Usize.max := by scalar_tac
    apply Less.segment
    rw [after, held, ← ok_eq_ok.mp size]
    simp only [segmentLeft]
    omega

end Http1EngineReturns
