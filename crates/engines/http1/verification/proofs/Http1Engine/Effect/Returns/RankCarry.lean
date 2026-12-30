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

private theorem shorter {sp : fictionet_codec.parse.Span} {space len count cut : Usize}
    (room : 0 < space.val) (size : lift (core.num.Usize.saturating_sub sp.end sp.start) = ok len)
    (take : count = if len < space then len else space) (plus : sp.start + count = ok cut) :
    carryLeft (if cut < sp.end then some { sp with start := cut } else none) <
      carryLeft (some sp) := by
  have added := uadd_ok plus
  simp only [lift, ok_eq_ok] at size
  have length : len.val = sp.end.val - sp.start.val := by
    rw [← size]
    exact usize_saturating_sub_val _ _
  split
  · rename_i more
    have := (UScalar.lt_equiv _ _).mp more
    simp only [carryLeft]
    split at take <;> subst count <;> omega
  · simp [carryLeft]

theorem receive_data_less {rd : Receiving}
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (true, next)) :
    Less next s := by
  cases (receive_data_iff ..).mp run with
  | noCarry | full | noSegment =>
    rename_i result
    cases (Prod.mk.inj result).1
  | discarded =>
    rename_i span rules mid carry _ _ active result
    cases Prod.mk.inj result |>.2
    have same := (active_core aR aM cB hH kK cC _ _ active).1
    apply Less.carry (s := s) same.segment
    rw [same.carry, carry]
    simp [carryLeft]
  | delivered =>
    rename_i span rules space len count cut held bytes mid final carry _ _ room sub size take plus
      _ _ active sent result
    cases Prod.mk.inj result |>.2
    have same := (active_core aR aM cB hH kK cC _ _ active).1
    have after := same.trans (emit_core aR aM cB hH kK cC _ _ _ sent).1
    apply Less.carry (s := s) after.segment
    rw [after.carry, carry]
    have small := (UScalar.le_equiv _ _).not.mp room
    have left := (usub_ok sub).2
    exact shorter (by omega) size take plus

end Http1EngineReturns
