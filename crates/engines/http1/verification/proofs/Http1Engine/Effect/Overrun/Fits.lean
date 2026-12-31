import Http1Engine.Effect.Timeout.CancelSpace

/-! # What a rule puts out, when there is room for it -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed push_ok)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s mid next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- With room for so many events and writes, the step takes no more than
that and reports no overrun. -/
def Fits (s next : Engine) (events writes : Nat) : Prop :=
  s.user.len.val + events ≤ USER.val → s.wire.len.val + writes ≤ WIRE.val →
    next.overrun = s.overrun ∧ next.user.len.val ≤ s.user.len.val + events ∧
      next.wire.len.val ≤ s.wire.len.val + writes

theorem Fits.trans {e w e' w'} (first : Fits s mid e w) (rest : Fits mid next e' w') :
    Fits s next (e + e') (w + w') := by
  unfold Fits at *; grind

theorem Fits.mono {e w e' w'} (h : Fits s next e w) (events : e ≤ e') (writes : w ≤ w') :
    Fits s next e' w' := by
  unfold Fits at *; grind

theorem emit_fits {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Fits s next 1 0 := by
  cases (emit_iff ..).mp run <;> have := push_ok _ _ _ ‹_› <;> grind only [Fits, cases Pushed, List.length_singleton]

theorem send_fits {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    Fits s next 0 1 := by
  cases (send_iff ..).mp run
  case front => grind only [Fits]
  all_goals have := push_ok _ _ _ ‹_›; grind only [Fits, cases Pushed, List.length_singleton]

end Http1Timeout
