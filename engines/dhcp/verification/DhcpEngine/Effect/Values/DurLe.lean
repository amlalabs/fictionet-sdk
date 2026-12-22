import FictionetEngineDhcp.Groups.Duration
import FictionetEngineDhcp.Groups.dur_le

/-! # `dur_le`, the one place proofs read it

Form: one equation lemma (`dur_le_eq`), since the call always answers.

Whether one duration is at most another, infinity above every number of
seconds (`durLe`). `dur_le_eq` is the only proof that unfolds `dur_le`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- Whether `a` is at most `b`. -/
def durLe (a b : Duration) : Bool :=
  match b, a with
  | .Seconds y, .Seconds x => decide (x ≤ y)
  | .Seconds _, .Infinity => false
  | .Infinity, _ => true

/-- The effect lemma of `dur_le`. -/
theorem dur_le_eq (a b : Duration) : dur_le a b = ok (durLe a b) := by
  unfold dur_le durLe
  cases b <;> cases a <;> rfl

end DhcpEffect
