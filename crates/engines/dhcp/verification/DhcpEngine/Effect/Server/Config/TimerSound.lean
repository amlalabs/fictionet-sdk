import FictionetEngineDhcp

/-! # `config::timer_sound`, the one place proofs read it

`timer_sound d`: an advertised timer, when set, is below the 32-bit
infinity.

Form: straight-line (one outcome). `timer_sound_eq` is its equation lemma
(`timerOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `timer_sound` accepts. -/
def timerOk : Option Duration → Bool
  | some (.Seconds n) => decide (n.val < 4294967295)
  | _ => true

/-- The effect lemma of `config::timer_sound`. -/
theorem timer_sound_eq (d : Option Duration) :
    server.config.timer_sound d = ok (timerOk d) := by
  rcases d with _ | ⟨n⟩ | _
  · rfl
  · simp [server.config.timer_sound, timerOk, UScalar.lt_equiv]
  · rfl

theorem timerOk_lt {d : Option Duration} (h : timerOk d = true) :
    ∀ n, d = some (.Seconds n) → n.val < 4294967295 := by
  intro n hn
  subst hn
  simpa [timerOk] using h

end DhcpServerEffect
