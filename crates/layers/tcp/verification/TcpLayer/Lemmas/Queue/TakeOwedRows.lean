import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Lemmas.Scoreboard

/-! # `Tcp::take_owed` keeps the row table -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Taking an owed reply off the queue keeps the row table. -/
theorem take_owed_rows (s : Tcp M Bf Rn Rw Ow) {owed : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (htake : Tcp.take_owed mem s = ok (owed, s2)) : s2.rows = s.rows := by
  simp only [TcpEffect.Tcp.take_owed_eq] at htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  simp only [lift, bind_ok] at htake
  split at htake <;> (rcases Prod.mk.inj (ok_inj htake) with ⟨_, hs2⟩; rw [← hs2])

/-- `Tcp::take_owed` changes only the queue's start and length and the
deferral it held. -/
theorem take_owed_shape (s : Tcp M Bf Rn Rw Ow) {owed : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (htake : Tcp.take_owed mem s = ok (owed, s2)) :
    ∃ a d m t, s2 = { s with owed_start := a, owed_len := d, deferred_mask := m, deferred_at := t } := by
  simp only [TcpEffect.Tcp.take_owed_eq] at htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  simp only [lift, bind_ok] at htake
  split at htake <;> (rcases Prod.mk.inj (ok_inj htake) with ⟨_, hs2⟩; exact ⟨_, _, _, _, hs2.symm⟩)

end TcpLayerTopTimersBurst
