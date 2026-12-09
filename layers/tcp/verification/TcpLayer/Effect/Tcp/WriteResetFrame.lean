import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Lemmas.Scoreboard

/-! # What `Tcp::write_reset` writes on the host

`write_reset` takes the first owed item (`take_owed`) and then writes only
`cookie_sent_at`, and only for a written cookie SYN,ACK (`syn_mss ≠ 0`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The host after `write_reset` is the host after `take_owed`, with
`cookie_sent_at` set to its clock or not. -/
theorem write_reset_frame {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) :
    ∃ o s1, Tcp.take_owed mem s = ok (o, s1) ∧
      (s' = s1 ∨ s' = { s1 with cookie_sent_at := some s1.clock }) := by
  rw [Tcp.write_reset_eq] at h
  obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
  refine ⟨o, s1, h1, ?_⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨p, hif, h⟩ := bind_ok_inv h
  have hp : p.1 = s1 := by
    split at hif
    · rw [← ok_inj hif]
    · obtain ⟨_, -, hif⟩ := bind_ok_inv hif
      rw [← ok_inj hif]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · split at h
    · have e := ((Prod.mk.inj (ok_inj h)).1).symm
      rw [hp] at e
      exact Or.inr e
    · have e := ((Prod.mk.inj (ok_inj h)).1).symm
      rw [hp] at e
      exact Or.inl e
  · have e := ((Prod.mk.inj (ok_inj h)).1).symm
    rw [hp] at e
    exact Or.inl e

end TcpEffect
