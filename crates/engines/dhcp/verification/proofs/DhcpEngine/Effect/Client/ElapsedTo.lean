import FictionetEngineDhcp.Groups.Client_step
import DhcpEngine.Effect.Result
import Millis

/-! # The clock reading relative to the instant of opening -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEffect

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

theorem elapsed_to_eq (c : Client B M O Q V W S) (t : fictionet_core.Time) (ms : U64)
    (run : Client.elapsed_to asRef cl inst c t = ok (some ms)) :
    t.micros.val / 1000 = c.config.opened_ms.val + c.now.val + ms.val := by
  obtain ⟨now, read, value⟩ := Machines.as_millis_spec t
  rw [Client.elapsed_to, read, bind_ok] at run
  split at run
  · cases ok_inj run
  obtain ⟨x, hx, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_inj run
  obtain ⟨y, hy, run⟩ := bind_eq_ok.mp run
  obtain rfl := Option.some.inj (ok_inj run)
  have := sub_val hx
  have := sub_val hy
  omega

theorem elapsed_of_le (c : Client B M O Q V W S) (t : fictionet_core.Time)
    (h : c.config.opened_ms.val + c.now.val ≤ t.micros.val / 1000) :
    ∃ ms, Client.elapsed_to asRef cl inst c t = ok (some ms) ∧
      c.now.val + ms.val = t.micros.val / 1000 - c.config.opened_ms.val := by
  obtain ⟨now, read, value⟩ := Machines.as_millis_spec t
  rw [← value] at h ⊢
  have h₁ : ¬now < c.config.opened_ms := by scalar_tac
  obtain ⟨x, hx, -⟩ := ok_of_spec (U64.sub_spec (x := now) (y := c.config.opened_ms) (by scalar_tac))
  have := sub_val hx
  have h₂ : ¬x < c.now := by scalar_tac
  obtain ⟨y, hy, -⟩ := ok_of_spec (U64.sub_spec (x := x) (y := c.now) (by scalar_tac))
  have := sub_val hy
  exact ⟨y, by simp only [Client.elapsed_to, read, h₁, h₂, ↓reduceIte, hx, hy, bind_ok], by omega⟩

end DhcpEffect
