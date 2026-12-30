import FictionetEngineDhcp.Groups.Client_step
import DhcpEngine.Effect.Result

/-! # The clock reading relative to the instant of opening -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEffect

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

theorem elapsed_to_eq (c : Client B M O Q V W S) (t : U64) (ms : U64)
    (run : Client.elapsed_to asRef cl inst c t = ok (some ms)) :
    t.val = c.config.opened.val + c.now.val + ms.val := by
  simp only [Client.elapsed_to] at run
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

theorem elapsed_of_le (c : Client B M O Q V W S) (t : U64)
    (h : c.config.opened.val + c.now.val ≤ t.val) :
    ∃ ms, Client.elapsed_to asRef cl inst c t = ok (some ms) ∧
      c.now.val + ms.val = t.val - c.config.opened.val := by
  have h₁ : ¬t < c.config.opened := by scalar_tac
  obtain ⟨x, hx, -⟩ := ok_of_spec (U64.sub_spec (x := t) (y := c.config.opened) (by scalar_tac))
  have := sub_val hx
  have h₂ : ¬x < c.now := by scalar_tac
  obtain ⟨y, hy, -⟩ := ok_of_spec (U64.sub_spec (x := x) (y := c.now) (by scalar_tac))
  have := sub_val hy
  exact ⟨y, by simp only [Client.elapsed_to, h₁, h₂, ↓reduceIte, hx, hy, bind_ok], by omega⟩

end DhcpEffect
