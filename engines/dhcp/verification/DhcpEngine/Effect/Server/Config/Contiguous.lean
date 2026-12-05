import FictionetEngineDhcp

/-! # `config::contiguous`, the one place proofs read it

`contiguous mask`: the mask's zero bits, plus one, share no bit with them
(the mask is ones from some bit up to bit 31).

Form: straight-line (one outcome). `contiguous_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::contiguous`. -/
theorem contiguous_eq (m : U32) :
    server.config.contiguous m =
      ok (decide (((~~~ m) &&& core.num.U32.wrapping_add (~~~ m) 1#u32) = 0#u32)) := by
  simp only [server.config.contiguous, lift, bind_ok]

end DhcpServerEffect
