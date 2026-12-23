import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Tcp.SetCookieKey

/-! # The keys of a TCP host

`new_keys`: the host `Tcp::new` gives has the key it was given, and no key for cookies.
`set_cookie_key_keys`: `Tcp::set_cookie_key` gives the host a key for cookies and keeps the other. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem new_keys {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) : s.key = key ∧ s.cookies = none := by
  obtain ⟨-, -, -, -, -, ⟨_, -, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  exact ⟨rfl, rfl⟩

theorem set_cookie_key_keys {s t : Tcp M Bf Rn Rw Ow} {key : fictionet_core.entropy.CookieKey}
    (set : Tcp.set_cookie_key mem s key = ok t) : t.key = s.key ∧ t.cookies.isSome = true := by
  rw [TcpEffect.set_cookie_key_eq] at set
  cases Library.ok_inj set
  exact ⟨rfl, rfl⟩

end TcpTop
