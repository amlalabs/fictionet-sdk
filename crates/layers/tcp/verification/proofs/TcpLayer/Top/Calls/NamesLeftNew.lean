import TcpLayer.Effect.Tcp.New
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Top.Calls.NamesLeft

/-! # A new host has names left -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem new_names_left {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s t : Tcp M Bf Rn Rw Ow} {cookieKey : Option TcpCookieKey} (made : Tcp.new mem config arenas key = ok (some s))
    (installed : TcpLayerTopStart.InstallsCookieKey mem s t cookieKey) : stream.Tcp.names_left mem t = ok true := by
  obtain ⟨-, -, -, -, -, ⟨_, -, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  have left : 0#u64 ≠ core.num.U64.MAX := by decide
  cases cookieKey with
  | none => cases installed; exact names_left_of mem left
  | some _ => cases Library.ok_inj ((TcpEffect.set_cookie_key_eq _ _ _).symm.trans installed); exact names_left_of mem left

#print axioms new_names_left

end TcpTop
