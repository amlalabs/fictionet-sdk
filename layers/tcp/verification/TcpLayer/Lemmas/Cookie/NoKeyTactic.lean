import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag

/-! # Reading `cookies = none` off the relation

The relation's host group says the host has no cookie key
(`ClockInv.cookies_none`). `cookie_none` closes a goal `s.cookies = none` from
a hypothesis in context: the fact itself, the relation or its clock group for
`s`, or the same for the host `s` updated in other fields. Lemmas that read the
cookie hooks of `take_general` take `noKey` with this tactic as its default, so
their callers that hold the relation pass nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

theorem TcpTopInv.cookies_none_of {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopInv mem laws config key cookieKey deviceMtu s l h) (noCookie : cookieKey = none) :
    s.cookies = none := by
  rw [rel.clock_inv.cookie_key_sync, noCookie]

theorem ClockInv.cookies_none_of {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (clock : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) (noCookie : cookieKey = none) :
    s.cookies = none := by
  rw [clock.cookie_key_sync, noCookie]

end TcpLayerTopInv

/-- Closes `s.cookies = none` from the relation or its clock group in context. -/
macro "cookie_none" : tactic => `(tactic| first
  | assumption
  | (apply TcpLayerTopInv.TcpTopInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq)
  | (apply TcpLayerTopInv.ClockInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq)
  | (dsimp only; first
      | assumption
      | (apply TcpLayerTopInv.TcpTopInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq)
      | (apply TcpLayerTopInv.ClockInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq))
  | (simp only [TcpLayerStepClock.stepped_eq]; first
      | assumption
      | (apply TcpLayerTopInv.TcpTopInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq)
      | (apply TcpLayerTopInv.ClockInv.cookies_none_of <;> first | assumption | rfl | exact NoCookieKey.eq)))
