import TcpLayer.Lemmas.NoHangs.RestWakeFacts

/-! # A rest leaves no wake that has come

`rest_wake_after`: a poll of TCP at `now` (before `U64.max / 2`) that finds
nothing (`prepare` answers none, `pull` nothing) leaves the wake `U64.max`
or after `now`, at any clock below `FAR` (`rest_wake_facts`: `FAR`,
`FAR - 1`, or after `max clock now`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem rest_wake_after {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rest : Rest (tcpTakes mem) now s s') (ew : (tcpTakes mem).LayerInst.wake s' = ok w) :
    w.val = U64.max ∨ now.val < w.val := by
  obtain ⟨l, h, rel⟩ := p
  obtain ⟨_, _, hw⟩ := rest_wake_facts early rel rest
  have hfarv := seq.FAR_val
  have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rcases hw w ew with e | e | e
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

#print axioms rest_wake_after

end TcpLayerNoHangs
