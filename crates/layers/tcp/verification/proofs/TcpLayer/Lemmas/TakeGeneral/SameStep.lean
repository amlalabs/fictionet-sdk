import TcpLayer.Effect.Tcp.TakeGeneral

/-! # `takeGeneral` at two clocks its first step answers alike

`takeGeneral` reads `now` only through its first `step_clock`: two calls
whose `step_clock` answers the same clock and host answer the same run.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type}

/-- A run of `takeGeneral` at `now` is a run at `now'` when `step_clock`
answers both with the same clock and host. -/
theorem of_same_step {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow) {s s1 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {now now' eff : U64} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (step : Tcp.step_clock mem s now = ok (eff, s1))
    (step' : Tcp.step_clock mem s now' = ok (eff, s1))
    (run : TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (r, s')) :
    TcpEffect.takeGeneral mem s network bytes syns traffic now' mtu = ok (r, s') := by
  apply of_run mem
  cases to_run mem run with
  | dropped clock decode =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans clock))
    exact .dropped step' decode
  | ignored clock decode seg ignore =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans clock))
    exact .ignored step' decode seg ignore
  | kept clock decode seg keep found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (step.symm.trans clock))
    exact .kept step' decode seg keep found

end TcpLayerTakeGeneral
