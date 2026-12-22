import FictionetLayerTcp.Groups.memory_Config
import CoreProofs.Effect.Sizes.SatMulUsize

/-! # `memory::layout`, the one place proofs read it

`layout config` is what a host of `config` needs from its arenas: one row
per connection with buffers of the configured sizes and run tables of
`config.runs` places, and `config.resets` owed-reset places. The total
buffer bytes and run places are products saturated at `usize::MAX`
(`satMul`). `layout_eq` states the call as `layoutOf config`; it is the
only proof that unfolds `memory.layout`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open CoreEffect (satMul sat_mul_usize_eq)

set_option autoImplicit false

namespace TcpEffect

/-- The layout `memory::layout` answers for `config`. -/
def layoutOf (config : memory.Config) : memory.Layout :=
  { rows := config.connections
    receive_bytes := config.receive_bytes
    send_bytes := config.send_bytes
    buffer_bytes := satMul config.connections
      (core.num.Usize.saturating_add config.receive_bytes config.send_bytes)
    runs := config.runs
    early := config.early_runs
    run_places := satMul config.connections
      (core.num.Usize.saturating_add config.runs config.early_runs)
    owed := config.resets }

/-- The effect lemma of `memory::layout`. -/
theorem layout_eq (config : memory.Config) : memory.layout config = ok (layoutOf config) := by
  unfold memory.layout layoutOf
  simp only [lift, bind_ok, sat_mul_usize_eq]

end TcpEffect
