module

public import FictionetLayerTcp
public import Library
public import TcpLayer.Effect.Seq.Constants
import all FictionetLayerTcp.Groups.seq_full_limit

/-! # `seq::full_limit`, the one place proofs read it

A time limit as the layer counts it on a clock of whole milliseconds: `fullMs`, so that all of the limit has passed
when it is reached. `full_limit_eq` is the only proof that unfolds `seq.full_limit`; `FAR` stays `FAR`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The milliseconds the layer counts for a limit of `ms`. -/
def fullMs (ms : Nat) : Nat := ms + 1

/-- The limit `ms` as the layer counts it. -/
def fullLimit (ms : U64) : U64 := core.num.U64.saturating_add ms 1#u64

/-- The effect lemma of `seq::full_limit`. -/
theorem full_limit_eq (ms : U64) : seq.full_limit ms = ok (fullLimit ms) := by
  unfold seq.full_limit; rfl

theorem fullLimit_val (ms : U64) : (fullLimit ms).val = min (fullMs ms.val) seq.FAR.val := by
  unfold fullLimit fullMs
  rw [Library.u64_saturating_add_val, seq.FAR_val_max]
  exact Nat.min_comm ..

/-- A deadline a limit after `start`, `FAR` at most. -/
theorem min_add_fullLimit (start : Nat) (ms : U64) :
    min (start + (fullLimit ms).val) seq.FAR.val = min (start + fullMs ms.val) seq.FAR.val := by
  rw [fullLimit_val]
  omega

end TcpEffect
