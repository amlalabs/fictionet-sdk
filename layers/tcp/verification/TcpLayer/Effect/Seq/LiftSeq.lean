module

public import FictionetLayerTcp
public import TcpLayer.Effect.Seq.Sub0
import all FictionetLayerTcp.Groups.seq_HALF

/-! # `seq::lift_seq`, the one place proofs read it

`lift_seq base s` answers the position of the sequence number `s` nearest
`base` (`liftSeq`): `d`, the distance from `base`'s low 32 bits up to `s`
(wrapping), is added to `base` when it is below half the space; otherwise
`base` less the distance down (`CYCLE - d`, through `sub0`).
`lift_seq_eq` is the only proof that unfolds `seq.lift_seq`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The distance from `base`'s low 32 bits up to `s`, wrapping. -/
def liftDistance (base : U64) (s : U32) : U64 :=
  UScalar.cast .U64 (core.num.U32.wrapping_sub s (UScalar.cast .U32 base))

/-- The position of `s` nearest `base`. -/
def liftSeq (base : U64) (s : U32) : U64 :=
  if liftDistance base s < seq.HALF then core.num.U64.wrapping_add base (liftDistance base s)
  else core.num.U64.saturating_sub base (core.num.U64.wrapping_sub seq.CYCLE (liftDistance base s))

/-- The effect lemma of `seq::lift_seq`. -/
theorem lift_seq_eq (base : U64) (s : U32) : seq.lift_seq base s = ok (liftSeq base s) := by
  unfold seq.lift_seq liftSeq liftDistance
  simp only [lift, bind_ok]
  split
  · rfl
  · exact sub0_eq _ _

end TcpEffect

end
