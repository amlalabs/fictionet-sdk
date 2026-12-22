module

public import FictionetLayerTcp.Groups.assemble_hole_pipe
import Library
import all FictionetLayerTcp.Groups.assemble_hole_pipe

@[expose] public section

/-! # `assemble::hole_pipe`, the one place proofs read it

`hole_pipe` counts the bytes of one unsacked hole `[from, to)` that RFC 6675
`SetPipe` counts in flight: the live bytes above `edge` plus the retransmitted
bytes below `rxt`, added with checked `U64` addition.

`hole_pipe_effect` states a run as `HolePipeRun`. It is the only file that
unfolds `assemble.hole_pipe`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::hole_pipe` answers. -/
inductive HolePipeRun (from_ to_ edge rxt : U64) : U64 → Prop
  | mk {lo live hi again out : U64}
      (low : seq.max64 from_ edge = ok lo)
      (liveBytes : seq.sub0 to_ lo = ok live)
      (high : seq.min64 to_ rxt = ok hi)
      (againBytes : seq.sub0 hi from_ = ok again)
      (add : live + again = ok out) :
      HolePipeRun from_ to_ edge rxt out

/-- `assemble::hole_pipe` answers `out` exactly when `HolePipeRun` says so. -/
theorem hole_pipe_effect (from_ to_ edge rxt out : U64) :
    assemble.hole_pipe from_ to_ edge rxt = ok out ↔ HolePipeRun from_ to_ edge rxt out := by
  unfold assemble.hole_pipe
  constructor
  · intro h
    obtain ⟨lo, hlo, h1⟩ := Library.bind_ok_inv h
    obtain ⟨live, hlive, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨hi, hhi, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨again, hagain, hadd⟩ := Library.bind_ok_inv h3
    exact .mk hlo hlive hhi hagain hadd
  · intro run
    match run with
    | .mk (low := hlo) (liveBytes := hlive) (high := hhi) (againBytes := hagain) (add := hadd) =>
      rw [hlo, bind_ok, hlive, bind_ok, hhi, bind_ok, hagain, bind_ok, hadd]

end TcpEffect
