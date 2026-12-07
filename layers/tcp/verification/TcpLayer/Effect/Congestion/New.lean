import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `Congestion::new`, the one place proofs read it

`Congestion::new` builds the initial congestion state for `mss`: `cwnd` is
`initial_window mss`, `ssthresh` is `LARGEST_WINDOW`, `recovery` is `None`,
`repair` is `Partial`, and the counters and sequence markers are zero.

`new_effect` states a run from `initial_window`. It is the only proof that
unfolds `congestion.Congestion.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The congestion state built by `Congestion::new` for `mss` and initial window `iw`. -/
def newState (mss iw : U64) : congestion.Congestion :=
  { cwnd := iw,
    ssthresh := 1073725440#u64,
    mss := mss,
    duplicate_acks := 0#u64,
    recovery := .None,
    round_end := 0#u64,
    recover := 0#u64,
    repair := .Partial,
    hystart := congestion.HyStart.INITIAL }

/-- The effect lemma of `Congestion::new`, the only proof that unfolds it. -/
theorem new_effect (mss : U64) (out : congestion.Congestion) :
    congestion.Congestion.new mss = ok out ↔
      ∃ iw, congestion.initial_window mss = ok iw ∧ out = newState mss iw := by
  unfold congestion.Congestion.new
  constructor
  · intro h
    obtain ⟨iw, hiw, hrest⟩ := Library.bind_ok_inv h
    rw [congestion.LARGEST_WINDOW_eq, bind_ok] at hrest
    exact ⟨iw, hiw, (Library.ok_inj hrest).symm⟩
  · rintro ⟨iw, hiw, rfl⟩
    rw [hiw, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok]
    rfl

/-- `Congestion::new` when `initial_window mss` is known. -/
theorem new_of_iw {mss iw : U64} (hiw : congestion.initial_window mss = ok iw) :
    congestion.Congestion.new mss = ok (newState mss iw) :=
  (new_effect mss (newState mss iw)).mpr ⟨iw, hiw, rfl⟩

end TcpEffect.Congestion
