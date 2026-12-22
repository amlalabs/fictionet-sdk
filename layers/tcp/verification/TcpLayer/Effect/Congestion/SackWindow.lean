module

public import FictionetLayerTcp
public import Library
public import TcpLayer.Effect.Seq.Min64
import all FictionetLayerTcp.Groups.congestion_sack_window

/-! # `congestion::sack_window`, the one place proofs read it

`sack_window` holds `cwnd` to at most `ssthresh + (flight - pipe)` (saturating
subtraction and addition) during SACK fast recovery.

`sack_window_effect` states a run from `seq.sub0` and `seq.min64`. It is the
only proof that unfolds `congestion.sack_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect.Congestion

/-- The effect lemma of `congestion::sack_window`, the only proof that unfolds it. -/
theorem sack_window_effect (c : congestion.Congestion) (flight pipe : U64)
    (out : congestion.Congestion) :
    congestion.sack_window c flight pipe = ok out ↔
      ∃ diff cwnd' : U64,
        seq.sub0 flight pipe = ok diff ∧
        seq.min64 c.cwnd (core.num.U64.saturating_add c.ssthresh diff) = ok cwnd' ∧
        out = { c with cwnd := cwnd' } := by
  unfold congestion.sack_window
  constructor
  · intro h
    obtain ⟨diff, hsub, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    obtain ⟨cwnd', hmin, hok⟩ := Library.bind_ok_inv h1
    exact ⟨diff, cwnd', hsub, hmin, (Library.ok_inj hok).symm⟩
  · rintro ⟨diff, cwnd', hsub, hmin, rfl⟩
    rw [hsub, bind_ok]
    simp only [lift, bind_ok]
    rw [hmin, bind_ok]

/-- `sack_window` once the `seq::sub0` it calls is known. -/
theorem sack_window_of_sub0 {c : congestion.Congestion} {flight pipe diff : U64}
    (h : seq.sub0 flight pipe = ok diff) :
    congestion.sack_window c flight pipe =
      ok { c with cwnd := TcpEffect.lesser c.cwnd (core.num.U64.saturating_add c.ssthresh diff) } :=
  (sack_window_effect _ _ _ _).mpr ⟨diff, _, h, TcpEffect.min64_eq _ _, rfl⟩

end TcpEffect.Congestion

end
