import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.SlowStartStep
import TcpLayer.Effect.Seq.Min64

/-! # `congestion::open_ack`, the one place proofs read it

An ACK of `bytes` new octets outside fast recovery, from SND.UNA `una` with
SND.NXT at `next` (RFC 5681 section 3.1, `openAcked`): the duplicate count
and the recovery mark clear; with octets acknowledged, slow start (`cwnd <
ssthresh`) grows cwnd by `slowStartStep` (with HyStart++'s CSS, RFC 9406),
and congestion avoidance by `min(bytes, SMSS)` once per round (`una` at
`round_end`, which moves to `next`), both capped at `LARGEST_WINDOW`.
`open_ack_eq` is the only proof that unfolds `congestion.open_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- cwnd grown by `step`, capped at `LARGEST_WINDOW`. -/
def grown (c : congestion.Congestion) (step : U64) : U64 :=
  TcpEffect.lesser (core.num.U64.saturating_add c.cwnd step) 1073725440#u64

/-- What `open_ack` answers. -/
def openAcked (c : congestion.Congestion) (bytes una next : U64) : congestion.Congestion :=
  if bytes = 0#u64 then { c with duplicate_acks := 0#u64, recovery := .None }
  else if c.cwnd < c.ssthresh then
    { c with cwnd := grown c (slowStartStep c bytes), duplicate_acks := 0#u64, recovery := .None }
  else if una < c.round_end then { c with duplicate_acks := 0#u64, recovery := .None }
  else
    { c with
      cwnd := grown c (TcpEffect.lesser bytes c.mss), duplicate_acks := 0#u64,
      recovery := .None, round_end := next }

/-- The effect lemma of `congestion::open_ack`. -/
theorem open_ack_eq (c : congestion.Congestion) (bytes una next : U64) :
    congestion.open_ack c bytes una next = ok (openAcked c bytes una next) := by
  unfold congestion.open_ack openAcked grown
  split
  · rfl
  · split
    · rw [slow_start_step_eq, bind_ok, lift, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok,
        TcpEffect.min64_eq, bind_ok]
    · split
      · rfl
      · rw [TcpEffect.min64_eq, bind_ok, lift, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok,
          TcpEffect.min64_eq, bind_ok]

/-- `grown` as a number. -/
theorem grown_val (c : congestion.Congestion) (step : U64) :
    (grown c step).val = min (c.cwnd.val + step.val) 1073725440 := by
  unfold grown
  rw [TcpEffect.lesser_val, Library.u64_saturating_add_val]
  have hmax : U64.max = 18446744073709551615 := by scalar_tac
  have hlw : (1073725440#u64 : U64).val = 1073725440 := rfl
  rw [hmax, hlw]
  omega

/-- Only cwnd, the duplicate count, the recovery mark and `round_end` change. -/
theorem openAcked_frame (c : congestion.Congestion) (bytes una next : U64) :
    openAcked c bytes una next =
      { c with
        cwnd := (openAcked c bytes una next).cwnd, duplicate_acks := 0#u64,
        recovery := .None, round_end := (openAcked c bytes una next).round_end } := by
  unfold openAcked
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

end TcpEffect.Congestion
