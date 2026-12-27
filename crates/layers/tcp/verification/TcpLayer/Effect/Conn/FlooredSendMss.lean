module

public import FictionetLayerTcp.Groups.conn_MIN_SEND_MSS
public import Library
public import TcpLayer.Effect.Seq.Max64
import all FictionetLayerTcp.Groups.conn_MIN_SEND_MSS

/-! # `conn::floored_send_mss` and `MIN_SEND_MSS`, the one place proofs read them

`floored_send_mss m` raises a send MSS before options, from a peer's MSS
option or a path's MTU, to `MIN_SEND_MSS` (48): `flooredSendMss m`, the
larger of `m` and 48. `floored_send_mss_eq` is the only proof that unfolds
`conn.floored_send_mss`, and `MIN_SEND_MSS_eq` the only one that unfolds the
constant; `flooredSendMss_val` is the answer as a number.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

theorem conn.MIN_SEND_MSS_eq : conn.MIN_SEND_MSS = 48#u64 := by unfold conn.MIN_SEND_MSS; rfl

theorem conn.MIN_SEND_MSS_val : conn.MIN_SEND_MSS.val = 48 := by rw [conn.MIN_SEND_MSS_eq]; rfl

end fictionet_layer_tcp

namespace TcpEffect

/-- `m` raised to `MIN_SEND_MSS`. -/
def flooredSendMss (m : U64) : U64 := greater m conn.MIN_SEND_MSS

/-- The effect lemma of `conn::floored_send_mss`. -/
theorem floored_send_mss_eq (m : U64) : conn.floored_send_mss m = ok (flooredSendMss m) := by
  unfold conn.floored_send_mss flooredSendMss
  exact max64_eq _ _

/-- `flooredSendMss` as a number: the larger of `m` and 48. -/
theorem flooredSendMss_val (m : U64) : (flooredSendMss m).val = max m.val 48 := by
  unfold flooredSendMss
  rw [greater_val, conn.MIN_SEND_MSS_val]

/-- A run of `floored_send_mss` answers the larger of `m` and 48. -/
theorem floored_send_mss_val {m out : U64} (run : conn.floored_send_mss m = ok out) :
    out.val = max m.val 48 := by
  rw [floored_send_mss_eq] at run
  rw [← Library.ok_inj run]
  exact flooredSendMss_val m

end TcpEffect

end
