import FictionetLayerTcp.Groups.output_Conn_initial_segments_sent
import Library

/-! # `Conn::initial_segments_sent`, the one place proofs read it

`initial_segments_sent` computes the initial-window segment count (`1` when
`cwnd ≤ mss` outside timeout recovery, otherwise `initial_window_segments mss`)
and checks whether `una = iss + 1` outside fast recovery with
`iw_sent ≥ segments`.

`initial_segments_sent_eq` is the only proof that unfolds
`output.Conn.initial_segments_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Initial-window segment count condition in `initial_segments_sent`. -/
def sendableSingleIwSeg (self : conn.Conn B E) : Bool :=
  decide (self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss) &&
    !(match self.incarnation.congestion.recovery with | .Timeout => true | _ => false)

/-- Initial-window cap guard in `initial_segments_sent`. -/
def sendableIwCapGuard (self : conn.Conn B E) (iss1 segments : U64) : Bool :=
  (decide (self.incarnation.send.una = iss1) &&
    !(match self.incarnation.congestion.recovery with | .Fast => true | _ => false)) &&
    decide (self.incarnation.send_cold.iw_sent ≥ segments)

/-- Exact monadic reduction of `output.Conn.initial_segments_sent`. -/
theorem initial_segments_sent_eq (self : conn.Conn B E) :
    output.Conn.initial_segments_sent iR iM eR eM self =
      (do
        let segments ←
          if sendableSingleIwSeg self then ok 1#u64
          else congestion.initial_window_segments self.incarnation.congestion.mss
        let iss1 ← self.incarnation.send.iss + 1#u64
        ok (sendableIwCapGuard self iss1 segments)) := by
  unfold output.Conn.initial_segments_sent sendableSingleIwSeg sendableIwCapGuard
  cases hrec : self.incarnation.congestion.recovery <;>
    simp only [bind_ok, uncurry_apply_pair, decide_not, Bool.decide_eq_true,
      Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false]

end TcpEffect
