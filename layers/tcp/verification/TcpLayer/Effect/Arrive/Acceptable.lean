import FictionetLayerTcp.Groups.seq_HALF
import FictionetLayerTcp.Groups.arrive_acceptable

/-! # Receive window acceptance

Acceptability uses the lifted first sequence number. An empty segment may
sit at either edge of the window. A nonempty segment must overlap the window.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The answer after lifting the wire sequence into the receive sequence space. -/
theorem acceptable_eq (next window : U64) (sequence : U32) (length : U64) :
    arrive.acceptable next window sequence length = (do
      let position ← seq.lift_seq next sequence
      let fromNext := core.num.U64.saturating_sub position next
      if length = 0#u64 then
        ok ((position >= next) && (fromNext <= window))
      else
        let toNext := core.num.U64.saturating_sub next position
        ok ((fromNext < window) && (toNext < length))) := by
  simp only [arrive.acceptable, lift, Std.bind_ok]

end TcpEffect
