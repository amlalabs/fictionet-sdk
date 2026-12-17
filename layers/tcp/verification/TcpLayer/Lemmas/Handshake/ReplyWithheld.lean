import TcpProtoSpec.Core.Trace
import TcpProtoSpec.Core.RecvReply

/-! # Arrivals whose reply is not withheld

Only an empty segment outside the window that is processed can have its reply
withheld by the pacing (`Rx.replyWithheld`). An arrival that is not processed,
or that was accepted, is answered, and gives ACK credit (RFC 5681 section 4.2). -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerReplyWithheld

theorem answered_of_unprocessed {x : Rx} (h : x.d.action ≠ .process) : x.replyWithheld = false := by
  simp [Rx.replyWithheld, zeroWindowEmptyAck, h]

theorem answered_of_accepted {x : Rx} (h : x.d.verdict = .accept) : x.replyWithheld = false := by
  simp [Rx.replyWithheld, zeroWindowEmptyAck, h]

theorem answered_of_taken {x : Rx} (h : x.taken = true) : x.replyWithheld = false :=
  answered_of_accepted (by simp only [Rx.taken, Bool.and_eq_true, beq_iff_eq] at h; exact h.1)

end TcpLayerReplyWithheld
