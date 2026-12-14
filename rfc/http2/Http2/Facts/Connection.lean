import HpackReference
import Http2.Facts.Core
import Http2.Spec.Connection
import Http2.Spec.Connection.Receiving
import Http2.Spec.Connection.Transitions

section

namespace Http2
open Violation
theorem decodedContext_of_allowed {L : Hpack.Limits} {x x' : Hpack.Ctx} {block : Bytes}
    {hs : List Hpack.Decoded} (h : Hpack.DecoderAllowed L x block (.ok hs x')) :
    decodedContext L x block = x' := by
  unfold decodedContext
  rw [Hpack.Reference.decodeAny_of_allowed h]

theorem encodedContext_of_allowed {x x' : Hpack.Ctx} {block : Bytes} {hs : List Hpack.Input}
    (h : Hpack.EncoderAllowed x hs block x') : encodedContext x block = x' := by
  unfold encodedContext
  rw [Hpack.Reference.contextAfter_of_encoderAllowed h]
  rfl

/-- What the endpoint has read is always a prefix of what has arrived. -/
theorem Conn.Run.Buffer.readBefore_arrived {run : Conn.Run}
    (b : run.Buffer) (i : Nat) : run.readBefore i <+: b.arrived i := by
  cases i with
  | zero => exact List.nil_prefix
  | succ n =>
    exact (b.readArrived n).trans (b.grows n)

/-- The unread octets are what arrived after what was read. -/
theorem Conn.Run.Buffer.read_unread {run : Conn.Run}
    (b : run.Buffer) (i : Nat) : run.readBefore i ++ b.unread i = b.arrived i := by
  obtain ⟨t, ht⟩ := b.readBefore_arrived i
  simp [Conn.Run.Buffer.unread, ← ht]

namespace Examples
end Examples
end Http2

end
