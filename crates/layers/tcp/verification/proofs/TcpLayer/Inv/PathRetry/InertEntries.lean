import TcpProtoSpec.Endpoint.SendSequence

/-! # Log entries that carry no position

A segment of ours with no data, SYN or FIN (a pure ACK, a window update) or
an <RST> is no transmission of any position. `Inert` names a log extension
whose segments of ours are all of that kind. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {Message : Type}

/-- Every segment of ours in `es` occupies no position or is an <RST>. -/
def Inert (es : List (Entry Message)) : Prop :=
  ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.segLen = 0 ∨ z.seg.header.flags.rst = true

theorem Inert.of_unsent {es : List (Entry Message)} (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) :
    Inert es :=
  fun e member z m same => (unsent e member z m same).elim

theorem Inert.nil : Inert ([] : List (Entry Message)) := fun _ member => by cases member

theorem Inert.append {es fs : List (Entry Message)} (first : Inert es) (second : Inert fs) :
    Inert (es ++ fs) := by
  intro e member
  rcases List.mem_append.mp member with inFirst | inSecond
  · exact first e inFirst
  · exact second e inSecond

/-- A segment that occupies no position or is an <RST> is no transmission of `y`. -/
theorem not_stream_occupies {a : Agreed} {p : List Event} {z : Tx} {y : UInt32}
    (inert : z.seg.segLen = 0 ∨ z.seg.header.flags.rst = true) :
    (streamSend a p z.seg && occupies z.seg y) = false := by
  rcases inert with empty | reset
  · have none : occupies z.seg y = false := by
      unfold occupies inRange32
      rw [empty]
      cases SerialArithmetic.distance SerialArithmetic.tcpBits z.seg.header.seq.toNat y.toNat <;> simp
    rw [none, Bool.and_false]
  · have none : streamSend a p z.seg = false := by
      unfold streamSend
      rw [reset]
      rfl
    rw [none, Bool.false_and]

end TcpLayerPathRetry
