import IpWork.ProtocolHelpers
import IpWork.ProtocolStep

/-! # Composition of the byte-list reader

The walk cost is an explicit premise. The other bounded operations
depend on the input length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.decode.work {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice U8)
    (W : Nat) (hWalk : ∀ bounds, bounds.end.val ≤ p.length →
      bounds.end.val = 40 + bounds.payload.val → Bounded (ipv6.walk RecognizesInst p bounds) W) :
    Bounded (ipv6.decode RecognizesInst p) (200 + 100 * p.length + W) := by
  unfold ipv6.decode
  bound_done_split

end fictionet_proto_ip.Counted
