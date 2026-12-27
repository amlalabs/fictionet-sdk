import FictionetLayerTcp.Groups.mapped_source
import Library

/-! # `mapped_source`, the one place proofs read it

Whether a segment came from an IPv4-mapped IPv6 source (`::ffff:0:0/96`,
RFC 4291 section 2.5.5.2): an IPv6 source whose upper 96 bits are
`0:0:0:0:0:ffff`. An IPv4 source never is. Linux drops a SYN from one.

`mapped_source_eq` states the call as `mappedOf`. It is the only proof that
unfolds `fictionet_layer_tcp.mapped_source`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Whether `network`'s source is an IPv4-mapped IPv6 address. -/
def mappedOf : fictionet_proto_tcp.segment.Network → Bool
  | .V4 _ _ => false
  | .V6 source _ => decide (source.val >>> 32 = 65535)

/-- The effect lemma of `mapped_source`. -/
theorem mapped_source_eq (network : fictionet_proto_tcp.segment.Network) :
    mapped_source network = ok (mappedOf network) := by
  cases network with
  | V4 _ _ => rfl
  | V6 source destination =>
    simp only [mapped_source, mappedOf]
    obtain ⟨y, hy, hv, -⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec source (32#i32) (by simp) (by simp))
    rw [hy, bind_ok]
    simp only [Result.ok.injEq, decide_eq_decide, UScalar.eq_equiv, hv]
    rfl

end TcpEffect
