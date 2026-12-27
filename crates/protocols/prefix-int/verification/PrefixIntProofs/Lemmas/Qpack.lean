module

public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Effect.Integer.Init
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Reader

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## QPACK's floor on the limits -/

/-- RFC 9204 Section 4.1.1: `Integer::new` is `with_limits` with the value
limit `u64::MAX` and the octet limit `MAX_BYTES` (11), and those limits meet
`QpackLimits` for every prefix size. -/
theorem new_qpack (N : PrefixSize) (p : U8) :
    prefix_int.Integer.new p = prefix_int.Integer.with_limits p core.num.U64.MAX prefix_int.MAX_BYTES ∧
    QpackLimits N (lim core.num.U64.MAX prefix_int.MAX_BYTES) := by
  refine ⟨new_effect p, ?_, ?_⟩
  · show 2 ^ 62 - 1 ≤ core.num.U64.MAX.val
    rw [u64_max_val]; decide
  · show (rfcEncode N 0 (2 ^ 62 - 1)).length ≤ prefix_int.MAX_BYTES.val
    rw [max_bytes_val]
    obtain ⟨n, h1, h8⟩ := N
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert h1 h8; decide)

end PrefixIntRefines
