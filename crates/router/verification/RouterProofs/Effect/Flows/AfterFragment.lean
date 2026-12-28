import FictionetRouter.Groups.flows_after_fragment
import Ipv6Upper
import Library

/-! # Effect of `flows::after_fragment`

`flows::after_fragment` classifies the next-header value following an IPv6
Fragment header without error for every octet value, returning either
`Upper.Elsewhere` or `Upper.Hidden`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

theorem after_fragment_spec (next : U8) :
    flows.after_fragment next ⦃ u =>
      u = .Elsewhere next ∨ u = .Hidden ⦄ := by
  unfold flows.after_fragment
  by_cases hspec : (next = fictionet_proto_ip.ipv6.ESP) || (next = fictionet_proto_ip.ipv6.NO_NEXT)
  · simp [hspec, WP.spec_ok]
  · simp only [hspec, Bool.false_eq_true, ↓reduceIte]
    step as ⟨s, hs⟩
    have hlen : s.length = 0 := by rw [hs]; simp [Slice.length, Array.to_slice, Std.Array.empty]
    step with Ipv6Upper.ipv6_upper s next 0#usize 1 (by omega) as ⟨o, _⟩
    by_cases hb : o.isSome = true
    · simp [hb, WP.spec_ok]
    · simp [hb, WP.spec_ok]

theorem after_fragment_ok (next : U8) :
    ∃ u, flows.after_fragment next = ok u ∧ (u = .Elsewhere next ∨ u = .Hidden) :=
  Library.ok_of_spec (after_fragment_spec next)

end RouterProofs.Flows
