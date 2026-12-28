import FictionetRouter.Groups.flows_write_addresses
import RouterProofs.Effect.Flows.Basic
import RouterProofs.Effect.Flows.Sum
import Library

/-! # Effect of `flows::write_addresses`

`flows::write_addresses` updates the source and destination IP addresses in `p`
and returns `(old_sum, new_sum)` together with the updated slice of the same
length, provided `p` is long enough for the address family being written. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

theorem write_addresses_spec (p : Slice U8)
    (source destination : fictionet_core.addresses.Address)
    (h4 : IsV4 source → IsV4 destination → 20 ≤ p.length)
    (h6 : IsV6 source → IsV6 destination → 40 ≤ p.length) :
    flows.write_addresses p source destination ⦃ res => res.2.length = p.length ⦄ := by
  unfold flows.write_addresses
  cases source with
  | V4 src4 =>
    cases destination with
    | V6 _ =>
      rw [WP.spec_ok]
    | V4 dst4 =>
      have h20 := h4 ⟨src4, rfl⟩ ⟨dst4, rfl⟩
      step as ⟨s, _, _⟩
      step with sum_spec s as ⟨old⟩
      step as ⟨s1, back, hs1, _, hback⟩
      step as ⟨s2, hs2⟩
      step as ⟨s3, hs3⟩
      have hp1 : (back s3).length = p.length := by
        rw [hback s3]; simp [Slice.length]
      step as ⟨s4, back1, hs4, _, hback1⟩
      step as ⟨s5, hs5⟩
      step as ⟨s6, hs6⟩
      have hp2 : (back1 s6).length = p.length := by
        rw [hback1 s6]; simp [Slice.length, hp1]
      step as ⟨s7, _, _⟩
      step with sum_spec s7 as ⟨new⟩
      step with amend_spec (back1 s6) 10#usize old new (by scalar_tac) as ⟨p3, hp3⟩
      omega
  | V6 src6 =>
    cases destination with
    | V4 _ =>
      rw [WP.spec_ok]
    | V6 dst6 =>
      have h40 := h6 ⟨src6, rfl⟩ ⟨dst6, rfl⟩
      step as ⟨s, _, _⟩
      step with sum_spec s as ⟨old⟩
      step as ⟨s1, back, hs1, _, hback⟩
      step as ⟨s2, hs2⟩
      step as ⟨s3, hs3⟩
      have hp1 : (back s3).length = p.length := by
        rw [hback s3]; simp [Slice.length]
      step as ⟨s4, back1, hs4, _, hback1⟩
      step as ⟨s5, hs5⟩
      step as ⟨s6, hs6⟩
      have hp2 : (back1 s6).length = p.length := by
        rw [hback1 s6]; simp [Slice.length, hp1]
      step as ⟨s7, _, _⟩
      step with sum_spec s7 as ⟨new⟩
      exact hp2

end RouterProofs.Flows
