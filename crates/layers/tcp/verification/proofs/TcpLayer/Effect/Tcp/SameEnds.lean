import FictionetLayerTcp.Groups.same_ends

/-! # `same_addresses` and `same_ends`, the one place proofs read them

They compare the addresses of two networks, and two ends of a connection. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem same_addresses_spec (a b : fictionet_proto_tcp.segment.Network) :
    ∃ same, same_addresses a b = ok same ∧ (same = true ↔ a = b) := by
  unfold same_addresses
  cases a <;> cases b <;> exact ⟨_, rfl, by simp⟩

theorem same_ends_spec (a b : conn.Ends) : ∃ same, same_ends a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨na, la, ra⟩ := a
  obtain ⟨nb, lb, rb⟩ := b
  obtain ⟨same, run, is⟩ := same_addresses_spec na nb
  unfold same_ends
  by_cases ports : la = lb ∧ ra = rb
  · exact ⟨same, by simp [ports, run], by simp [ports, is]⟩
  · exact ⟨false, by rw [ite_eq_left (by simp only [Bool.or_eq_true, bne_iff_ne]; tauto)],
      ⟨nofun, fun all => absurd (conn.Ends.mk.inj all).2 ports⟩⟩

end TcpEffect
