import FictionetRouter.Groups.header_read
import RouterProofs.Effect.Header.Read4
import RouterProofs.Effect.Header.Read6

/-! # Reading an IPv4 or IPv6 packet header

`header.read` terminates on every byte slice and produces a `ValidSeen`
whose `octets` is a prefix of `bytes`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem read_spec (bytes : Slice U8) :
    header.read bytes ⦃ r =>
      match r with
      | none => True
      | some seen => ValidSeen seen ∧ seen.octets.length ≤ bytes.length ⦄ := by
  unfold header.read
  step as ⟨empty, hempty⟩
  by_cases he : empty = true
  · rw [ite_eq_left he, WP.spec_ok]; trivial
  · rw [ite_eq_right he]
    have hpos : 0 < bytes.length := by
      have : bytes.length ≠ 0 := fun hz => he (by rw [hempty]; simp [hz])
      omega
    step as ⟨b0, _⟩
    step as ⟨ver, _⟩
    split
    · exact read4_spec bytes
    · exact read6_spec bytes
    · simp [WP.spec_ok]

end RouterProofs.Effect.Header
