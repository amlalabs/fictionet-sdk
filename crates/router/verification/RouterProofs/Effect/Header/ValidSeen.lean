import FictionetRouter.Groups.header_Seen
import RouterProofs.Effect.Header.Header4
import RouterProofs.Effect.Options.Valid

/-! # Validated packet header invariant

`ValidSeen` captures the structural guarantees produced by `header.read` for
both IPv4 and IPv6 packets, consumed by `header.may_be_told`,
`header.is_echo_request`, `options.record`, `options.follow_route`,
`message.write`, and `message.answer_echo`. -/

open Aeneas Aeneas.Std Result fictionet_router
open RouterProofs.Effect.Options

set_option autoImplicit false

namespace RouterProofs.Effect.Header

/-- Structural invariant on a `header.Seen` produced by `header.read`. -/
def ValidSeen (seen : header.Seen) : Prop :=
  (∃ a b, seen.source = .V4 a ∧ seen.destination = .V4 b ∧
    20 ≤ seen.octets.length ∧ seen.octets.length ≤ 65535 ∧
    20 ≤ (seen.octets.val[0]!.val % 16) * 4 ∧
    (seen.octets.val[0]!.val % 16) * 4 ≤ seen.octets.length ∧
    seen.is_plain = decide ((seen.octets.val[0]!.val % 16) * 4 = 20) ∧
    (seen.fault = none → ∀ h, header.header4 seen.octets = ok h → OptionsOk h)) ∨
  (∃ a b, seen.source = .V6 a ∧ seen.destination = .V6 b ∧
    40 ≤ seen.octets.length ∧ seen.octets.length ≤ 65575 ∧
    seen.is_plain = true ∧ seen.fault = none ∧ seen.octets.val[0]!.val / 16 = 6)

theorem validSeen_len_ge20 {seen : header.Seen} (h : ValidSeen seen) :
    20 ≤ seen.octets.length := by
  rcases h with ⟨_, _, _, _, h20, _⟩ | ⟨_, _, _, _, h40, _⟩ <;> omega

theorem validSeen_len_le {seen : header.Seen} (h : ValidSeen seen) :
    seen.octets.length ≤ 65575 := by
  rcases h with ⟨_, _, _, _, _, hle, _⟩ | ⟨_, _, _, _, _, hle, _⟩ <;> omega

theorem validSeen_v6_len_ge40 {seen : header.Seen} (h : ValidSeen seen)
    {a : Array U8 16#usize} (hv6 : seen.source = .V6 a) :
    40 ≤ seen.octets.length := by
  rcases h with ⟨_, _, hs, _⟩ | ⟨_, _, _, _, h40, _⟩
  · rw [hv6] at hs; cases hs
  · exact h40

end RouterProofs.Effect.Header
