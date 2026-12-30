import IpLayer.Top.Form.InHost

/-! # An ICMPv4 message inside the host that asks for nothing

The rules allow for it what they allow when it comes from a network: of the settings that differ for a datagram that
crosses no link (`insideHost`), only the first hops are read, and only for a Redirect or a reply. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {p : List UInt8} {link : StackBoundary.LinkCast} {now : Nat} {paths next : HostPaths}
  {cache : Whole.Pmtu4Cache} {longest : Nat}

/-- A message that is neither a Redirect nor an Echo Request, answered by nothing. -/
theorem answer4_inside (own : cfg.rejectOwnSource4 = false) {act : Icmp4Action}
    (quiet : ∀ d x, ipv4Meaning p false ipChoices.timestampOption = some d → icmp4Meaning d.payload = some x →
      (∀ code id sq data, x ≠ .echo code id sq data) ∧ ∀ code g q, x ≠ .redirect code g q)
    (answer : Whole.Answer4 cfg ipChoices now paths cache longest p link act [] next) :
    ∃ act', Whole.Answer4 (insideHost cfg) ipChoices now paths cache longest p link act' [] next := by
  have same : insideHost cfg = { cfg with masks4 := fun _ => [0#32], onLink6 := fun _ => true } := by
    unfold insideHost; rw [← own]
  rw [same]
  obtain ⟨taken, dropped⟩ := answer
  by_cases accepted : IcmpAccepted4 cfg p link ipChoices.timestampOption
  swap
  · obtain ⟨-, none_, kept⟩ := dropped accepted
    exact ⟨.discard, fun yes => absurd yes accepted, fun _ => ⟨rfl, none_, kept⟩⟩
  obtain ⟨d, meaning, good, bad⟩ := taken accepted
  by_cases wrong : ∃ e, Icmp4HasError d.payload e
  · obtain ⟨-, none_, kept⟩ := bad wrong
    exact ⟨.discard, fun _ => ⟨d, meaning, fun right => absurd wrong (by simpa using right), fun _ => ⟨rfl, none_, kept⟩⟩,
      fun no => absurd accepted no⟩
  obtain ⟨x, spec, is, dest, rAt, tAt, rc, tc, allowed, left⟩ := good (by simpa using wrong)
  obtain ⟨noEcho, noRedirect⟩ := quiet d x meaning is
  have build {act' : Icmp4Action} (h) : Whole.Answer4 { cfg with masks4 := fun _ => [0#32], onLink6 := fun _ => true }
      ipChoices now paths cache longest p link act' [] next :=
    ⟨fun _ => ⟨d, meaning, fun _ => ⟨x, spec, is, dest, rAt, tAt, rc, tc, h⟩, fun no => absurd no wrong⟩,
      fun no => absurd accepted no⟩
  obtain ⟨own_, to_, read_, allowed⟩ := allowed
  cases x with
  | echo code id sq data => exact absurd rfl (noEcho code id sq data)
  | redirect code g q => exact absurd rfl (noRedirect code g q)
  | timestamp =>
    rcases allowed with ⟨no, -⟩ | ⟨rfl, why⟩
    · cases no
    · exact ⟨.discard, build ⟨⟨own_, to_, read_, .inr ⟨rfl, why⟩⟩, left⟩⟩
  | informationRequest =>
    refine ⟨.discard, build ⟨⟨own_, to_, read_, .inl rfl⟩, rfl, ?_⟩⟩
    rcases allowed with rfl | ⟨-, _, rfl, -⟩ <;> exact left.2
  | destinationUnreachable | timeExceeded | parameterProblem =>
    refine ⟨act, build ⟨⟨own_, to_, read_, allowed⟩, ?_⟩⟩
    dsimp only at allowed
    split at allowed <;> cases allowed <;> exact left
  | sourceQuench =>
    refine ⟨act, build ⟨⟨own_, to_, read_, allowed⟩, ?_⟩⟩
    rcases allowed with rfl | ⟨_, -, rfl⟩ <;> exact left
  | echoReply =>
    refine ⟨act, build ⟨⟨own_, to_, read_, allowed⟩, ?_⟩⟩
    rcases allowed with rfl | ⟨-, rfl⟩ <;> exact left
  | informationReply =>
    refine ⟨act, build ⟨⟨own_, to_, read_, allowed⟩, ?_⟩⟩
    rcases allowed with rfl | rfl <;> exact left
  | timestampReply | unknown => cases allowed; exact ⟨_, build ⟨⟨own_, to_, read_, rfl⟩, left⟩⟩

end IpLayerTop
