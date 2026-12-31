import RfcFormIpHost

/-! What the rule says of an IPv6 packet that leaves nothing, and of one that is no fragment. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- A packet for an upper layer is not a fragment `frag6` can take. -/
theorem Accepted6.not_fragment {cfg : HostConfig} {p : List UInt8} {protocol at_ : Nat}
    (accepted : Accepted6 cfg p protocol at_) (position : Nat) : ¬ Frag6Input cfg p position := by
  rintro ⟨_, _, ⟨_, walk⟩, _⟩
  rw [accepted.2.2] at walk; cases walk

/-- A packet leaves nothing: no upper layer takes it, and it is no fragment `frag6` could take,
or is dropped for a named reason. -/
theorem recv6_silent {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8} {group : Bool}
    (untaken : ∀ protocol position, ¬ Accepted6 cfg p protocol position)
    (named : ∀ position, Frag6Input cfg p position → FragDrop6 cfg ch q p position) :
    Step cfg ch q (.recv6 p group .none) q :=
  ⟨.inl ⟨fun ⟨protocol, position, accepted, _⟩ => untaken protocol position accepted,
    fun ⟨position, accepted⟩ => untaken 58 position accepted, named⟩, rfl⟩

end FictionetSpec.Ip.Host.Whole
