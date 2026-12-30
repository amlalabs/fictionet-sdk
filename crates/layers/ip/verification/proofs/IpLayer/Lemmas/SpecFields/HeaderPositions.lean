import Ip.Spec.WireSpec

/-! # Where the extension headers of an IPv6 packet stand -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The first header that a walk finds stands where the walk begins, and none before it. -/
theorem walkChain_positions (cfg : Ipv6Config) (pl nh nhPos : Nat) (first : Bool) (pos : Nat) (l : Bytes) (base : Nat) :
    (∀ e ∈ (walkChain cfg pl nh nhPos first pos l base).exts, pos ≤ e.pos) ∧
      ∀ e, (walkChain cfg pl nh nhPos first pos l base).exts.head? = some e → e.pos = pos := by
  fun_induction walkChain <;> grind

/-- The extension headers of a packet stand after its own header, the first one right after it. -/
theorem exts6_positions {c : Ipv6Config} {out : Bytes} {p : Ipv6Packet} (meaning : ipv6Meaning c out = some p) :
    (∀ e ∈ p.exts, 40 ≤ e.pos) ∧ ∀ e, p.exts.head? = some e → e.pos = 40 := by
  unfold ipv6Meaning at meaning
  split at meaning
  · split at meaning <;> cases meaning
    unfold ipv6Walk
    split
    · split
      · simp
      · split
        · simp
        · dsimp only; split <;> simp
    · exact walkChain_positions ..
  · cases meaning

end FictionetSpec.Ip
