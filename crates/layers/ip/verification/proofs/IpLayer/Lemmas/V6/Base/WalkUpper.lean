import Ip.Facts.HeaderWalk

/-! # A quote of a packet names the protocol the host found in it

RFC 4443 2.4 (d) has a node read the upper-layer protocol of an error from the packet the error quotes. The quote may be cut, but
where its headers lead to a protocol, it is the one the host itself found (`walk_upper_chain`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

/-- The headers that `l` holds of the packet lead to the protocol that the host's own walk ends at. -/
theorem walk_upper_chain {cfg : HostConfig} {p : List UInt8} {limit : Nat} {group : Bool} {protocol at_ n upper : Nat}
    (ipsec : cfg.upper6 51 = false) : ∀ (fuel nh position field start : Nat) (first : Bool) (l : List UInt8), Reads p position l →
      walk cfg p limit group fuel nh position field first = .upper protocol at_ → chainUpperAt nh start l = some (n, upper) →
      protocol = n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ ends; cases ends
  | succ fuel ih =>
    intro nh position field start first l reads ends chain
    rw [walk] at ends
    unfold chainUpperAt at chain
    rw [chainUpperBy] at chain
    simp only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth] at chain
    have next {size : Nat} (long : ¬ l.length < 2)
        (ends : walk cfg p limit group fuel (FictionetSpec.Ip.byteAt p position) (position + size) position false = .upper protocol
            at_)
        (chain : chainUpperBy false (FictionetSpec.Ip.byteAt l 0) (start + size) (l.drop size) = some (n, upper)) : protocol = n :=
      ih _ _ _ _ _ _ (reads.drop size) ends (by rwa [reads 0 (by omega)] at chain)
    by_cases extension : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44
    · have here : ¬ (nh = 59 ∨ nh = 50) := by omega
      rw [ite_eq_right here, ite_eq_left (by omega)] at chain
      split_ifs at chain with short _ _ fits
      have length := reads 1 (by omega)
      rcases extension with rfl | rfl | rfl | rfl <;> simp only [extSize, nhFragment, nhAuth, length, Nat.reduceEqDiff,
          ↓reduceIte] at chain <;>
        simp only [Nat.reduceEqDiff, or_self, or_true, true_or, true_and, false_and, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
          ↓reduceIte] at ends <;>
        repeat' split at ends
      all_goals first | exact next short ends chain | cases ends
    · simp only [show nh ≠ 0 by omega, show nh ≠ 43 by omega, show nh ≠ 60 by omega, show nh ≠ 44 by omega, false_and, or_self,
        ↓reduceIte] at ends
      split_ifs at ends with none_ known
      cases ends
      by_cases auth : protocol = 51
      · subst auth; simp [ipsec] at known
      · split_ifs at chain <;> grind only

end FictionetSpec.Ip.Host
