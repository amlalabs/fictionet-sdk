/-! # The runs of a send queue leave its free octets in one run -/

set_option autoImplicit false

namespace UdpRing

/-- Each run starts where the one before it ends, or that one ends at the end of the ring. -/
def Packed (cap : Nat) : List (Nat × Nat) → Prop
  | a :: b :: rest => (b.1 = a.1 + a.2 ∨ a.1 + a.2 = cap) ∧ Packed cap (b :: rest)
  | _ => True

theorem Packed.tail {cap : Nat} : ∀ {r : Nat × Nat} {rest : List (Nat × Nat)}, Packed cap (r :: rest) → Packed cap rest
  | _, [], _ => trivial
  | _, _ :: _, packed => packed.2

end UdpRing
