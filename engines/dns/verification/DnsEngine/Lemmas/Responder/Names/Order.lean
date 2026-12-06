import Dns.Facts.ProtoSpec

/-! # Name order and length

Facts about the spec's name relations that the responder's tests read: two
names that are the same name have as many labels; a name at or below another
has at least as many, and is the same name when it has no more. -/

namespace DnsResponderNames

theorem equiv_length {n1 n2 : Dns.Name} (h : Dns.Name.Equiv n1 n2) : n1.length = n2.length := by
  have := congrArg List.length h
  simpa [Dns.Name.canon] using this

theorem atOrBelow_length {n1 n2 : Dns.Name} (h : Dns.Name.AtOrBelow n1 n2) :
    n2.length ≤ n1.length := by
  have := h.length_le
  simpa [Dns.Name.canon] using this

theorem atOrBelow_equiv_of_length {n1 n2 : Dns.Name} (h : Dns.Name.AtOrBelow n1 n2)
    (hl : n1.length = n2.length) : Dns.Name.Equiv n1 n2 := by
  unfold Dns.Name.Equiv
  exact (h.eq_of_length (by simp [Dns.Name.canon, hl])).symm

end DnsResponderNames
