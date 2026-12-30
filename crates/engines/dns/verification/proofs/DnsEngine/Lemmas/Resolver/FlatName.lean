import DnsEngine.Lemmas.Names.Wire

/-! # The octets of a valid name are those of no other name -/

set_option autoImplicit false

namespace DnsResolver

private theorem flat_eq : ∀ {n m : Dns.Name}, (∀ l ∈ n, Dns.Label.Valid l) → n.flat.length ≤ 255 →
    m.flat = n.flat → m = n
  | [], [], _, _, _ => rfl
  | [], l :: ls, _, _, same => by
    have := congrArg List.length same
    simp [Dns.Name.flat] at this
  | l :: ls, [], _, _, same => by
    have := congrArg List.length same
    simp [Dns.Name.flat] at this
  | l :: ls, k :: ks, valid, short, same => by
    have length := congrArg List.length same
    rw [Dns.Wire.flat_cons, Dns.Wire.flat_cons] at same length
    rw [Dns.Wire.flat_cons] at short
    simp only [List.length_append, List.length_cons] at length short
    obtain ⟨tag, same⟩ := List.cons.inj same
    have tag := congrArg UInt8.toNat tag
    rw [Dns.Wire.toUInt8_toNat (by omega), Dns.Wire.toUInt8_toNat (by omega)] at tag
    obtain ⟨rfl, -⟩ := List.append_inj same tag
    rw [flat_eq (List.forall_mem_cons.1 valid).2 (by omega) (List.append_cancel_left same)]

theorem flat_valid {n m : Dns.Name} (valid : n.Valid) (same : m.flat = n.flat) : m = n :=
  flat_eq valid.1 (Dns.Wire.length_flat n ▸ valid.2) same

end DnsResolver
