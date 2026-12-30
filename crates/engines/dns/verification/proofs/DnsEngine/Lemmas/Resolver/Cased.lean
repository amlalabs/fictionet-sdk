import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Lemmas.Names.Wire
import DnsEngine.Lemmas.Resolver.FlatName
import DnsEngine.Lemmas.Resolver.QueryMessage

/-! # A name with other letters

`Name::with_case` gives the same name: only the case of its letters is another. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

theorem canon_valid {n : Dns.Name} (valid : n.Valid) : n.canon.Valid := by
  refine ⟨fun l mem => ?_, by rw [DnsNameWire.wireLength_canon]; exact valid.2⟩
  obtain ⟨own, old, rfl⟩ := List.mem_map.1 mem
  simpa [Dns.Label.Valid, Dns.Label.canon] using valid.1 own old

/-- A length octet is no letter. -/
theorem flat_canon {n : Dns.Name} (valid : n.Valid) :
    n.canon.flat = n.flat.map Dns.foldCase := by
  have length : ∀ k : Nat, k ≤ 63 → Dns.foldCase k.toUInt8 = k.toUInt8 := by decide
  have labels := valid.1
  clear valid
  induction n with
  | nil => rfl
  | cons l rest ih =>
    have here : Dns.Name.canon (l :: rest) = l.canon :: Dns.Name.canon rest := rfl
    rw [here, DnsNameWire.name_flat_cons, DnsNameWire.name_flat_cons,
      ih fun l mem => labels l (List.mem_cons_of_mem _ mem)]
    simp [Dns.Label.canon, length _ (labels l (by simp)).2]

/-- The question with the name in the case of a draw asks for the same name. -/
theorem cased_named {q : Question} {n : Dns.Name} (valid : n.Valid)
    (named : DnsQueryWire.nameOf q = n.flat) {case : Array U8 32#usize} {cased : names.Name}
    (run : names.Name.with_case q.name case = ok cased) :
    ∃ n' : Dns.Name, n'.Valid ∧ DnsQueryWire.nameOf { q with «name» := cased } = n'.flat ∧
      Dns.Name.Equiv n' n := by
  obtain ⟨n', valid', named'⟩ :=
    DnsEngineNames.with_case_preserves_valid _ cased _ run ⟨n, valid, named⟩
  refine ⟨n', valid', named', flat_valid (canon_valid valid) ?_⟩
  rw [flat_canon valid, flat_canon valid', ← named, ← named']
  obtain ⟨len, folds⟩ := DnsEngineNames.with_case_preserves_foldCase _ cased _ run
  have short : ∀ nm : names.Name, nm.len.val ≤ nm.wire.val.length := fun nm => by
    rw [nm.wire.property]; scalar_tac
  have shortOwn := short q.name
  have shortCased := short cased
  refine List.ext_getElem (by simp [DnsQueryWire.nameOf, len]) fun i low high => ?_
  have inside : i < cased.len.val := by simp at low; omega
  have same := folds i inside
  rw [len] at inside
  simpa [DnsQueryWire.nameOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < cased.wire.val.length by rw [len] at shortCased; omega),
    List.getElem?_eq_getElem (show i < q.name.wire.val.length by omega)] using same

end DnsResolver
