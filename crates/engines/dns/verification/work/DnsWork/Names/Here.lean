import DnsEngine.Lemmas.Responder.Lookup.Returns.Names
import DnsWork.Names.Ends

/-! # A valid name ends within 255 octets -/

open Aeneas Aeneas.Std Result
open DnsEngineNames DnsNameWire DnsResponderLookupReturns

set_option autoImplicit false

namespace DnsWork

theorem ends_of_flat {x : Slice U8} {n : Dns.Name} (valid : ∀ label ∈ n, Dns.Label.Valid label) {a : Nat} {rest : Dns.Bytes}
    (at_ : (x.val.drop a).map u8ToByte = n.flat ++ rest) {m : Nat} (long : n.wireLength ≤ m) : Ends x a m := by
  induction n generalizing a m with
  | nil => exact .root (at_root at_)
  | cons label labels ih =>
    obtain ⟨tag, here⟩ := at_label (valid label (List.mem_cons_self ..)) at_
    have size := here.tag_val
    have long : label.length + 1 + Dns.Name.wireLength labels ≤ m := long
    have tail := ih (fun l mem => valid l (List.mem_cons_of_mem _ mem)) here.after (m := m - tag.val - 1) (by omega)
    have ends := Ends.label here.read (m := m - tag.val - 1) (by rw [show a + tag.val + 1 = a + 1 + label.length by omega]; exact tail)
    rwa [show m - tag.val - 1 + tag.val + 1 = m by omega] at ends

/-- An ancestor is shorter by at least two octets for each label. -/
theorem drop_short {n : Dns.Name} (valid : ∀ label ∈ n, Dns.Label.Valid label) {k : Nat} (few : k ≤ n.length) :
    Dns.Name.wireLength (n.drop k) + 2 * k ≤ n.wireLength := by
  induction n generalizing k with
  | nil => simp_all
  | cons label labels ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih (fun l mem => valid l (List.mem_cons_of_mem _ mem)) (Nat.le_of_succ_le_succ few)
      have := (valid label (List.mem_cons_self ..)).1
      have : Dns.Name.wireLength (label :: labels) = label.length + 1 + Dns.Name.wireLength labels := rfl
      rw [List.drop_succ_cons]
      omega

end DnsWork

/-- A name that the lookup reads ends within 255 octets. -/
theorem DnsResponderLookupReturns.NameHere.ends {x : Slice U8} {a : Usize} {n : Dns.Name} (here : NameHere x a n) :
    DnsWork.Ends x a.val 255 := by
  obtain ⟨_, starts⟩ := here.starts
  exact DnsWork.ends_of_flat here.valid.1 starts here.valid.2
