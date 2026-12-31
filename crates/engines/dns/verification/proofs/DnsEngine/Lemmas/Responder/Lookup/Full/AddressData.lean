import DnsEngine.Lemmas.Responder.Lookup.Full.Saying

/-! # The addresses of a reply have no more data than the store

Each address record of a reply is a row of the store, and no two of them are the same record, so their data are different octets of the store
(`Apart`). `addressData` counts these octets. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}

/-- The octet `k` of the store is data of an address record that the reply has. -/
def InAddress (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (L : Secs) (k : Nat) : Prop :=
  ∃ row ∈ recordRows MI s, row.data.val ≤ k ∧ k < row.data.val + row.data_len.val ∧
    ∃ x, rrOf (octetsOf MI s) row = some x ∧ ∃ y ∈ L.gl ++ L.ex, Dns.SameRR y x

open Classical in
/-- How many octets of the store are data of the reply's address records. -/
noncomputable def addressData (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (L : Secs) : Nat :=
  ((Finset.range (octetsOf MI s).length).filter (InAddress MI s L)).card

theorem addressData_le (L : Secs) : addressData MI s L ≤ (octetsOf MI s).length := by
  classical exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

theorem addressData_none {L : Secs} (none_ : L.gl ++ L.ex = []) : addressData MI s L = 0 := by
  simp [addressData, InAddress, none_]

theorem addressData_keeps {s' : responder.Server M Z R B O S X} {k : Nat} (keeps : Keeps MI k s s') (L : Secs) :
    addressData MI s' L = addressData MI s L := by
  obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI keeps
  have same : InAddress MI s' L = InAddress MI s L := by unfold InAddress; rw [rows, octets]
  unfold addressData
  rw [same, octets]

/-- A new address record adds its data. -/
theorem addressData_add {config : responder.Config} (good : StoreGood MI config s) {L : Secs} {part : responder.resolve.Part}
    (additional : part = .Glue ∨ part = .Extra) {row : responder.RecordRow} (held : row ∈ recordRows MI s) {x : Dns.RR}
    (rowOk : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row x) (new : ∀ y ∈ L.gl ++ L.ex, ¬ Dns.SameRR y x) :
    addressData MI s L + row.data_len.val ≤ addressData MI s (L.add part x) := by
  classical
  have octets := good.sizes.octets
  have inside := rowOk.data
  have mem {y : Dns.RR} : y ∈ (L.add part x).gl ++ (L.add part x).ex ↔ y ∈ L.gl ++ L.ex ∨ y = x := by
    rcases additional with rfl | rfl <;> simp [Secs.add] <;> tauto
  have apart : Disjoint ((Finset.range (octetsOf MI s).length).filter (InAddress MI s L))
      (Finset.Ico row.data.val (row.data.val + row.data_len.val)) := by
    refine Finset.disjoint_left.mpr fun k old here => ?_
    obtain ⟨-, other, otherHeld, low, high, z, isZ, y, isThere, same⟩ := Finset.mem_filter.mp old
    obtain ⟨low', high'⟩ := Finset.mem_Ico.mp here
    refine (good.apart other otherHeld row held).elim (fun sameRow => ?_) (by omega)
    rw [sameRow] at isZ
    obtain rfl := Option.some.inj (isZ.symm.trans rowOk.rr)
    exact new y isThere same
  rw [← Nat.add_sub_cancel_left (n := row.data.val) (m := row.data_len.val), ← Nat.card_Ico, addressData,
    ← Finset.card_union_of_disjoint (by simpa using apart)]
  refine Finset.card_le_card fun k at_ => ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at at_ ⊢
  rcases at_ with ⟨lt, other, otherHeld, low, high, z, isZ, y, isThere, same⟩ | ⟨low, high⟩
  · exact ⟨lt, other, otherHeld, low, high, z, isZ, y, mem.mpr (.inl isThere), same⟩
  · exact ⟨by omega, row, held, low, high, x, rowOk.rr, x, mem.mpr (.inr rfl), sameRR_refl x⟩

end DnsResponderFull
