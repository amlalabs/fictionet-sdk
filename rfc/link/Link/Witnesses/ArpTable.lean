import Link.Spec.ArpTable

/-! # What the rules of `ArpTable.lean` refuse -/

namespace Link
namespace Arp

/-- 10.0.0.2 at 02:00:00:00:00:02, in the table since time 0. -/
def heldSince0 : TimedTable := [(⟨0x0800, [10, 0, 0, 2], [2, 0, 0, 0, 0, 2]⟩, ⟨0, 0, true⟩)]

/-- The same pair at 02:00:00:00:00:03. -/
def moved : Entry := ⟨0x0800, [10, 0, 0, 2], [2, 0, 0, 0, 0, 3]⟩

/-- The new address supersedes the old one at once. -/
example : learned 1 heldSince0 moved = [(moved, ⟨1, 1, true⟩)] := by decide

/-- A pair with no entry is added. -/
example : learned 5 [] moved = [(moved, ⟨5, 5, true⟩)] := by decide

/-- The same pair learned again starts its timeout again, and not its lock time. -/
example : learned 1600 heldSince0 heldSince0[0].1 = [(heldSince0[0].1, ⟨1600, 0, true⟩)] := by decide

/-- It starts both when the pair was not a confirmed one. -/
example : learned 1600 [(moved, ⟨0, 0, false⟩)] moved = [(moved, ⟨1600, 1600, true⟩)] := by decide

/-- A table that forgets a request half a second old is refused. -/
example : ¬ Remembers 500 [([10, 0, 0, 2], 0)] [] := by
  intro keeps
  exact absurd (keeps _ (List.mem_singleton.mpr rfl) (by decide)) List.not_mem_nil

/-- One that forgets it after a second is not. -/
example : Remembers 1000 [([10, 0, 0, 2], 0)] [] := by
  intro request mem recent
  obtain rfl := List.mem_singleton.mp mem
  exact absurd recent (by decide)

end Arp
end Link
