import Link.Spec.ArpTable

/-! # What the rules of `ArpTable.lean` refuse -/

namespace Link
namespace Arp

/-- 10.0.0.2 at 02:00:00:00:00:02, in the table since time 0. -/
def heldSince0 : TimedTable := [(⟨0x0800, [10, 0, 0, 2], [2, 0, 0, 0, 0, 2]⟩, ⟨0, 0, true⟩)]

/-- The same pair at 02:00:00:00:00:03. -/
def moved : Entry := ⟨0x0800, [10, 0, 0, 2], [2, 0, 0, 0, 0, 3]⟩

/-- With no lock time the new address supersedes the old one at once. -/
example : learned 0 999 heldSince0 moved = [(moved, ⟨999, 999, true⟩)] := by decide

/-- With Linux's second it does from 1,000 ms on. -/
example : learned 1000 999 heldSince0 moved = heldSince0 := by decide

example : learned 1000 1000 heldSince0 moved = [(moved, ⟨1000, 1000, true⟩)] := by decide

/-- A pair with no entry is added. -/
example : learned 1000 5 [] moved = [(moved, ⟨5, 5, true⟩)] := by decide

/-- The same pair learned again starts both its times again. -/
example : learned 1000 1600 heldSince0 heldSince0[0].1 = [(heldSince0[0].1, ⟨1600, 1600, true⟩)] := by decide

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
