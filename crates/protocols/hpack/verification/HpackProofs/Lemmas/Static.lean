module

public import HpackProofs.Effect.Static

@[expose] public section

set_option autoImplicit false

/-! # The static table

Pure lookup facts over `Hpack.lookup` and `Hpack.staticTable`. Effect
lemmas for `hpack.static_entry` live in `HpackProofs.Effect.Static`. -/

namespace HpackRefines

/-- Indices 1 to 61 name the static table whatever the dynamic table holds. -/
theorem lookup_static (dyn : List Hpack.Field) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 61) :
    Hpack.lookup dyn i = Hpack.lookup [] i := by
  have hlt : i - 1 < Hpack.staticTable.length := by rw [Hpack.staticTable_length]; omega
  simp only [Hpack.lookup, show i ≠ 0 by omega, ↓reduceIte, List.append_nil,
    List.getElem?_append_left hlt]

/-- Indices above 61 name the dynamic table, newest first. -/
theorem lookup_dynamic (dyn : List Hpack.Field) (i : Nat) (h : 61 < i) :
    Hpack.lookup dyn i = dyn[i - 62]? := by
  have hle : Hpack.staticTable.length ≤ i - 1 := by rw [Hpack.staticTable_length]; omega
  simp only [Hpack.lookup, show i ≠ 0 by omega, ↓reduceIte, List.getElem?_append_right hle,
    Hpack.staticTable_length]
  congr 1

end HpackRefines
