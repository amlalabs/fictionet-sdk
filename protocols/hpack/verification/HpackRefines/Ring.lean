module

public import Aeneas

@[expose] public section

set_option autoImplicit false

/-! # Rings of octets

The dynamic table keeps its entries' octets in a ring of `R` cells. Entry
octets live at consecutive virtual positions, and virtual position `x` is
cell `x % R`. Live entries occupy a window of at most `R` virtual positions,
so their cells are distinct, and a write just past the window touches no
live cell. This file states that arithmetic; it imports no translation. -/

namespace HpackRefines.Ring

/-- The `len` cells of `buf` from cell `start`, wrapping at the end. -/
def read {α : Type} [Inhabited α] (buf : List α) (start len : Nat) : List α :=
  (List.range len).map fun i => buf.getD ((start + i) % buf.length) default

/-- `buf` with `bs` written from cell `here`, wrapping at the end: cell `c`
takes `bs[i]` when `c` is `i` cells after `here` for some `i < bs.length`. -/
def write {α : Type} [Inhabited α] (buf : List α) (here : Nat) (bs : List α) : List α :=
  (List.range buf.length).map fun c =>
    let i := (c + buf.length - here) % buf.length
    if i < bs.length then bs.getD i default else buf.getD c default

theorem length_read {α : Type} [Inhabited α] (buf : List α) (start len : Nat) :
    (read buf start len).length = len := by simp [read]

theorem length_write {α : Type} [Inhabited α] (buf : List α) (here : Nat) (bs : List α) :
    (write buf here bs).length = buf.length := by simp [write]

/-- Cells `d` apart, with `d` below the ring size, as offsets from a cell. -/
theorem offset_mod (R x d : Nat) (hx : x < R) (hd : d < R) :
    ((x + d) % R + R - x) % R = d := by
  by_cases wrap : x + d < R
  · rw [Nat.mod_eq_of_lt wrap]
    have : x + d + R - x = d + R := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hlt : x + d - R < R := by omega
    have : (x + d) % R = x + d - R := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
    rw [this]
    have : x + d - R + R - x = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]

/-- The offset from virtual position `a` to virtual position `b`, read on
the ring's cells. -/
theorem cell_offset (R base a b : Nat) (hR : 0 < R) (hab : a ≤ b) (hd : b - a < R) :
    ((base + b) % R + R - (base + a) % R) % R = b - a := by
  have hx := Nat.mod_lt (base + a) hR
  have split : (base + b) % R = ((base + a) % R + (b - a)) % R := by
    have : base + b = base + a + (b - a) := by omega
    rw [this, Nat.add_mod (base + a), Nat.mod_eq_of_lt hd]
  rw [split]
  exact offset_mod R _ _ hx hd

theorem getD_write {α : Type} [Inhabited α] (buf : List α) (here : Nat) (bs : List α) (c : Nat)
    (hc : c < buf.length) :
    (write buf here bs).getD c default =
      let i := (c + buf.length - here) % buf.length
      if i < bs.length then bs.getD i default else buf.getD c default := by
  simp [write, List.getD_eq_getElem?_getD, hc]

/-- Reading back what was written. -/
theorem read_write_self {α : Type} [Inhabited α] (buf : List α) (here : Nat) (bs : List α)
    (hat : here < buf.length) (hn : bs.length ≤ buf.length) :
    read (write buf here bs) here bs.length = bs := by
  apply List.ext_getElem
  · simp [length_read]
  · intro i h1 h2
    simp only [length_read] at h1
    have hR : 0 < buf.length := by omega
    have hc : (here + i) % buf.length < buf.length := Nat.mod_lt _ hR
    simp only [read, List.getElem_map, List.getElem_range, length_write]
    rw [getD_write buf here bs _ hc]
    have off : ((here + i) % buf.length + buf.length - here) % buf.length = i := by
      have := cell_offset buf.length here 0 i hR (Nat.zero_le _) (by omega)
      simpa [Nat.mod_eq_of_lt hat] using this
    simp only [off, h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      Option.getD_some]

/-- A write leaves alone every cell it does not reach: reading `len` cells
from `start` gives what it gave before when each of them is at least
`bs.length` cells after `here`. -/
theorem read_write_other {α : Type} [Inhabited α] (buf : List α) (here start len : Nat)
    (bs : List α)
    (clear : ∀ i < len, bs.length ≤ ((start + i) % buf.length + buf.length - here) % buf.length) :
    read (write buf here bs) start len = read buf start len := by
  apply List.ext_getElem
  · simp [length_read]
  · intro i h1 h2
    simp only [length_read] at h1
    simp only [read, List.getElem_map, List.getElem_range, length_write]
    by_cases hR : buf.length = 0
    · simp [hR, write]
    · have hc : (start + i) % buf.length < buf.length := Nat.mod_lt _ (by omega)
      rw [getD_write buf here bs _ hc]
      have far := clear i h1
      simp only [show ¬ ((start + i) % buf.length + buf.length - here) % buf.length < bs.length
        by omega, ↓reduceIte]

/-- Reading `a + b` cells is reading `a` then `b`. -/
theorem read_append {α : Type} [Inhabited α] (buf : List α) (start a b : Nat) :
    read buf start (a + b) = read buf start a ++ read buf (start + a) b := by
  apply List.ext_getElem
  · simp [length_read]
  · intro i h1 h2
    simp only [length_read] at h1
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simpa [length_read] using hi)]
      simp [read]
    · rw [List.getElem_append_right (by simpa [length_read] using hi)]
      simp only [read, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 2
      omega

/-- Reading from a cell is reading from the same cell taken modulo the
ring size. -/
theorem read_mod {α : Type} [Inhabited α] (buf : List α) (start len : Nat) :
    read buf (start % buf.length) len = read buf start len := by
  apply List.ext_getElem
  · simp [length_read]
  · intro i h1 h2
    simp only [read, List.getElem_map, List.getElem_range]
    congr 1
    by_cases hR : buf.length = 0
    · simp [hR]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

end HpackRefines.Ring
