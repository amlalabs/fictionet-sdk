import DhcpEngine.Lemmas.Server.Lib

/-! # Stored parameters, as the server's bodies read them

A restored or recorded parameter set (`server::Params`) keeps entries
(`Stored`: a code, a start and a length) over an array of octets.
`storedOctets` is an entry's value; `stored_end` and `stored_value_ok` read
the end and the value the way the table's bodies compute them. Nothing here
names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The octets of stored entry `e`: `e.length` octets from `e.start`. -/
def storedOctets (p : server.Params) (e : server.Stored) : List U8 :=
  (p.octets.val.drop e.start.val).take e.length.val


theorem stored_entries_len (p : server.Params) : p.entries.val.length = 154 := by simp

theorem stored_index (p : server.Params) (i : Usize) (h : i.val < 154) :
    Array.index_usize p.entries i = ok (p.entries.val[i.val]'(by rw [stored_entries_len]; exact h))
        := by
  simp [Array.index_usize, List.getElem?_eq_getElem (show i.val < p.entries.val.length by
    rw [stored_entries_len]; exact h)]

theorem usize_ge_2_32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem cast_usize_val {ty : UScalarTy} (x : UScalar ty) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_ge_2_32
  simp only [UScalarTy.numBits] at *
  omega

/-- The end of a stored entry, as the body computes it. -/
theorem stored_end (e : server.Stored) :
    ∃ en : Usize, UScalar.cast .Usize e.start + UScalar.cast .Usize e.length = ok en ∧
      en.val = e.start.val + e.length.val ∧
      (UScalar.cast .Usize e.start).val = e.start.val := by
  have hs16 : e.start.val < 2 ^ 16 := by scalar_tac
  have hl8 : e.length.val < 2 ^ 8 := by scalar_tac
  have hcs := cast_usize_val e.start (by omega)
  have hcl := cast_usize_val e.length (by omega)
  obtain ⟨en, hen, henv⟩ := ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize e.start) (y := UScalar.cast .Usize e.length)
      (by have := usize_ge_2_32; scalar_tac))
  exact ⟨en, hen, by omega, hcs⟩

/-- A range of an array of octets read: in bounds, and the octets there. -/
theorem range_index_ok {N : Usize} (a : Array U8 N) (st en : Usize) (s : Slice U8) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := st, «end» := en } = ok s ↔
      st.val ≤ en.val ∧ en.val ≤ N.val ∧ s.val = (a.val.drop st.val).take (en.val - st.val) := by
  rw [Array.index_SliceIndexRangeUsizeSlice]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  have hl : (Array.to_slice a).length = N.val := by simp [Array.to_slice, Slice.length]
  by_cases hc : st.val ≤ en.val ∧ en.val ≤ N.val
  · have hc' : st ≤ en ∧ en ≤ (Array.to_slice a).length := by
      refine ⟨(UScalar.le_equiv _ _).2 hc.1, ?_⟩
      rw [hl]; exact hc.2
    simp only [hc', and_self, ↓reduceIte]
    constructor
    · intro h
      have h' := ok_inj h
      subst h'
      refine ⟨hc.1, hc.2, ?_⟩
      simp [Array.to_slice, List.slice]
    · rintro ⟨-, -, hs⟩
      congr 1
      apply (Slice.eq_iff _ _).2
      rw [Slice.from_val, hs]
      simp [Array.to_slice, List.slice]
  · have hc' : ¬ (st ≤ en ∧ en ≤ (Array.to_slice a).length) := by
      rintro ⟨h1, h2⟩
      rw [hl] at h2
      exact hc ⟨(UScalar.le_equiv _ _).1 h1, h2⟩
    simp only [hc', ↓reduceIte]
    constructor
    · intro h; simp at h
    · rintro ⟨h1, h2, -⟩; exact absurd ⟨h1, h2⟩ hc

/-- The value of a stored entry inside the octets, read. -/
theorem stored_value_ok (p : server.Params) (e : server.Stored) (en : Usize)
    (henv : en.val = e.start.val + e.length.val)
    (hcs : (UScalar.cast .Usize e.start).val = e.start.val) (s : Slice U8) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) p.octets
        { start := UScalar.cast .Usize e.start, «end» := en } = ok s ↔
      e.start.val + e.length.val ≤ 308 ∧ s.val = storedOctets p e := by
  rw [range_index_ok, hcs, henv]
  have h1 : e.start.val + e.length.val - e.start.val = e.length.val := by omega
  rw [h1]
  simp only [storedOctets]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨by simpa using h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨by omega, by simpa using h2, h3⟩

/-- The value of a stored entry inside the octets, as a slice. -/
theorem stored_value_exists (p : server.Params) (e : server.Stored) (en : Usize)
    (henv : en.val = e.start.val + e.length.val)
    (hcs : (UScalar.cast .Usize e.start).val = e.start.val)
    (hin : e.start.val + e.length.val ≤ 308) :
    ∃ s : Slice U8, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) p.octets
        { start := UScalar.cast .Usize e.start, «end» := en } = ok s ∧
      s.val = storedOctets p e := by
  have hl : (storedOctets p e).length ≤ Usize.max := by
    have h1 : (storedOctets p e).length ≤ e.length.val := by
      simp only [storedOctets, List.length_take]
      omega
    have h2 : e.length.val < 2 ^ 8 := by scalar_tac
    have := usize_ge_2_32
    scalar_tac
  exact ⟨Slice.from (storedOctets p e) hl,
    (stored_value_ok p e en henv hcs _).2 ⟨hin, Slice.from_val _ _⟩, Slice.from_val _ _⟩

end DhcpServerEffect
