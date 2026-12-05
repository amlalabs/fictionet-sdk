module
public import Http1Engine.Lemmas.LengthBody.Basics
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

/-! # Octets: their count, their bytes, and their parts

`olen o`: the count `Octets::len` gives. `octets_len`: `len` is that count.
`octets_bytes`: the bytes a reader sees are all `olen o` of them, or none
(a range that does not lie inside its buffer). `octets_part`: a part from
`a` to `b` inside the octets has `b - a` octets, a range and a `Short`
alike. `tail_len`: `fields::tail` keeps the bytes from `at_` on. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-- The count `Octets::len` gives, as a number. -/
def olen {B : Type} : fictionet_core.byte_stream.octets.Octets B → Nat
  | .Range p => p.«end».val - p.start.val
  | .Short s => s.len.val

theorem usize_saturating_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A saturating sum that stays below the largest `usize` is the sum. -/
theorem usize_saturating_add_val {a b : Usize} {n : Nat} (hn : n < 2 ^ UScalarTy.Usize.numBits)
    (h : a.val + b.val ≤ n) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [core.num.Usize.saturating_add_val_eq]
  simp only [UScalar.max]
  omega

variable {B : Type} (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)

theorem octets_len (o : fictionet_core.byte_stream.octets.Octets B) :
    Ok (fictionet_core.byte_stream.octets.Octets.len aR o) fun k => k.val = olen o := by
  cases o with
  | Range p =>
    simp [fictionet_core.byte_stream.octets.Octets.len, fictionet_core.piece.Piece.len, olen,
      usize_saturating_sub_val]
  | Short s =>
    simp [fictionet_core.byte_stream.octets.Octets.len,
      fictionet_core.byte_stream.octets.Short.impl.len, olen]

/-- The bytes a reader sees are all of them, or none (an unreadable range). -/
theorem octets_bytes (o : fictionet_core.byte_stream.octets.Octets B) :
    Ok (fictionet_core.byte_stream.octets.Octets.bytes aR o) fun sl =>
      sl.length = olen o ∨ sl.length = 0 := by
  intro sl h
  cases o with
  | Range p =>
    simp only [fictionet_core.byte_stream.octets.Octets.bytes,
      fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref] at h
    ok_simp h
    obtain ⟨s, -, o, ho, h⟩ := h
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
    split at ho
    · rename_i hin
      simp only [ok_eq_ok] at ho
      subst ho
      simp only [ok_eq_ok] at h
      subst h
      left
      simp only [olen, Slice.length, Slice.from_val, List.slice_length]
      simp only [UScalar.le_equiv, Slice.length] at hin
      omega
    · simp only [ok_eq_ok] at ho
      subst ho
      simp only [ok_eq_ok] at h
      subst h
      right
      simp [Array.to_slice]
  | Short s =>
    simp only [fictionet_core.byte_stream.octets.Octets.bytes,
      fictionet_core.byte_stream.octets.Short.bytes] at h
    ok_simp h
    obtain ⟨t, ht, o, ho, h⟩ := h
    simp only [lift, ok_eq_ok] at ht
    subst ht
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at ho
    split at ho
    · rename_i hin
      simp only [ok_eq_ok] at ho
      subst ho
      simp only [ok_eq_ok] at h
      subst h
      left
      simp only [olen, Slice.length, Slice.from_val, List.slice_length] at hin ⊢
      omega
    · simp only [ok_eq_ok] at ho
      subst ho
      simp only [ok_eq_ok] at h
      subst h
      right
      simp [Array.to_slice]

/-- The copy loop of `Short::part` ends having counted one octet for each
place from `from` up to `stop`. -/
theorem short_part_loop (a : Array U8 64#usize) (stop : Usize) :
    ∀ x : fictionet_core.byte_stream.octets.Short × Usize × Usize,
      Ok (loop (fun (y : fictionet_core.byte_stream.octets.Short × Usize × Usize) =>
          fictionet_core.byte_stream.octets.Short.part_loop.body a stop y.1 y.2.1 y.2.2) x)
        fun r => r.2.val = x.2.2.val + (stop.val - x.2.1.val) := by
  apply loop.fixpoint_induct
    (motive := fun f => ∀ x : fictionet_core.byte_stream.octets.Short × Usize × Usize,
      Ok (f x) fun (r : fictionet_core.byte_stream.octets.Short × Usize) =>
        r.2.val = x.2.2.val + (stop.val - x.2.1.val))
  · exact Ok.admissible1 (fun (x : fictionet_core.byte_stream.octets.Short × Usize × Usize) (r : fictionet_core.byte_stream.octets.Short × Usize) =>
      r.2.val = x.2.2.val + (stop.val - x.2.1.val))
  · intro f ih x r h
    dsimp only at h
    ok_simp h
    obtain ⟨c, hc, h⟩ := h
    simp only [fictionet_core.byte_stream.octets.Short.part_loop.body] at hc
    split at hc
    · rename_i hlt
      have hlt' := (UScalar.lt_equiv _ _).mp hlt
      ok_simp hc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, from1, hf, to1, ht, hcc⟩ := hc
      subst hcc
      have := ih _ r h
      have := uadd_ok hf
      have := uadd_ok ht
      have h1 : (1#usize : Usize).val = 1 := by simp
      simp only at *
      omega
    · rename_i hge
      have hge' := (UScalar.lt_equiv _ _).not.mp hge
      ok_simp hc
      subst hc
      simp only [ok_eq_ok] at h
      subst h
      simp only
      omega

/-- A part inside the octets has exactly the octets asked for. -/
theorem octets_part (o : fictionet_core.byte_stream.octets.Octets B) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ olen o) :
    Ok (fictionet_core.byte_stream.octets.Octets.part aR cB o a b) fun p =>
      olen p = b.val - a.val := by
  intro p h
  cases o with
  | Range q =>
    simp only [olen] at hb
    simp only [fictionet_core.byte_stream.octets.Octets.part] at h
    ok_simp h
    obtain ⟨r0, h0, r1, h1, len, hlen, r2, h2, h⟩ := h
    subst h
    simp only [fictionet_core.piece.Piece.Insts.CoreCloneClone.clone, lift,
      core.clone.impls.CloneUsize.clone] at h0
    ok_simp h0
    obtain ⟨t, -, _, rfl, _, rfl, rfl⟩ := h0
    simp only [fictionet_core.piece.Piece.skip, fictionet_core.piece.Piece.len, lift] at h1
    ok_simp h1
    obtain ⟨_, rfl, _, rfl, _, rfl, rfl⟩ := h1
    have hlv : len.val = b.val - a.val := by
      split at hlen
      · exact (usub_ok hlen).2
      · rename_i hn
        have := (UScalar.lt_equiv _ _).not.mp hn
        simp only [ok_eq_ok] at hlen
        subst hlen
        have h0 : (0#usize : Usize).val = 0 := by simp
        omega
    have hs := q.start.hBounds
    have he := q.«end».hBounds
    simp only [fictionet_core.piece.Piece.truncate, fictionet_core.piece.Piece.len, lift] at h2
    generalize hmin : core.cmp.impls.OrdUsize.min a
      (core.num.Usize.saturating_sub q.«end» q.start) = m at h2
    have hm : m.val = a.val := by
      subst hmin
      simp only [core.cmp.impls.OrdUsize.min_val, usize_saturating_sub_val]
      omega
    generalize hst0 : core.num.Usize.saturating_add q.start m = st at h2
    have hst : st.val = q.start.val + a.val := by
      subst hst0
      rw [usize_saturating_add_val (a := q.start) (b := m)
        (n := q.start.val + (q.«end».val - q.start.val)) (by omega) (by omega)]
      omega
    ok_simp h2
    obtain ⟨_, rfl, h2⟩ := h2
    split at h2
    · rename_i hlt
      have hlt' := (UScalar.lt_equiv _ _).mp hlt
      ok_simp h2
      obtain ⟨_, rfl, rfl⟩ := h2
      simp only [olen]
      rw [usize_saturating_add_val (a := st) (b := len)
        (n := q.start.val + (q.«end».val - q.start.val)) (by omega) (by omega)]
      omega
    · rename_i hge
      have hge' := (UScalar.lt_equiv _ _).not.mp hge
      ok_simp h2
      subst h2
      simp only [olen]
      rw [usize_saturating_sub_val] at hge'
      omega
  | Short s =>
    simp only [olen] at hb
    simp only [fictionet_core.byte_stream.octets.Octets.part,
      fictionet_core.byte_stream.octets.Short.part,
      fictionet_core.byte_stream.octets.Short.part_loop] at h
    ok_simp h
    obtain ⟨_, ⟨out, -, stop, hstop, o1, cnt, hl, rfl⟩, rfl⟩ := h
    have hstopv : stop.val = b.val := by
      split at hstop
      · simp only [ok_eq_ok] at hstop; subst hstop; rfl
      · rename_i hn
        have := (UScalar.lt_equiv _ _).not.mp hn
        simp only [ok_eq_ok] at hstop; subst hstop; omega
    have := short_part_loop s.octets stop (out, a, 0#usize) _ hl
    have h0 : (0#usize : Usize).val = 0 := by simp
    simp only [olen] at this ⊢
    omega

theorem tail_len (sl : Slice U8) (at_ : Usize) :
    Ok (fields.tail sl at_) fun t => t.length = sl.length - at_.val := by
  intro t h
  simp only [fields.tail] at h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at ho
  split at ho
  · simp only [ok_eq_ok] at ho
    subst ho
    simp only [ok_eq_ok] at h
    subst h
    simp [Slice.length]
  · rename_i hn
    simp only [ok_eq_ok] at ho
    subst ho
    simp only [ok_eq_ok] at h
    subst h
    simp only [Slice.length] at hn
    simp [Array.to_slice, Slice.length]
    omega

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.octets_len
#print axioms Http1EngineLengthBody.octets_bytes
#print axioms Http1EngineLengthBody.octets_part
#print axioms Http1EngineLengthBody.tail_len
