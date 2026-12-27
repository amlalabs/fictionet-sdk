module
public import Http1Engine.Effect.Core.Queue
public import OctetsProofs
import all Aeneas.Std.Scalar.SaturatingOps
import all FictionetCore.Groups.byte_stream_octets_Octets_bytes
import all FictionetCore.Groups.byte_stream_octets_Octets_part
import all FictionetCore.Groups.byte_stream_octets_Short_bytes
import all FictionetCore.Groups.byte_stream_octets_Short_part_loop_body
import all FictionetCore.Groups.piece_Piece
import all FictionetCore.Groups.piece_Piece_Insts_CoreConvertAsRefSliceU8_as_ref
import all FictionetCore.Groups.piece_Piece_len
import all FictionetCore.Groups.piece_Piece_skip
import all FictionetCore.Groups.piece_Piece_truncate
@[expose] public section

/-! # Effect lemmas for `Octets`, `Short.part`, and `fields.tail` -/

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
  rw [OctetsProofs.len_spec]
  intro k hk
  simp only [ok_eq_ok] at hk
  subst hk
  cases o with
  | Range p => simp [OctetsProofs.length, olen, usize_saturating_sub_val]
  | Short s => rfl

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
    obtain ⟨s, -, h⟩ := h
    obtain ⟨o, ho, h⟩ := h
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
    obtain ⟨t, ht, h⟩ := h
    obtain ⟨o, ho, h⟩ := h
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

/-- Reading a valid inline span returns its array prefix. -/
theorem short_bytes_run (s : fictionet_core.byte_stream.octets.Short)
    (fits : s.len.val ≤ s.octets.val.length) :
    ∃ bytes, fictionet_core.byte_stream.octets.Octets.bytes aR (.Short s) = ok bytes ∧
      bytes.val = s.octets.val.take s.len.val := by
  unfold fictionet_core.byte_stream.octets.Octets.bytes fictionet_core.byte_stream.octets.Short.bytes
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split
  · simp only [bind_ok]
    exact ⟨_, rfl, by simp [List.slice, Array.to_slice]⟩
  · rename_i outside
    exfalso
    apply outside
    simpa [UScalar.le_equiv, Slice.length, Array.to_slice] using fits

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
  · exact Ok.admissible1 (fun (x : fictionet_core.byte_stream.octets.Short × Usize × Usize)
      (r : fictionet_core.byte_stream.octets.Short × Usize) =>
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
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨_, hc⟩ := hc
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨_, hc⟩ := hc
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨_, _, hc⟩ := hc
      obtain ⟨from1, hf, hc⟩ := hc
      obtain ⟨to1, ht, hcc⟩ := hc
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
    obtain ⟨r0, h0, h⟩ := h
    obtain ⟨r1, h1, h⟩ := h
    obtain ⟨len, hlen, h⟩ := h
    obtain ⟨r2, h2, h⟩ := h
    subst h
    simp only [fictionet_core.piece.Piece.Insts.CoreCloneClone.clone, lift,
      core.clone.impls.CloneUsize.clone] at h0
    ok_simp h0
    obtain ⟨t, -, h0⟩ := h0
    obtain ⟨_, rfl, h0⟩ := h0
    obtain ⟨_, rfl, rfl⟩ := h0
    simp only [fictionet_core.piece.Piece.skip, OctetsProofs.piece_len_spec, lift] at h1
    ok_simp h1
    obtain ⟨_, rfl, h1⟩ := h1
    obtain ⟨_, rfl, h1⟩ := h1
    obtain ⟨_, rfl, rfl⟩ := h1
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
    simp only [fictionet_core.piece.Piece.truncate, OctetsProofs.piece_len_spec, lift] at h2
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
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨out, -, h⟩ := h
    obtain ⟨stop, hstop, h⟩ := h
    obtain ⟨o1, cnt, hl, rfl⟩ := h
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

end Http1EngineLengthBody
