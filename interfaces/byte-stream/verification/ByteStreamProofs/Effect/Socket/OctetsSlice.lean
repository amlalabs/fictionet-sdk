module

public import ByteStreamProofs.Effect.Socket.ResultBind
import all FictionetCore.Groups.byte_stream_octets_Octets_new
import all FictionetCore.Groups.byte_stream_octets_Octets_part
import all FictionetCore.Groups.piece_Piece
import all FictionetCore.Groups.piece_Piece_len
import all FictionetCore.Groups.piece_Piece_new
import all FictionetCore.Groups.piece_Piece_skip
import all FictionetCore.Groups.piece_Piece_truncate

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace SocketEffect

variable {B : Type}

/-- Cloning a buffer preserves the byte slice exposed by `view`. -/
def ClonePreservesView (cl : core.clone.Clone B) (view : B → Slice U8) : Prop :=
  ∀ b b', cl.clone b = ok b' → view b' = view b

/-- Writing back a mutated slice updates the buffer's `view` to that slice. -/
def AsMutUpdatesView (asMut : core.convert.AsMut B (Slice U8)) (view : B → Slice U8) : Prop :=
  ∀ b sMut back d, asMut.as_mut b = ok (sMut, back) → view (back d) = d

/-- `Slice::get_mut(..cap)` returns a slice of length `cap`. -/
theorem slice_get_mut_len {s : Slice U8} {cap : Usize} {dst : Slice U8}
    {gback : Option (Slice U8) → Slice U8}
    (hget : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := cap } =
      ok (some dst, gback)) :
    dst.val.length = cap.val := by
  simp only [core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at hget
  split at hget
  · rename_i hle
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hget
    obtain ⟨hd, _⟩ := hget; subst hd
    simp [List.slice]
    have : cap.val ≤ s.val.length := hle
    omega
  · simp at hget

/-- Writing `dst1` (of length `cap`) back through `Slice::get_mut(..cap)` sets
the first `cap` octets of the backing slice to `dst1`. -/
theorem slice_get_mut_prefix {s : Slice U8} {cap : Usize} {dst dst1 : Slice U8}
    {gback : Option (Slice U8) → Slice U8}
    (hget : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := cap } =
      ok (some dst, gback))
    (hlen : dst1.val.length = cap.val) :
    (gback (some dst1)).val = dst1.val ++ s.val.drop cap.val := by
  simp only [core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at hget
  split at hget
  · rename_i hle
    simp only [ok.injEq, Prod.mk.injEq] at hget
    obtain ⟨_, hg⟩ := hget
    subst hg
    dsimp only
    have hclen : (s.val.slice 0 cap.val).length = cap.val := by
      simp [List.slice]
      have : cap.val ≤ s.val.length := hle
      omega
    have hdstlen : dst1.length = (s.val.slice 0 cap.val).length := by
      rw [hclen]; exact hlen
    simp only [hdstlen, List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add]
    simp only [hclen, ↓reduceDIte, Slice.from_val, Nat.sub_zero]
    have hmin : min cap.val s.val.length = cap.val := Nat.min_eq_left hle
    rw [hmin, List.take_of_length_le (by omega)]
  · simp at hget

/-- `Octets.new` followed by `Octets.part 0 taken` exposes the first `taken`
octets of `view buf`. -/
theorem octets_prefix_effect (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    (clLaw : ClonePreservesView cl view)
    {buf : B} {taken : Usize} {o2 span : Octets B}
    (hnew : Octets.new inst buf = ok o2)
    (hpart : Octets.part inst cl o2 0#usize taken = ok span) :
    OctetsProofs.contents view span = (view buf).val.take taken.val := by
  unfold Octets.new piece.Piece.new at hnew
  simp only [law buf, bind_ok, ok.injEq] at hnew
  subst hnew
  unfold Octets.part at hpart
  dsimp only at hpart
  obtain ⟨range, hcl, hpart⟩ := bind_eq_ok_elim hpart
  unfold piece.Piece.Insts.CoreCloneClone.clone at hcl
  obtain ⟨buf', hclb, hcl⟩ := bind_eq_ok_elim hcl
  simp only [lift, core.clone.impls.CloneUsize.clone, bind_ok, ok.injEq] at hcl
  subst hcl
  have hvb : view buf' = view buf := clLaw buf buf' hclb
  unfold piece.Piece.skip at hpart
  simp only [OctetsProofs.piece_len_spec, bind_ok, lift] at hpart
  have hmin0 : core.cmp.impls.OrdUsize.min 0#usize
      (core.num.Usize.saturating_sub (Slice.len (view buf)) 0#usize) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [core.cmp.impls.OrdUsize.min]
  have hadd0 : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq]
    scalar_tac
  rw [hmin0, hadd0] at hpart
  have hlenVal : (if 0#usize < taken then taken - 0#usize else ok 0#usize) = ok taken := by
    by_cases hpos : 0#usize < taken
    · rw [ite_t hpos]
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.sub_spec (x := taken) (y := 0#usize) (by scalar_tac))
      have heq : v = taken := UScalar.eq_of_val_eq (by have := hvv.1; simp at this; exact this)
      simpa [heq] using hv
    · rw [ite_f hpos]
      have hz : taken = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0#usize).val < taken.val := hpos
        simp at this ⊢; omega
      rw [hz]
  rw [hlenVal, bind_ok] at hpart
  unfold piece.Piece.truncate at hpart
  simp only [OctetsProofs.piece_len_spec, bind_ok] at hpart
  have hsub0 : (core.num.Usize.saturating_sub (Slice.len (view buf)) 0#usize).val =
      (view buf).val.length := by
    rw [OctetsProofs.usize_saturating_sub_val]
    simp [Slice.len]
  by_cases hlt : taken < core.num.Usize.saturating_sub (Slice.len (view buf)) 0#usize
  · rw [ite_t hlt] at hpart
    simp only [lift, bind_ok, ok.injEq] at hpart
    subst hpart
    have haddT : (core.num.Usize.saturating_add 0#usize taken).val = taken.val := by
      rw [core.num.Usize.saturating_add_val_eq]
      scalar_tac
    simp [OctetsProofs.contents, hvb, haddT]
  · rw [ite_f hlt] at hpart
    simp only [bind_ok, ok.injEq] at hpart
    subst hpart
    have hge : (view buf).val.length ≤ taken.val := by
      have : ¬ taken.val < (core.num.Usize.saturating_sub (Slice.len (view buf)) 0#usize).val := hlt
      omega
    simp [OctetsProofs.contents, hvb, Slice.len, List.take_of_length_le hge]

end SocketEffect
