import IpLayer.Lemmas.WireMut

/-! # Fields copied into a slice one after another

A copy into `s[a..b]` is `wr` at `a` (`copy_range_ok`), an octet written is `wr` of one octet
(`update_ok`), and writes that follow each other join (`Wrote`). `withChecksum_at` says what the
checksum of a message is when its field is named. -/

open Aeneas Aeneas.Std Result
open IpLayerWire FictionetSpec.Ip IcmpChecksum
open Ipv4Write (wr wr_length setSlice_wr)
set_option autoImplicit false

namespace IpLayerMulticast

/-- Copying `w` into `h[a..b]`: the window, the copy and the write-back. -/
theorem copy_range_ok (h w : Slice U8) (a b : Usize) (hw : a.val + w.length = b.val)
    (hb : b.val ≤ h.length) :
    ∃ part back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        h { start := a, «end» := b } = ok (part, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part w = ok w ∧
      (back w).val = wr h.val a.val w.val := by
  obtain ⟨part, back, run, post⟩ :=
    range_index_mut_ok h { start := a, «end» := b } (by simp only []; omega) hb
  have pl : part.length = b.val - a.val := post.length_eq
  have e : core.slice.Slice.copy_from_slice core.marker.CopyU8 part w = ok w := by
    obtain ⟨s2, e, v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part w (by omega))
    rw [e, v]
  refine ⟨part, back, run, e, ?_⟩
  rw [post.back_eq]
  have lw : w.val.length = w.length := rfl
  have lh : h.val.length = h.length := rfl
  exact setSlice_wr _ _ _ (by simp only []; omega)

/-- Writing one octet. -/
theorem update_ok (h : Slice U8) (i : Usize) (x : U8) (hi : i.val < h.length) :
    ∃ h', Slice.update h i x = ok h' ∧ h'.val = wr h.val i.val [x] := by
  obtain ⟨h', e, v⟩ := ok_of_spec (Slice.update_spec h i x hi)
  refine ⟨h', e, ?_⟩
  rw [v, Slice.set_val_eq]
  exact Ipv4Write.set_wr _ _ _ hi

/-- `h` holds `P` written over the start of `l`. -/
structure Wrote (P l : List U8) (h : Slice U8) : Prop where
  val_eq : h.val = P ++ l.drop P.length
  room : P.length ≤ l.length

theorem Wrote.length {P l : List U8} {h : Slice U8} (w : Wrote P l h) : h.length = l.length := by
  have r := w.room
  have e : h.length = h.val.length := rfl
  rw [e, w.val_eq]; simp; omega

theorem Wrote.start (h : Slice U8) : Wrote [] h.val h := ⟨by simp, by simp⟩

/-- A write just after what is written. -/
theorem Wrote.wr_next {P l : List U8} {h h' : Slice U8} (w : Wrote P l h) (x : List U8) (a : Nat)
    (ha : a = P.length) (hr : a + x.length ≤ l.length) (e : h'.val = wr h.val a x) :
    Wrote (P ++ x) l h' := by
  subst ha
  refine ⟨?_, by simp; omega⟩
  rw [e, w.val_eq]
  unfold wr
  simp [List.drop_append, List.drop_drop]

theorem Wrote.update {P l : List U8} {h : Slice U8} (w : Wrote P l h) (i : Usize) (x : U8)
    (hi : i.val = P.length) (hr : P.length + 1 ≤ l.length) :
    ∃ h', Slice.update h i x = ok h' ∧ Wrote (P ++ [x]) l h' := by
  obtain ⟨h', e, v⟩ := update_ok h i x (by rw [w.length]; omega)
  exact ⟨h', e, w.wr_next [x] i.val hi (by simp; omega) v⟩

theorem Wrote.copy {P l : List U8} {h : Slice U8} (w : Wrote P l h) (a b : Usize) (x : Slice U8)
    (ha : a.val = P.length) (hb : b.val = P.length + x.length)
    (hr : P.length + x.length ≤ l.length) :
    ∃ part back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        h { start := a, «end» := b } = ok (part, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part x = ok x ∧
      Wrote (P ++ x.val) l (back x) := by
  obtain ⟨part, back, r1, r2, v⟩ := copy_range_ok h x a b (by omega) (by rw [w.length]; omega)
  exact ⟨part, back, r1, r2, w.wr_next x.val a.val ha (by
    have : x.val.length = x.length := rfl
    omega) v⟩

/-- A copy over the named field of a slice. -/
theorem copy_over_ok (h x : Slice U8) (A Z B : List U8) (e : h.val = A ++ Z ++ B) (a b : Usize)
    (ha : a.val = A.length) (hb : b.val = A.length + Z.length) (hx : x.val.length = Z.length) :
    ∃ part back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        h { start := a, «end» := b } = ok (part, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part x = ok x ∧
      (back x).val = A ++ x.val ++ B := by
  have lh : h.length = h.val.length := rfl
  have lx : x.length = x.val.length := rfl
  obtain ⟨part, back, r1, r2, v⟩ := copy_range_ok h x a b (by omega)
    (by rw [lh, e]; simp; omega)
  refine ⟨part, back, r1, r2, ?_⟩
  rw [v, e, ha]
  unfold wr
  rw [hx]
  simp [List.drop_append]

/-- Overwriting the named field of a message. -/
theorem overwrite_at (A Z B C : List UInt8) (h : Z.length = C.length) (off : Nat)
    (ho : off = A.length) : overwrite (A ++ Z ++ B) off C = A ++ C ++ B := by
  subst ho
  unfold overwrite
  rw [List.append_assoc A Z B, List.take_left', List.drop_append, ← h]
  · simp
  · rfl

/-- `withChecksum` on a message whose checksum field, at `A.length`, is named. -/
theorem withChecksum_at (A Z B : List U8) (hz : Z.length = 2) (off : Nat) (ho : off = A.length) :
    withChecksum (wire (A ++ Z ++ B)) off =
      wire (A ++ Wire.beBytes 2 (Wire.internetChecksum (A ++ [0#u8, 0#u8] ++ B)) ++ B) := by
  have hw : off = (wire A).length := by simp [wire, ho]
  unfold withChecksum
  simp only [wire_append]
  rw [overwrite_at _ _ _ _ (by simp [wire, hz]) _ hw, overwrite_at _ [0, 0] _ _ (by simp [natBytes]) _ hw,
    natBytes_wire]
  have e : wire A ++ [0, 0] ++ wire B = wire (A ++ [0#u8, 0#u8] ++ B) := by
    simp only [wire_append]; rfl
  rw [e]
  erw [toWire_wire]
  rfl

theorem index_to_ok (h : Slice U8) (b : Usize) (hb : b.val ≤ h.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) h
        { «end» := b } = ok s ∧ s.val = h.val.take b.val := by
  have hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) h
      { «end» := b } ⦃ s => s.val = h.val.take b.val ⦄ := by
    step as ⟨s, h1, h2⟩
    rw [h1]; simp [List.slice]
  exact ok_of_spec hs

theorem internet_val (s : Slice U8) : ∃ v, fictionet_codec.checksum.internet s = ok v ∧
    Wire.beBytes 2 v.val = Wire.beBytes 2 (Wire.internetChecksum s.val) := by
  obtain ⟨v, e, hv⟩ := ok_of_spec (CodecMeaning.internet_spec s)
  exact ⟨v, e, by rw [hv]⟩

theorem to_slice_val {N : Usize} (a : Array U8 N) : (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

theorem to_slice_len {N : Usize} (a : Array U8 N) : (Array.to_slice a).length = N.val := by
  simp [Array.to_slice, Slice.length]

end IpLayerMulticast
