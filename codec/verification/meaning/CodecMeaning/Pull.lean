module

import all Aeneas.Std.Scalar.SaturatingOps
public import CodecMeaning
public import Library

@[expose] public section

/-! # Driving a parser with `pull`

`Parser.pull_from`: the translated driver `pull` (every `SM<u8>::step` of a
parser), from any state the parser reaches from one where it is lawful
(`LawfulFrom`, which a `Record` gives), takes bytes as `feed` does, however
the source cuts them. `piece_fifo`: a core `Piece` holds the bytes of its
range of the buffer, in order. Together they say what one `step` of a
parser over a `Piece` leaves, so a parser's theorem (`ReadsFrom`) says what
`next` then gives. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- Slice indexing returns the byte at an index when it exists. -/
theorem get_usize (bytes : Slice U8) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i =
      ok bytes.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

/-- Reading one byte at an index returns the optional byte there. -/
theorem byte_at_spec (bytes : Slice U8) (i : Usize) :
    parse.byte_at bytes i = ok bytes.val[i.val]? := by
  unfold parse.byte_at
  rw [get_usize]
  cases bytes.val[i.val]? <;> simp

/-- The remaining slice contains the input after the used prefix. -/
theorem rest_spec (bytes : Slice U8) (used : Usize) :
    ∃ out, parse.rest bytes used = ok out ∧ out.val = bytes.val.drop used.val := by
  unfold parse.rest
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h : used ≤ bytes.length
  · simp only [h, ↓reduceIte, bind_ok]
    exact ⟨bytes.drop used, rfl, Slice.getElem!_val_drop bytes used⟩
  · simp only [h, ↓reduceIte, bind_ok]
    refine ⟨Array.to_slice (Std.Array.empty U8), rfl, ?_⟩
    have hu : bytes.val.length < used.val := by
      change ¬used.val ≤ bytes.val.length at h
      omega
    have hd : bytes.val.drop used.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    rfl

/-- Reading the last byte returns the last element when the slice is nonempty. -/
theorem last_byte_spec (bytes : Slice U8) :
    parse.last_byte bytes = ok bytes.val.getLast? := by
  unfold parse.last_byte
  have hc := Usize.checked_sub_bv_spec (Slice.len bytes) 1#usize
  cases hs : Usize.checked_sub (Slice.len bytes) 1#usize with
  | none =>
    rw [hs] at hc
    have he : bytes.val = [] := by
      have hz : bytes.val.length = 0 := by simpa using hc
      exact List.length_eq_zero_iff.mp hz
    simp [hs, he, lift]
  | some i =>
    rw [hs] at hc
    simp only [lift, hs, bind_ok, byte_at_spec]
    rw [List.getLast?_eq_getElem?]
    congr 1
    simp [hc.2]

/-- Borrowed bytes expose their original slice. -/
theorem borrowed_as_ref (bytes : Slice U8) :
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref bytes = ok bytes := by
  unfold parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref
  rfl

/-- An array exposes exactly its bytes through its slice view. -/
theorem array_as_ref {n : Usize} (a : Array U8 n) :
    (Array.Insts.CoreConvertAsRefSlice U8 n).as_ref a = ok a.to_slice := by
  obtain ⟨s, hs, hv⟩ := Library.ok_of_spec (Array.Insts.CoreConvertAsRefSlice.as_ref.spec a)
  have he : s = a.to_slice := by apply Slice.ext; simpa using hv
  exact hs.trans (congrArg ok he)

/-- A piece starts at the beginning of the slice exposed by its buffer. -/
theorem piece_new {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (bytes : B) (s : Slice U8) (h : asRef.as_ref bytes = ok s) :
    fictionet_core.piece.Piece.new asRef bytes =
      ok ⟨bytes, 0#usize, Slice.len s⟩ := by
  unfold fictionet_core.piece.Piece.new
  rw [h]
  simp only [bind_ok]

/-- One `pull` from a state the parser reaches from `s0` takes bytes as
`feed` does, from any ordered source. -/
theorem Parser.pull_from {P α ε I : Type} (m : Parser P α ε) {s0 s : P}
    (h : m.LawfulFrom s0) (hs : m.Reach s0 s) (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop) (hI : Fifo src held valid)
    (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ tick s1 i1, parse.pull m.bytes src s now i = ok (tick, s1, i1) ∧ valid i1 ∧
      m.feed s (held i) = (s1, held i1) :=
  pull_refines_on m.bytes src m.full m.byte held valid (m.Reach s0)
    ⟨fun t ht => h.full_eq t ht, fun t ht => h.byte_eq t ht,
      fun t ht r hf => h.run_eq t ht hf r, fun _ ht b => ht.byte b⟩ hI s hs now i hi

section Piece

variable {B : Type} (view : B → Slice U8)

/-- The bytes a `Piece` still holds: its range of the buffer `view` shows. -/
def pieceHeld (p : fictionet_core.piece.Piece B) : List U8 :=
  (view p.bytes).val.slice p.start.val p.end.val

/-- A `Piece` whose range lies in its buffer, as every `Piece` the code
makes does. -/
def pieceValid (p : fictionet_core.piece.Piece B) : Prop :=
  p.start.val ≤ p.end.val ∧ p.end.val ≤ (view p.bytes).val.length

theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

theorem slice_cons (l : List U8) (s e : Nat) (h1 : s < e) (h2 : e ≤ l.length) :
    l.slice s e = l[s]'(by omega) :: l.slice (s + 1) e := by
  simp only [List.slice]
  rw [List.drop_eq_getElem_cons (by omega), show e - s = (e - (s + 1)) + 1 by omega,
    List.take_succ_cons]

theorem slice_drop (l : List U8) (s e n : Nat) :
    (l.slice s e).drop n = l.slice (s + n) e := by
  simp only [List.slice, List.drop_take, List.drop_drop]
  rw [show e - s - n = e - (s + n) by omega]

/-- `ready` shows every byte a `Piece` holds. -/
theorem piece_ready (asRef : core.convert.AsRef B (Slice U8))
    (hv : ∀ b, asRef.as_ref b = ok (view b)) (p : fictionet_core.piece.Piece B)
    (hp : pieceValid view p) :
    ∃ r, fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.ready asRef p = ok r ∧
      r.val = pieceHeld view p := by
  obtain ⟨h1, h2⟩ := hp
  have hok : (p.start ≤ p.end ∧ p.end ≤ (view p.bytes).length) :=
    ⟨(UScalar.le_equiv _ _).mpr h1, h2⟩
  refine ⟨Slice.from (pieceHeld view p) (by
    have := (view p.bytes).property
    simp only [pieceHeld, List.slice, List.length_take, List.length_drop]
    omega), ?_, Slice.from_val _ _⟩
  simp [fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.ready,
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, hv, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get,
    hok, pieceHeld]

/-- A `Piece` holds the bytes of its range in order: `next` gives the first,
`ready` shows them all, and `skip` takes any number of them. -/
theorem piece_fifo (asRef : core.convert.AsRef B (Slice U8))
    (hv : ∀ b, asRef.as_ref b = ok (view b)) :
    Fifo (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8 asRef)
      (pieceHeld view) (pieceValid view) where
  next_eq := by
    intro p ⟨h1, h2⟩
    by_cases hlt : p.start.val < p.end.val
    · have hl := (view p.bytes).property
      have hc := Usize.checked_add_bv_spec p.start 1#usize
      rcases hca : Usize.checked_add p.start 1#usize with _ | st
      · rw [hca] at hc
        simp at hc
        scalar_tac
      · rw [hca] at hc
        obtain ⟨-, hst, -⟩ := hc
        rw [pieceHeld, slice_cons _ _ _ hlt h2]
        refine ⟨{ p with start := st }, ?_, ⟨by simp at hst ⊢; omega, h2⟩, ?_⟩
        · have hne : ¬ (p.start ≥ p.end) := by
            intro hge; have := (UScalar.le_equiv _ _).mp hge; omega
          simp only [
            fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.next,
            fictionet_core.piece.Piece.is_empty, hne, decide_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok, hv, core.slice.Slice.get,
            core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
            List.getElem?_eq_getElem (show p.start.val < (view p.bytes).val.length by omega),
            lift, hca]
        · simp only [pieceHeld]
          simp at hst
          rw [hst]
    · have he : p.start.val = p.end.val := by omega
      have hh : pieceHeld view p = [] := by simp [pieceHeld, List.slice, he]
      rw [hh]
      refine ⟨p, ?_, ⟨h1, h2⟩, hh⟩
      have hge : p.start ≥ p.end := (UScalar.le_equiv _ _).mpr (by omega)
      simp [
        fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.next,
        fictionet_core.piece.Piece.is_empty, hge]
  ready_eq := by
    intro p hp
    obtain ⟨r, hr, hrv⟩ := piece_ready view asRef hv p hp
    exact ⟨r, hr, hrv ▸ List.prefix_refl _⟩
  skip_eq := by
    intro p ⟨h1, h2⟩ r hr n hn
    obtain ⟨r', hr', hrv⟩ := piece_ready view asRef hv p ⟨h1, h2⟩
    have hr2 : fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.ready asRef p = ok r := hr
    rw [hr2] at hr'
    have hrr : r = r' := by simpa using hr'
    rw [← hrr] at hrv
    have hlen : r.val.length = p.end.val - p.start.val := by
      rw [hrv, pieceHeld]
      simp only [List.slice, List.length_take, List.length_drop]
      omega
    have hmax : p.end.val ≤ Usize.max := by scalar_tac
    obtain ⟨st, hst⟩ : ∃ st : Usize, core.num.Usize.saturating_add p.start
        (core.cmp.impls.OrdUsize.min n (core.num.Usize.saturating_sub p.end p.start)) = st :=
      ⟨_, rfl⟩
    have hsum : st.val = p.start.val + n.val := by
      rw [← hst, Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, usize_sat_sub_val]
      omega
    refine ⟨{ p with start := st }, ?_, ⟨by simp only; omega, h2⟩, ?_⟩
    · simp [
        fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8.skip,
        fictionet_core.piece.Piece.len, lift, hst]
    · simp only [pieceHeld]
      rw [hsum, slice_drop]

end Piece

#print axioms Parser.pull_from
#print axioms piece_fifo

end CodecMeaning

#print axioms CodecMeaning.byte_at_spec
#print axioms CodecMeaning.rest_spec
#print axioms CodecMeaning.last_byte_spec
