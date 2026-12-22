module
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.fields_tail
@[expose] public section

/-! # Effect lemma for `fields.tail` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-- Value returned by `fields.tail`. -/
def tailSlice (sl : Slice U8) (at_ : Usize) : Slice U8 :=
  if at_ ≤ sl.length then sl.drop at_
  else Array.to_slice (Std.Array.empty U8)

/-- Exact equation for `fields.tail`. -/
theorem tail_eq (sl : Slice U8) (at_ : Usize) :
    fields.tail sl at_ = ok (tailSlice sl at_) := by
  unfold fields.tail tailSlice
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h : at_ ≤ sl.length
  · simp only [h, ↓reduceIte, bind_ok]
  · simp only [h, ↓reduceIte, bind_ok]

theorem tail_len (sl : Slice U8) (at_ : Usize) :
    Ok (fields.tail sl at_) fun t => t.length = sl.length - at_.val := by
  rw [tail_eq]
  intro t h
  simp only [ok_eq_ok] at h
  subst h
  unfold tailSlice
  split
  · simp [Slice.length]
  · rename_i hn
    simp only [Slice.length] at hn
    simp [Array.to_slice, Slice.length]
    omega

end Http1EngineLengthBody
