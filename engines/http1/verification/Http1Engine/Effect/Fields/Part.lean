import FictionetEngineHttp1

/-! # Effect lemma for `fields.part` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

/-- `fields::part` of a range of the slice: the octets of that range. -/
theorem part_spec (bytes : Slice U8) (frm stop : Usize) (h1 : frm.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    ∃ out, fields.part bytes frm stop = ok out ∧ out.val = (bytes.val.take stop.val).drop frm.val := by
  unfold fields.part
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  have h' : frm ≤ stop ∧ stop ≤ bytes.length := ⟨h1, h2⟩
  simp only [h', and_self, ↓reduceIte, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.from_val, List.slice]
  rw [List.drop_take]

end Http1EngineRuns
