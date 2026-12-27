import FictionetEngineHttp1
import Http1DecoderHeadFacts
import Http1Decode

import Http1Decode.DecodeFacts
/-! # Effect lemma for `fields.at` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

/-- `fields::at`: the octet at `i` widened, or 256 past the end. -/
theorem at_spec (a : Slice U8) (i : Usize) (h : i.val < a.val.length) :
    fields.at a i = ok (core.convert.num.FromU16U8.from (a.val[i.val]'h)) := by
  unfold fields.at
  rw [CodecMeaning.get_usize]
  simp [List.getElem?_eq_getElem h]

end Http1EngineRuns
