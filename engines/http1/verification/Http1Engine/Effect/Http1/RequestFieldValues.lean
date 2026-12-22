module
public import CoreProofs.Lemmas.Loop.For
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_request_field_values_loop0_loop0
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- A field query succeeds with no value when each parsed field name differs
from the query. The evidence uses the same native reads as the query. -/
theorem request_field_values_absent
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (key bytes : Slice U8)
    (count : Usize)
    (fieldCount : fictionet_proto_http1.http1.decoder.Decoder.impl.fields s.decoder = ok count)
    (octets : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (miss : ∀ i : Usize, i.val < count.val → ∃ row label,
      fictionet_proto_http1.http1.decoder.Decoder.field s.decoder i = ok (some row) ∧
      fields.part bytes row.name.start row.name.end = ok label ∧ fields.same label key = ok false) :
    rules.Http1.request_field_values aR aM cB hH kK cC s key = ok none := by
  let values := alloc.vec.Vec.new U8
  have all : ∀ i : Usize,
      rules.Http1.request_field_values_loop0 aR aM cB hH kK cC s key values false i =
        ok (values, false) := by
    intro i
    generalize distance : count.val - i.val = n
    induction n generalizing i with
    | zero =>
      have past : ¬ i.val < count.val := by omega
      rw [rules.Http1.request_field_values_loop0.eq_1]
      simp [fieldCount, past]
    | succ n ih =>
      have before : i.val < count.val := by omega
      have inside := (UScalar.lt_equiv i count).mpr before
      obtain ⟨_, _, found⟩ := miss i before
      obtain ⟨readRow, readName, different⟩ := found
      obtain ⟨next, nextEq, nextVal⟩ := Loop.loopIndex_next i count before
      rw [rules.Http1.request_field_values_loop0.eq_1]
      simp only [fieldCount, bind_ok, inside, ↓reduceIte, readRow, octets, readName, different,
        Bool.false_eq_true, nextEq]
      exact ih next (by omega)
  unfold rules.Http1.request_field_values
  simp [all 0#usize, values]

end Http1EngineRuns
