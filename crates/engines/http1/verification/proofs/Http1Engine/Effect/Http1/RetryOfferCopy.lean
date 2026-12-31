import Http1Engine.Effect.Http1.RetryOfferSection
import Http1Engine.Effect.Http1.RequestFieldValues

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem push {v w : alloc.vec.Vec U8} {byte} (run : v.push byte = ok w) :
    w.val.length = v.val.length + 1 := by
  simp only [alloc.vec.Vec.push] at run
  split at run
  · cases ok_eq_ok.mp run; simp
  simp at run

theorem copy {v w : alloc.vec.Vec U8} {value j}
    (run : rules.Http1.request_field_values_loop0_loop0 v value j = ok w) :
    w.val.length ≤ v.val.length + (value.val.length - j.val) := by
  generalize distance : value.val.length - j.val = n
  induction n generalizing j v with
  | zero =>
    have past : ¬ j.val < value.val.length := by omega
    rw [rules.Http1.request_field_values_loop0_loop0.eq_1] at run
    simp [Slice.len, past] at run
    subst w; omega
  | succ n ih =>
    have before : j.val < value.val.length := by omega
    obtain ⟨k, add, inc⟩ := Loop.loopIndex_next j value.len (by simpa [Slice.len])
    rw [rules.Http1.request_field_values_loop0_loop0.eq_1] at run
    simp [Slice.len, before, core.slice.Slice.get, core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, add] at run
    obtain ⟨v', appended, run⟩ := bind_eq_ok.mp run
    have := push appended
    have := ih run (by omega)
    omega

private theorem part {bytes start stop value}
    (run : fields.part bytes start stop = ok value) :
    value.val.length ≤ stop.val - start.val := by
  simp only [fields.part, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at run
  split at run <;> simp only [bind_ok] at run <;> cases ok_eq_ok.mp run <;>
    simp [Slice.from_val, List.slice]

theorem valueSize {i : Usize} {row bytes field value}
    (read : s.decoder.rows.list.val[i.val]? = some row)
    (get : s.decoder.field i = ok (some field))
    (take : fields.part bytes field.value.start field.value.end = ok value) :
    value.val.length ≤ width row := by
  simp only [http1.decoder.Decoder.field] at get
  split at get
  · cases ok_eq_ok.mp get
  simp [lift, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, read] at get
  subst field
  simpa [width, Http1Bridge.Field.cast_usize_u32] using part take

end Http1EnginePorts.Offer
