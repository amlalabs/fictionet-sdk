import Http1BridgeRows
import Http1Engine.Effect.Fields.Part
import Http1BridgeFieldLine

/-! # Readback of a decoded field name -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_proto_http1

namespace Http1EngineRuns

/-- Reading a populated field gives the stored name bounds. -/
theorem decoder_field_name_readback {HEAD LINES : Usize}
    (d : http1.decoder.Decoder HEAD LINES) (i : Usize) (raw : http1.lines.Row)
    (inside : i.val < d.fields.val)
    (stored : d.rows.list.deref.val[i.val]? = some raw) :
    ∃ row, http1.decoder.Decoder.field d i = ok (some row) ∧
      row.name.start.val = raw.start.val ∧ row.name.end.val = raw.name_end.val := by
  have within : ¬ i ≥ d.fields := fun ge => by
    have := (UScalar.le_equiv _ _).mp ge
    omega
  unfold http1.decoder.Decoder.field
  simp only [within, ↓reduceIte, Http1BridgeLines.all_eq, lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, stored]
  exact ⟨_, rfl, Http1Bridge.Field.cast_usize_u32 _, Http1Bridge.Field.cast_usize_u32 _⟩

/-- The comparison stops immediately on two different lengths. -/
theorem field_names_ne_of_length (a b : Slice U8) (different : a.val.length ≠ b.val.length) :
    fields.same a b = ok false := by
  have differentLen : Slice.len a ≠ Slice.len b := fun eq =>
    different (congrArg (fun n : Usize => n.val) eq)
  simp [fields.same, differentLen]

end Http1EngineRuns
