module

public import HpackProofs.Lemmas.Decode

@[expose] public section

set_option autoImplicit false

/-! # The top theorem, stated against the RFC spec alone

`decoder_rfc` names only translated functions and the definitions of
`HpackProtoSpec` and `HpackDecodeSpec` (RFC 7541 Sections 2 to 6). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-- RFC 7541 Sections 2 to 6: the decoder, over any sequence of blocks and
limit changes, decodes as `Hpack.Decodes` (strict) says from the initial
context: a block's fields and the next context when it decodes; the
decoding error only for a block that does not decode; a full arena only
when every decoding of the block has fields over the arena's budget. -/
theorem decoder_rfc {O R : Type}
    (rO : core.convert.AsRef O (Slice U8)) (mO : core.convert.AsMut O (Slice U8))
    (vO : O → Slice U8) (hrO : ∀ s, rO.as_ref s = ok (vO s))
    (hmO : ∀ s, ∃ back, mO.as_mut s = ok (vO s, back) ∧
      ∀ x : Slice U8, x.length = (vO s).length → vO (back x) = x)
    (rR : core.convert.AsRef R (Slice table.Row)) (mR : core.convert.AsMut R (Slice table.Row))
    (vR : R → Slice table.Row) (hrR : ∀ s, rR.as_ref s = ok (vR s))
    (hmR : ∀ s, ∃ back, mR.as_mut s = ok (vR s, back) ∧
      ∀ x : Slice table.Row, x.length = (vR s).length → vR (back x) = x)
    (octets : O) (rows : R) (hrows : (vR rows).length = (vO octets).length / 32 + 1)
    (limit : Usize) (limits : decoder.Limits) (hroom : limit.val ≤ (vO octets).length)
    (hone : 1 ≤ limits.name_index.octets_max.val) :
    ∃ (Rel : decoder.Decoder O R → Hpack.Ctx → Prop) (F : decoder.Fields → Prop),
      (∃ d, decoder.Decoder.new rO mO rR mR octets rows limit limits = ok (some d) ∧
        Rel d (Hpack.Ctx.initial limit.val)) ∧
      (∀ budget, ∃ out, decoder.Fields.with_budget budget = ok out ∧ F out ∧ out.budget = budget) ∧
      (∀ d c, Rel d c → ∀ newLimit, ∃ b d',
        decoder.Decoder.set_limit rO mO rR mR d newLimit = ok (b, d') ∧
        (b = true → Rel d' (c.setLimit newLimit.val)) ∧ (b = false → Rel d' c)) ∧
      (∀ d c, Rel d c → ∀ (block : Slice U8) (out : decoder.Fields), F out →
        ∃ r d' out', decoder.Decoder.decode rO mO rR mR d block out = ok (r, d', out') ∧ F out' ∧
          out'.budget = out.budget ∧
          match r with
          | .Ok () => ∃ c', Rel d' c' ∧
              Hpack.Decodes
                ⟨fun u => Hpack.IntUse.rec limits.field_index.value_max.val
                    limits.name_index.value_max.val limits.string_length.value_max.val
                    limits.max_size.value_max.val u,
                  fun u => Hpack.IntUse.rec limits.field_index.octets_max.val
                    limits.name_index.octets_max.val limits.string_length.octets_max.val
                    limits.max_size.octets_max.val u⟩
                true c (block.val.map fun b => UInt8.ofNat b.val)
                ((out'.rows.val.take out'.count.val).map fun row =>
                  (⟨⟨((out'.octets.val.drop row.start.val).take row.name.val).map
                        (fun b => UInt8.ofNat b.val),
                      ((out'.octets.val.drop (row.start.val + row.name.val)).take
                        row.value.val).map (fun b => UInt8.ofNat b.val)⟩,
                    row.never⟩ : Hpack.Decoded))
                c'
          | .Err .Compression =>
              Hpack.DecoderAllowed
                ⟨fun u => Hpack.IntUse.rec limits.field_index.value_max.val
                    limits.name_index.value_max.val limits.string_length.value_max.val
                    limits.max_size.value_max.val u,
                  fun u => Hpack.IntUse.rec limits.field_index.octets_max.val
                    limits.name_index.octets_max.val limits.string_length.octets_max.val
                    limits.max_size.octets_max.val u⟩
                c (block.val.map fun b => UInt8.ofNat b.val) .decodingError
          | .Err .TooLarge => ∀ hs c',
              Hpack.Decodes
                ⟨fun u => Hpack.IntUse.rec limits.field_index.value_max.val
                    limits.name_index.value_max.val limits.string_length.value_max.val
                    limits.max_size.value_max.val u,
                  fun u => Hpack.IntUse.rec limits.field_index.octets_max.val
                    limits.name_index.octets_max.val limits.string_length.octets_max.val
                    limits.max_size.octets_max.val u⟩
                true c (block.val.map fun b => UInt8.ofNat b.val) hs c' →
              out.budget.val < Hpack.tableSize (hs.map fun h => h.field)) := by
  have hL : limitsOf limits =
      ⟨fun u => Hpack.IntUse.rec limits.field_index.value_max.val
          limits.name_index.value_max.val limits.string_length.value_max.val
          limits.max_size.value_max.val u,
        fun u => Hpack.IntUse.rec limits.field_index.octets_max.val
          limits.name_index.octets_max.val limits.string_length.octets_max.val
          limits.max_size.octets_max.val u⟩ := by
    unfold limitsOf
    congr 1 <;> funext u <;> cases u <;> rfl
  let so : Store O U8 := { r := rO, m := mO, view := vO, as_ref := hrO, as_mut := hmO }
  let sr : Store R table.Row := { r := rR, m := mR, view := vR, as_ref := hrR, as_mut := hmR }
  exists (fun d c => DecoderHolds d ∧ ctxOf d = c ∧ d.limits = limits), FieldsHolds
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨o, ho, hsome, hall⟩ := new_spec octets rows limit limits
    cases o with
    | none => have := hsome.mpr ⟨hrows, hroom, hone⟩; simp at this
    | some d =>
      obtain ⟨hc, hd, hl, -⟩ := hall d rfl
      refine ⟨d, ?_⟩
      exact ⟨ho, hd, hc, hl⟩
  · intro budget
    obtain ⟨wb⟩ := with_budget_spec budget
    exact ⟨wb.fields, wb.eq, ⟨[], by rw [wb.fields_eq]; exact wb.arena⟩, wb.budget_eq⟩
  · rintro d c ⟨hd, rfl, hl⟩ newLimit
    obtain ⟨sl⟩ := set_limit_spec d hd newLimit
    exists sl.changed, sl.decoder'
    refine ⟨sl.eq, fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨hc, hd'⟩ := sl.on_true hb
      exact ⟨hd', hc, sl.limits_eq.trans hl⟩
    · obtain hEq := sl.on_false hb
      rw [hEq]
      exact ⟨hd, rfl, hl⟩
  · rintro d c ⟨hd, rfl, hl⟩ block out ho
    obtain ⟨dl⟩ := decode_law d hd block out ho
    exists dl.res, dl.decoder', dl.out'
    refine ⟨dl.eq, dl.holds, dl.budget_eq, ?_⟩
    have hlaw := dl.law
    unfold DecodeLawResult at hlaw
    rw [hl, hL] at hlaw
    cases hrr : dl.res with
    | Ok u =>
      cases u
      rw [hrr] at hlaw
      obtain ⟨hdecodes, hd', -⟩ := hlaw
      exact ⟨ctxOf dl.decoder', ⟨hd', rfl, (dl.limits_ok hrr).trans hl⟩, hdecodes⟩
    | Err e =>
      rw [hrr] at hlaw
      cases e with
      | Compression => exact hlaw
      | TooLarge => exact hlaw

end HpackRefines
