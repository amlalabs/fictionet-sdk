module

public import HpackRefines.Decode

@[expose] public section

set_option autoImplicit false

/-! # The top theorem, stated against the RFC spec alone

`decoder_rfc` names only translated functions and the definitions of
`HpackProtoSpec` and `HpackDecodeSpec` (RFC 7541 Sections 2 to 6). It is a
simulation: some relation `R` between translated decoders and the spec's
decoding contexts holds of the decoder `Decoder::new` makes and the spec's
initial context, survives every change of the protocol's limit
(`set_limit`, `Ctx.setLimit`), and from any related pair every block
decodes as the spec allows, leaving a related pair. So over any sequence of
blocks and limit changes the decoder does what the spec says, from the
initial context. The arena is likewise any value `F` holds of, made by
`Fields::with_budget`. The decoder's integer limits, the octets, and the
fields read out of the arena are written in the statement. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

theorem set_limit_limits (d : decoder.Decoder) (limit : Usize) (b : Bool) (d' : decoder.Decoder)
    (h : decoder.Decoder.set_limit d limit = ok (b, d')) : d'.limits = d.limits := by
  unfold decoder.Decoder.set_limit table.Table.room at h
  simp only [bind_ok] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · split at h
    · obtain ⟨m, hm⟩ : ∃ m, decoder.lower d.pending_min limit = ok m := by
        unfold decoder.lower; split <;> (try split) <;> exact ⟨_, rfl⟩
      rw [hm, bind_ok] at h
      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

/-- RFC 7541 Sections 2 to 6: the decoder, over any sequence of blocks and
limit changes, decodes as `Hpack.Decodes` (strict) says from the initial
context: a block's fields and the next context when it decodes; the
decoding error only for a block that does not decode; a full arena only
when every decoding of the block has fields over the arena's budget. -/
theorem decoder_rfc (room limit : Usize) (limits : decoder.Limits) (hroom : limit.val ≤ room.val)
    (hone : 1 ≤ limits.name_index.octets_max.val) :
    ∃ (R : decoder.Decoder → Hpack.Ctx → Prop) (F : decoder.Fields → Prop),
      (∃ d, decoder.Decoder.new room limit limits = ok (some d) ∧ R d (Hpack.Ctx.initial limit.val)) ∧
      (∀ budget, ∃ out, decoder.Fields.with_budget budget = ok out ∧ F out ∧ out.budget = budget) ∧
      (∀ d c, R d c → ∀ newLimit, ∃ b d', decoder.Decoder.set_limit d newLimit = ok (b, d') ∧
        (b = true → R d' (c.setLimit newLimit.val)) ∧ (b = false → R d' c)) ∧
      (∀ d c, R d c → ∀ (block : Slice U8) (out : decoder.Fields), F out →
        ∃ r d' out', decoder.Decoder.decode d block out = ok (r, d', out') ∧ F out' ∧
          out'.budget = out.budget ∧
          match r with
          | .Ok () => ∃ c', R d' c' ∧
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
  refine ⟨fun d c => DecoderHolds d ∧ ctxOf d = c ∧ d.limits = limits, FieldsHolds,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, ho, hsome, hall⟩ := new_spec room limit limits
    cases o with
    | none => simp at hsome; omega
    | some d =>
      obtain ⟨hc, hd, hl, -⟩ := hall d rfl
      exact ⟨d, ho, hd, hc, hl⟩
  · intro budget
    obtain ⟨f, hf, ha, hb, hfo⟩ := with_budget_spec budget
    exact ⟨f, hf, ⟨[], by rw [hfo]; exact ha⟩, hb⟩
  · rintro d c ⟨hd, rfl, hl⟩ newLimit
    obtain ⟨b, d', hs, -, htrue, hfalse⟩ := set_limit_spec d hd newLimit
    have hl' := set_limit_limits d newLimit b d' hs
    refine ⟨b, d', hs, fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨hc, hd'⟩ := htrue hb
      exact ⟨hd', hc, hl'.trans hl⟩
    · obtain rfl := hfalse hb
      exact ⟨hd, rfl, hl⟩
  · rintro d c ⟨hd, rfl, hl⟩ block out ho
    obtain ⟨r, d', out', hdec, hh, hb, hres, hlim⟩ := decode_spec d hd block out ho
    obtain ⟨r2, d2, out2, hdec2, -, -, hlaw⟩ := decode_law d hd block out ho
    rw [hdec, ok.injEq] at hdec2
    simp only [Prod.mk.injEq] at hdec2
    obtain ⟨rfl, rfl, rfl⟩ := hdec2
    refine ⟨r, d', out', hdec, hh, hb, ?_⟩
    rw [hl, hL] at hlaw
    rcases r with ⟨⟩ | e
    · obtain ⟨hdecodes, hd', -⟩ := hlaw
      exact ⟨ctxOf d', ⟨hd', rfl, (hlim rfl).trans hl⟩, hdecodes⟩
    · cases e with
      | Compression => exact hlaw
      | TooLarge => exact hlaw

end HpackRefines
