import HpackProofs.Lemmas.EncodeBlock
import HpackProperties

/-! # The top theorem of the field block encoder, against the RFC spec alone

`encoder_rfc` names only translated functions and the definitions of
`HpackProtoSpec` and `HpackDecodeSpec` (RFC 7541 Sections 2.1, 4.2, 6.2.2,
6.2.3 and 6.3). It is a simulation, like `decoder_rfc`: some relation `R`
between translated encoders and the spec's contexts holds of the encoder
`Encoder::new` makes and the spec's initial context, survives every change
of the protocol's limit (`set_limit`, `Ctx.setLimit`), and from any related
pair `encode` writes, for the header list the arena holds, a block
`Hpack.EncoderAllowed` permits, leaving a related pair at the context that
block leads to; or, when that block is longer than the output, refuses and
keeps the context. The header list is built with `Fields::with_budget` and
`Fields::push_field`.

This file is not a `module`: it imports `HpackProperties` (the spec's own
proof that `encBlock` meets `EncoderAllowed`), which is not one. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/- The header list a translated arena holds, as the RFC's inputs: each
row's name and value octets and its never-indexed mark. -/
set_option quotPrecheck false in
local notation "listOf " f:max =>
  List.map (fun (row : decoder.FieldRow) => Hpack.Input.mk (Hpack.Field.mk
      (List.map (fun b : U8 => UInt8.ofNat b.val)
        (List.take row.name.val (List.drop row.start.val (decoder.Fields.octets f).val)))
      (List.map (fun b : U8 => UInt8.ofNat b.val)
        (List.take row.value.val
          (List.drop (row.start.val + row.name.val) (decoder.Fields.octets f).val))))
      row.never)
    (List.take (decoder.Fields.count f).val (decoder.Fields.rows f).val)

theorem listOf_eq (f : decoder.Fields) :
    (listOf f) = (fieldsOf f).map fun d => (⟨d.field, d.neverIndexed⟩ : Hpack.Input) := by
  simp only [fieldsOf, List.map_map]
  rfl

theorem fieldOctets_eq (d : Hpack.Decoded) :
    fieldOctets d = Hpack.Properties.encField ⟨d.field, d.neverIndexed⟩ := by
  unfold fieldOctets Hpack.Properties.encField Hpack.Properties.encStr Hpack.Properties.kindOf
  cases d.neverIndexed <;> rfl

theorem block_eq (e : encoder.Encoder) (c : Hpack.Ctx)
    (hp : c.pendingMin = e.pending_min.map (·.val)) (f : decoder.Fields) :
    sizeOctets e.pending_min ++ ((fieldsOf f).map fieldOctets).flatten =
      Hpack.Properties.encBlock c (listOf f) := by
  unfold Hpack.Properties.encBlock Hpack.Properties.sizeBytes
  rw [listOf_eq, hp, List.map_map]
  congr 1
  · cases e.pending_min <;> rfl
  · congr 1
    apply List.map_congr_left
    intro d _
    exact fieldOctets_eq d

/-- The relation between a translated encoder and the spec's context: the
maximum size, the limit and the pending reduction agree, and the reduction
can be signaled (`Hpack.Properties.Fits`). The table is the decoder's; this encoder
never adds to it. -/
def EncRel (e : encoder.Encoder) (c : Hpack.Ctx) : Prop :=
  c.maxSize = e.max_size.val ∧ c.limit = e.limit.val ∧
    c.pendingMin = e.pending_min.map (·.val) ∧ Hpack.Properties.Fits c

theorem least_spec (e : encoder.Encoder) (c : Hpack.Ctx)
    (hp : c.pendingMin = e.pending_min.map (·.val)) (l : Usize) :
    ∃ x, encoder.least e.pending_min l = ok x ∧
      x.val = (match c.pendingMin with
        | some m => min m l.val
        | none => l.val) := by
  rw [hp]
  unfold encoder.least
  cases e.pending_min with
  | none => exact ⟨l, rfl, rfl⟩
  | some q =>
    simp only [Option.map]
    by_cases hq : l < q
    · have := (UScalar.lt_equiv _ _).mp hq
      exact ⟨l, by simp only [hq, ↓reduceIte], by omega⟩
    · have : ¬ l.val < q.val := fun h => hq ((UScalar.lt_equiv _ _).mpr h)
      exact ⟨q, by simp only [hq, ↓reduceIte], by omega⟩

theorem set_limit_rel (e : encoder.Encoder) (c : Hpack.Ctx) (h : EncRel e c) (l : Usize) :
    ∃ e', encoder.Encoder.set_limit e l = ok e' ∧ EncRel e' (c.setLimit l.val) := by
  obtain ⟨hm, hl, hp, hfit⟩ := h
  by_cases lt : l.val < e.max_size.val
  · have lt' : l < e.max_size := (UScalar.lt_equiv _ _).mpr lt
    have ltc : l.val < c.maxSize := by rw [hm]; exact lt
    obtain ⟨x, hx, hxv⟩ := least_spec e c hp l
    refine ⟨{ e with limit := l, pending_min := some x }, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [encoder.Encoder.set_limit, lt', ↓reduceIte, hx, bind_ok]
    · exact hm
    · rfl
    · simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte, Option.map, hxv]
      cases c.pendingMin <;> rfl
    · intro m hm'
      simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte, Option.some.injEq] at hm' ⊢
      subst hm'
      cases hc : c.pendingMin with
      | none => exact ⟨Nat.le_refl _, ltc⟩
      | some q =>
        refine ⟨Nat.min_le_right _ _, ?_⟩
        show min q l.val < c.maxSize
        have := Nat.min_le_right q l.val
        omega
  · have lt' : ¬ l < e.max_size := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    have ltc : ¬ l.val < c.maxSize := by rw [hm]; exact lt
    refine ⟨{ e with limit := l }, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [encoder.Encoder.set_limit, lt', ↓reduceIte]
    · exact hm
    · rfl
    · simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte]
      exact hp
    · intro m hm'
      simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte] at hm' ⊢
      obtain ⟨-, h2⟩ := hfit m hm'
      exact ⟨by omega, h2⟩

/-- RFC 7541 Sections 2.1, 4.2, 6.2.2, 6.2.3 and 6.3: over any sequence of
limit changes and header lists, from the initial context, each block the
encoder writes is one `Hpack.EncoderAllowed` permits for the header list
the arena holds (the required size updates first, then one representation
per field in list order, a field marked never-indexed as a never-indexed
literal), and the encoder moves to the context that block leads to. It
refuses a header list only when that block is longer than the output, and
then keeps its context. -/
theorem encoder_rfc (limit : Usize) :
    ∃ (R : encoder.Encoder → Hpack.Ctx → Prop) (F : decoder.Fields → Prop),
      (∃ e, encoder.Encoder.new limit = ok e ∧ R e (Hpack.Ctx.initial limit.val)) ∧
      (∀ e c, R e c → ∀ newLimit : Usize, ∃ e',
        encoder.Encoder.set_limit e newLimit = ok e' ∧ R e' (c.setLimit newLimit.val)) ∧
      (∀ budget, ∃ f, decoder.Fields.with_budget budget = ok f ∧ F f ∧ (listOf f) = []) ∧
      (∀ f, F f → ∀ (nm vl : Slice U8) (never : Bool), ∃ r f',
        decoder.Fields.push_field f nm vl never = ok (r, f') ∧ F f' ∧
        match r with
        | .Ok () => (listOf f') = (listOf f) ++
            [Hpack.Input.mk (Hpack.Field.mk (nm.val.map (fun b : U8 => UInt8.ofNat b.val))
              (vl.val.map (fun b : U8 => UInt8.ofNat b.val))) never]
        | .Err _ => (listOf f') = (listOf f)) ∧
      (∀ e c, R e c → ∀ (f : decoder.Fields) (out : Slice U8), F f →
        ∃ r e' out', encoder.Encoder.encode e f out = ok (r, e', out') ∧
          ∃ bs c', Hpack.EncoderAllowed c (listOf f) bs c' ∧
            match r with
            | .Ok n => n.val = bs.length ∧
                (out'.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) = bs ∧ R e' c'
            | .Err _ => out.val.length < bs.length ∧ R e' c) := by
  refine ⟨EncRel, FieldsHolds, ?_, set_limit_rel, ?_, ?_, ?_⟩
  · refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    intro m hm; simp [Hpack.Ctx.initial] at hm
  · intro budget
    obtain ⟨f, hf, ha, -, hnil⟩ := with_budget_spec budget
    refine ⟨f, hf, ha.holds, ?_⟩
    rw [listOf_eq, hnil]; rfl
  · intro f hf nm vl never
    obtain ⟨r, f', hp, hh, -, hr⟩ := push_field_spec f hf nm vl never
    refine ⟨r, f', hp, hh, ?_⟩
    rw [listOf_eq, listOf_eq]
    cases r with
    | Ok u => cases u; simp only at hr ⊢; rw [hr]; simp [octs, oct]
    | Err err => simp only at hr ⊢; rw [hr]
  · intro e c hrel f out hf
    obtain ⟨hm, hl, hp, hfit⟩ := hrel
    obtain ⟨W, hW, r, e', out', henc, hr⟩ := encode_spec e f hf out
    rw [block_eq e c hp f] at hW
    have hall := Hpack.Properties.encBlock_allowed c hfit (listOf f)
    refine ⟨r, e', out', henc, Hpack.Properties.encBlock c (listOf f), Hpack.Properties.encNext c, hall, ?_⟩
    have hlen : W.length = (Hpack.Properties.encBlock c (listOf f)).length := by
      rw [← hW]; simp
    cases r with
    | Ok n =>
      obtain ⟨hn, htake, he'⟩ := hr
      refine ⟨by rw [hn, hlen], by rw [htake]; exact hW, ?_⟩
      subst he'
      unfold afterBlock Hpack.Properties.encNext
      cases hq : e.pending_min with
      | none =>
        have hc : c.pendingMin = none := by rw [hp, hq]; rfl
        simp only [hc]
        refine ⟨hm, hl, rfl, ?_⟩
        intro m hm'; simp [Hpack.Ctx.endBlock] at hm'
      | some q =>
        have hc : c.pendingMin = some q.val := by rw [hp, hq]; rfl
        simp only [hc]
        refine ⟨rfl, hl, rfl, ?_⟩
        intro m hm'; simp [Hpack.Ctx.endBlock] at hm'
    | Err err =>
      obtain ⟨hshort, rfl⟩ := hr
      exact ⟨by rw [← hlen]; exact hshort, hm, hl, hp, hfit⟩

end HpackRefines
