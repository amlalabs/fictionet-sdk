import HpackProofs.Lemmas.EncodeBlock
import HpackProperties

/-! # The top theorem of the field block encoder, against the RFC spec alone

`encoder_rfc` names only translated functions and the definitions of
`HpackProtoSpec` and `HpackDecodeSpec` (RFC 7541 Sections 2.1, 4.2, 6.2.2,
6.2.3 and 6.3). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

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

/-- The relation between a translated encoder and the spec's context. -/
structure EncRel (e : encoder.Encoder) (c : Hpack.Ctx) : Prop where
  max_eq : c.maxSize = e.max_size.val
  limit_eq : c.limit = e.limit.val
  pending_eq : c.pendingMin = e.pending_min.map (·.val)
  fits : Hpack.Properties.Fits c

theorem least_spec (e : encoder.Encoder) (c : Hpack.Ctx)
    (hp : c.pendingMin = e.pending_min.map (·.val)) (l : Usize) :
    ∃ x, encoder.least e.pending_min l = ok x ∧
      x.val = (match c.pendingMin with
        | some m => min m l.val
        | none => l.val) := by
  rw [hp]
  exact least_eff e.pending_min l

theorem set_limit_rel (e : encoder.Encoder) (c : Hpack.Ctx) (h : EncRel e c) (l : Usize) :
    ∃ e', encoder.Encoder.set_limit e l = ok e' ∧ EncRel e' (c.setLimit l.val) := by
  by_cases lt : l.val < e.max_size.val
  · have lt' : l < e.max_size := (UScalar.lt_equiv _ _).mpr lt
    have ltc : l.val < c.maxSize := by rw [h.max_eq]; exact lt
    obtain ⟨x, hx, hxv⟩ := least_spec e c h.pending_eq l
    refine ⟨{ e with limit := l, pending_min := some x }, encoder_set_limit_lt e l x lt' hx, {
      max_eq := h.max_eq
      limit_eq := rfl
      pending_eq := by
        simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte, Option.map, hxv]
        cases c.pendingMin <;> rfl
      fits := fun m hm' => by
        simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte, Option.some.injEq] at hm' ⊢
        subst hm'
        cases hc : c.pendingMin with
        | none => exact ⟨Nat.le_refl _, ltc⟩
        | some q =>
          refine ⟨Nat.min_le_right _ _, ?_⟩
          show min q l.val < c.maxSize
          have := Nat.min_le_right q l.val
          omega
    }⟩
  · have lt' : ¬ l < e.max_size := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    have ltc : ¬ l.val < c.maxSize := by rw [h.max_eq]; exact lt
    refine ⟨{ e with limit := l }, encoder_set_limit_ge e l lt', {
      max_eq := h.max_eq
      limit_eq := rfl
      pending_eq := by simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte]; exact h.pending_eq
      fits := fun m hm' => by
        simp only [Hpack.Ctx.setLimit, ltc, ↓reduceIte] at hm' ⊢
        obtain ⟨-, h2⟩ := h.fits m hm'
        exact ⟨by omega, h2⟩
    }⟩

/-- RFC 7541 Sections 2.1, 4.2, 6.2.2, 6.2.3 and 6.3. -/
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
  exists EncRel, FieldsHolds
  refine ⟨?_, set_limit_rel, ?_, ?_⟩
  · exact ⟨encoder.Encoder.mk limit limit none, encoder_new_eq limit, {
      max_eq := rfl
      limit_eq := rfl
      pending_eq := rfl
      fits := fun m hm' => by simp [Hpack.Ctx.initial] at hm'
    }⟩
  · intro budget
    obtain ⟨wb⟩ := with_budget_spec budget
    refine ⟨wb.fields, wb.eq, wb.arena.holds, ?_⟩
    rw [listOf_eq, wb.fields_eq]; rfl
  · refine ⟨?_, ?_⟩
    · intro f hf nm vl never
      obtain ⟨pf⟩ := push_field_spec f hf nm vl never
      exists pf.res, pf.fields'
      refine ⟨pf.eq, pf.holds, ?_⟩
      rw [listOf_eq, listOf_eq]
      have hfe : match pf.res with
          | .Ok () => fieldsOf pf.fields' = fieldsOf f ++ [⟨⟨octs nm.val, octs vl.val⟩, never⟩]
          | .Err _ => fieldsOf pf.fields' = fieldsOf f := by
        cases pf
        rename_i res _ _ _ _ hfe'
        cases res with
        | Ok u => cases u; exact hfe'
        | Err _ => exact hfe'
      cases hrr : pf.res with
      | Ok u => cases u; rw [hrr] at hfe; simp only at hfe ⊢; rw [hfe]; simp [octs, oct]
      | Err err => rw [hrr] at hfe; simp only at hfe ⊢; rw [hfe]
    · intro e c hrel f out hf
      obtain ⟨eb⟩ := encode_spec e f hf out
      have hW := eb.bytes_eq
      rw [block_eq e c hrel.pending_eq f] at hW
      have hall := Hpack.Properties.encBlock_allowed c hrel.fits (listOf f)
      exists eb.res, eb.encoder', eb.out'
      refine ⟨eb.eq, ?_⟩
      exists Hpack.Properties.encBlock c (listOf f), Hpack.Properties.encNext c
      refine ⟨hall, ?_⟩
      have hlen : eb.bytes.length = (Hpack.Properties.encBlock c (listOf f)).length := by
        rw [← hW]; simp
      have hout := eb.outcome
      cases hrr : eb.res with
      | Ok n =>
        rw [hrr] at hout
        obtain ⟨hn, htake, he'⟩ := hout
        refine ⟨by rw [hn, hlen], by rw [htake]; exact hW, ?_⟩
        rw [he']
        unfold afterBlock Hpack.Properties.encNext
        cases hq : e.pending_min with
        | none =>
          have hc : c.pendingMin = none := by rw [hrel.pending_eq, hq]; rfl
          simp only [hc]
          exact {
            max_eq := hrel.max_eq, limit_eq := hrel.limit_eq, pending_eq := rfl
            fits := fun m hm' => by simp [Hpack.Ctx.endBlock] at hm'
          }
        | some q =>
          have hc : c.pendingMin = some q.val := by rw [hrel.pending_eq, hq]; rfl
          simp only [hc]
          exact {
            max_eq := rfl, limit_eq := hrel.limit_eq, pending_eq := rfl
            fits := fun m hm' => by simp [Hpack.Ctx.endBlock] at hm'
          }
      | Err err =>
        rw [hrr] at hout
        obtain ⟨hshort, he'⟩ := hout
        rw [he']
        exact ⟨by rw [← hlen]; exact hshort, hrel⟩

end HpackRefines
