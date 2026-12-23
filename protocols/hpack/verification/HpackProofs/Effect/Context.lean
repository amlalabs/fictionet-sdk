module

public import HpackProofs.Lemmas.Context
import all FictionetProtoHpack.Groups.decoder_Decoder_new
import all FictionetProtoHpack.Groups.decoder_Decoder_put_indexed
import all FictionetProtoHpack.Groups.decoder_Decoder_set_limit
import all FictionetProtoHpack.Groups.decoder_Fields_extend_from
import all FictionetProtoHpack.Groups.decoder_Limits_wide
import all FictionetProtoHpack.Groups.decoder_STATIC_LAST
import all FictionetProtoHpack.Groups.decoder_lower

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for decoder context, `extend_from`, and `put_indexed`

Single owning `Effect` module for `decoder.Fields.extend_from`,
`decoder.STATIC_LAST`, `decoder.Decoder.put_indexed`, `decoder.lower`,
`decoder.Decoder.set_limit`, `decoder.Decoder.new`, and
`decoder.Limits.wide`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

theorem static_last : decoder.STATIC_LAST = 61#u64 := by
  unfold decoder.STATIC_LAST; rfl

/-- Named characterization of `decoder.Limits.wide`. -/
structure LimitsWideOut where
  limits : decoder.Limits
  eq : decoder.Limits.wide = ok limits
  limits_eq : limits = decoder.Limits.mk
    (decoder.Bound.mk core.num.U64.MAX 11#usize)
    (decoder.Bound.mk core.num.U64.MAX 11#usize)
    (decoder.Bound.mk core.num.U64.MAX 11#usize)
    (decoder.Bound.mk core.num.U64.MAX 11#usize)
  field_val : limits.field_index.value_max.val = core.num.U64.MAX.val
  field_oct : limits.field_index.octets_max.val = 11
  name_oct : limits.name_index.octets_max.val = 11

theorem limits_wide_spec : Nonempty LimitsWideOut := by
  have heq : ∃ L, decoder.Limits.wide = ok L := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := heq
  have hdef := hL
  unfold decoder.Limits.wide at hdef
  simp only [ok.injEq] at hdef
  subst hdef
  exact ⟨{
    limits := _
    eq := hL
    limits_eq := rfl
    field_val := rfl
    field_oct := rfl
    name_oct := rfl
  }⟩

theorem lower_spec (p : Option Usize) (limit : Usize) :
    ∃ m, decoder.lower p limit = ok m ∧
      m.val = (match p.map (·.val) with | some m => min m limit.val | none => limit.val) := by
  cases p with
  | none => exact ⟨_, rfl, rfl⟩
  | some least =>
    by_cases hl : limit < least
    · refine ⟨limit, by simp [decoder.lower, hl], ?_⟩
      have := (UScalar.lt_equiv _ _).mp hl
      simp only [Option.map_some, Nat.min_def]; split <;> omega
    · refine ⟨least, by simp [decoder.lower, hl], ?_⟩
      have : ¬ limit.val < least.val := fun h => hl ((UScalar.lt_equiv _ _).mpr h)
      simp only [Option.map_some, Nat.min_def]; split <;> omega

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- Named result of `decoder.Fields.extend_from`. -/
structure ExtendFromOut (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8)
    (ring : table.Table O R) (start length : Usize) where
  res : core.result.Result Unit decoder.DecodeError
  fields' : decoder.Fields
  eq : decoder.Fields.extend_from so.r so.m sr.r sr.m f ring start length = ok (res, fields')
  budget_eq : fields'.budget = f.budget
  outcome : ((flat done).length + cur.length + length.val ≤ f.budget.val ∧ res = .Ok () ∧
      Arena fields' done (cur ++ octs (Ring.read (so.view ring.octets).val start.val length.val))) ∨
    (f.budget.val < (flat done).length + cur.length + length.val ∧ res = .Err .TooLarge ∧
      fields' = f)

theorem extend_from_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (ring : table.Table O R) (start length : Usize) (hs : start.val < (so.view ring.octets).val.length)
    (hl : length.val ≤ (so.view ring.octets).val.length) (h : Arena f done cur) :
    Nonempty (ExtendFromOut f done cur ring start length) := by
  have ho := h.octets
  have hu := h.used
  have hr := h.room
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (Usize.sub_spec (x := alloc.vec.Vec.len f.octets)
    (y := f.used) (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hdv
  by_cases big : f.budget.val < (flat done).length + cur.length + length.val
  · have c : length > d := (UScalar.lt_equiv _ _).mpr (by omega)
    exact ⟨{
      res := .Err .TooLarge
      fields' := f
      eq := by unfold decoder.Fields.extend_from; simp only [hd, bind_ok, c, ↓reduceIte]
      budget_eq := rfl
      outcome := Or.inr ⟨big, rfl, rfl⟩
    }⟩
  have c : ¬ length > d := fun c => big (by have := (UScalar.lt_equiv _ _).mp c; omega)
  obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := f.used) (y := length)
    (by have := f.octets.property; scalar_tac))
  have hfit : u1.val ≤ f.octets.val.length := by omega
  obtain ⟨p, hp, hrest⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := f.used, «end» := u1 } f.octets.slice
      (by show f.used.val ≤ u1.val; omega) hfit)
  have hs2 := hrest.2.1
  have hback := hrest.2.2
  have hpl : p.1.length = length.val := by
    simp only [Slice.length] at hs2 ⊢; rw [hs2]; omega
  obtain ⟨s1, hrd, hs1v⟩ := ok_of_spec (table_read_spec ring start p.1 hs
    (by rw [hpl]; exact hl))
  have hs1l : s1.val.length = length.val := by rw [hs1v, Ring.length_read, ← hpl]
  have hw := written_setSlice f.octets.val s1.val f.used.val (by omega)
  exact ⟨{
    res := .Ok ()
    fields' := { f with octets := { slice := p.2 s1 }, used := u1 }
    eq := by
      unfold decoder.Fields.extend_from
      simp only [hd, bind_ok, c, ↓reduceIte, hu1, alloc.vec.Vec.index_mut, hp, bind_tc_ok,
        pure_tc_eq, uncurry_apply_pair, hrd]
    budget_eq := rfl
    outcome := Or.inl ⟨by omega, rfl, {
      octets := by show (p.2 s1).val.length = f.budget.val; rw [hback]; simp [List.length_setSlice!]; exact ho
      rows := h.rows
      count := h.count
      charged := h.charged
      within := h.within
      used := by show u1.val = _; simp only [List.length_append, octs, List.length_map, Ring.length_read]; omega
      room := by show u1.val ≤ f.budget.val; omega
      content := by
        show octs ((p.2 s1).val.take u1.val) = _
        rw [hback, Slice.setSlice!_val]
        rw [show u1.val = f.used.val + s1.val.length by omega] at *
        have hc := h.content
        unfold written at hc
        rw [show f.octets.slice.val = f.octets.val from rfl, hw, hc, hs1v, List.append_assoc, ← hpl]
      row := fun i hi => by
        obtain ⟨ra⟩ := h.row i hi
        exact ⟨{
          row := ra.row
          get := ra.get
          start_eq := ra.start_eq
          name_eq := ra.name_eq
          value_eq := ra.value_eq
          never_eq := ra.never_eq
        }⟩
    }⟩
  }⟩

theorem put_indexed_spec (d : decoder.Decoder O R) {es : List Hpack.Field} (ht : TableHolds d.table es)
    (i : U64) (whole : Bool) (out : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (ha : Arena out done cur) :
    Nonempty (PutIdxOut (Hpack.lookup es i.val) whole out done cur
      (decoder.Decoder.put_indexed so.r so.m sr.r sr.m d i whole out)) := by
  by_cases hs : i.val ≤ 61
  · have c : i ≤ decoder.STATIC_LAST := (UScalar.le_equiv _ _).mpr (by rw [static_last]; exact hs)
    obtain ⟨ps⟩ := put_static_spec i whole es out hs ha
    exact ⟨{
      res := ps.res
      out' := ps.out'
      eq := by unfold decoder.Decoder.put_indexed; simp only [c, ↓reduceIte, ps.eq]
      budget_eq := ps.budget_eq
      arena_any := ps.arena_any
      idx_res := ps.idx_res
    }⟩
  have c : ¬ i ≤ decoder.STATIC_LAST := fun c => hs (by
    have := (UScalar.le_equiv _ _).mp c; rw [static_last] at this; exact this)
  have h61 : (decoder.STATIC_LAST).val = 61 := by rw [static_last]; rfl
  obtain ⟨a, ha1, ha2, -⟩ := ok_of_spec (U64.sub_spec (x := i) (y := decoder.STATIC_LAST)
    (by rw [h61]; omega))
  obtain ⟨nw, hn1, hn2, -⟩ := ok_of_spec (U64.sub_spec (x := a) (y := 1#u64)
    (by rw [ha2, h61]; show 1 ≤ _; omega))
  have hnw : nw.val = i.val - 62 := by rw [hn2, ha2, h61]; rfl
  have hcl : (UScalar.cast .U64 d.table.count).val = es.length := by
    rw [cast_u64_usize, ht.count]
  have hlook : Hpack.lookup es i.val = es[i.val - 62]? := lookup_dynamic es i.val (by omega)
  by_cases big : es.length ≤ nw.val
  · have c2 : nw ≥ UScalar.cast .U64 d.table.count := (UScalar.le_equiv _ _).mpr (by omega)
    exact ⟨{
      res := .Err .Compression
      out' := out
      eq := by
        unfold decoder.Decoder.put_indexed
        simp only [c, ↓reduceIte, ha1, hn1, bind_ok, table_len_eq, lift, c2]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      idx_res := by show Hpack.lookup es i.val = none; rw [hlook, List.getElem?_eq_none (by omega)]
    }⟩
  have c2 : ¬ nw ≥ UScalar.cast .U64 d.table.count := fun c2 => big (by
    have := (UScalar.le_equiv _ _).mp c2; omega)
  have hcnt := ht.count_lt
  have hmax : nw.val ≤ Usize.max := by
    have := (sr.view d.table.rows).property; simp only [Slice.length] at hcnt; omega
  have hcv := cast_usize_u64 nw hmax
  obtain ⟨r, hr, hcase⟩ := ok_of_spec (table_row_spec ht (UScalar.cast .Usize nw))
  cases hcase with
  | inl h => omega
  | inr hsome =>
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i row e hr_eq he hrh
  subst hr_eq
  rw [hcv] at he
  have hmem : e ∈ es := List.mem_of_getElem? he
  have hlook' : Hpack.lookup es i.val = some e := by rw [hlook, ← hnw]; exact he
  have hrh' := hrh
  obtain ⟨hrn, hrv, hrs, -⟩ := hrh'
  obtain ⟨h32, hsz⟩ := ht.room_pos hmem
  have hst : row.start.val < (so.view d.table.octets).val.length := hrs (by simp only [Slice.length]; omega)
  have hnl : row.name.val ≤ (so.view d.table.octets).val.length := by
    rw [hrn]; unfold Hpack.entrySize at hsz; omega
  have hvl : row.value.val ≤ (so.view d.table.octets).val.length := by
    rw [hrv]; unfold Hpack.entrySize at hsz; omega
  obtain ⟨vs⟩ := table_value_start_spec ht hrh hmem
  obtain ⟨ef1⟩ := extend_from_spec out d.table row.start row.name hst hnl ha
  rcases ef1.outcome with ⟨hfit, hr1, harena1⟩ | ⟨hov, hr1, hf1⟩
  · rw [vs.name_eq] at harena1
    cases whole with
    | true =>
      obtain ⟨ef2⟩ := extend_from_spec ef1.fields' d.table vs.start row.value
        (vs.in_bounds (by simp only [Slice.length]; omega)) hvl harena1
      rcases ef2.outcome with ⟨hfit2, hr2, harena2⟩ | ⟨hov2, hr2, hf2⟩
      · rw [vs.value_eq] at harena2
        exact ⟨{
          res := .Ok row.name
          out' := ef2.fields'
          eq := by
            unfold decoder.Decoder.put_indexed
            simp only [c, ↓reduceIte, ha1, hn1, bind_ok, table_len_eq, lift, c2, hr, ef1.eq, hr1,
              uncurry_apply_pair, vs.eq, ef2.eq, hr2]
          budget_eq := ef2.budget_eq.trans ef1.budget_eq
          arena_any := ⟨_, harena2⟩
          idx_res := ⟨e, hlook', hrn, by simpa using harena2⟩
        }⟩
      · exact ⟨{
          res := .Err .TooLarge
          out' := ef1.fields'
          eq := by
            unfold decoder.Decoder.put_indexed
            simp only [c, ↓reduceIte, ha1, hn1, bind_ok, table_len_eq, lift, c2, hr, ef1.eq, hr1,
              uncurry_apply_pair, vs.eq, ef2.eq, hr2, hf2]
          budget_eq := ef1.budget_eq
          arena_any := ⟨_, harena1⟩
          idx_res := ⟨e, hlook', by
            rw [ef1.budget_eq] at hov2
            have := hrv
            simp only [↓reduceIte, List.length_append] at hov2 ⊢; omega⟩
        }⟩
    | false =>
      exact ⟨{
        res := .Ok row.name
        out' := ef1.fields'
        eq := by
          unfold decoder.Decoder.put_indexed
          simp only [c, ↓reduceIte, ha1, hn1, bind_ok, table_len_eq, lift, c2, hr, ef1.eq, hr1,
            uncurry_apply_pair, Bool.false_eq_true]
        budget_eq := ef1.budget_eq
        arena_any := ⟨_, harena1⟩
        idx_res := ⟨e, hlook', hrn, by simpa using harena1⟩
      }⟩
  · exact ⟨{
      res := .Err .TooLarge
      out' := out
      eq := by
        unfold decoder.Decoder.put_indexed
        simp only [c, ↓reduceIte, ha1, hn1, bind_ok, table_len_eq, lift, c2, hr, ef1.eq, hr1, hf1,
          uncurry_apply_pair]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      idx_res := ⟨e, hlook', by cases whole <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    }⟩

theorem set_limit_limits (d : decoder.Decoder O R) (limit : Usize) (b : Bool)
    (d' : decoder.Decoder O R)
    (h : decoder.Decoder.set_limit so.r so.m sr.r sr.m d limit = ok (b, d')) :
    d'.limits = d.limits := by
  unfold decoder.Decoder.set_limit at h
  simp only [table_room_eq, bind_ok] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · split at h
    · obtain ⟨m, hm, -⟩ := lower_spec d.pending_min limit
      rw [hm, bind_ok] at h
      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

/-- Named result of `decoder.Decoder.set_limit`. -/
structure SetLimitOut (d : decoder.Decoder O R) (limit : Usize) where
  changed : Bool
  decoder' : decoder.Decoder O R
  eq : decoder.Decoder.set_limit so.r so.m sr.r sr.m d limit = ok (changed, decoder')
  changed_iff : changed = true ↔ limit.val ≤ (so.view d.table.octets).val.length
  on_true : changed = true → ctxOf decoder' = (ctxOf d).setLimit limit.val ∧ DecoderHolds decoder'
  on_false : changed = false → decoder' = d
  limits_eq : decoder'.limits = d.limits

/-- RFC 7541 section 4.2 (`Ctx.setLimit`): the limit changes exactly when
it is within the room the table was made with. -/
theorem set_limit_spec (d : decoder.Decoder O R) (hd : DecoderHolds d) (limit : Usize) :
    Nonempty (SetLimitOut d limit) := by
  by_cases big : (so.view d.table.octets).val.length < limit.val
  · have c : limit > Slice.len (so.view d.table.octets) :=
      (UScalar.lt_equiv _ _).mpr (by simpa using big)
    exact ⟨{
      changed := false
      decoder' := d
      eq := by unfold decoder.Decoder.set_limit; simp only [table_room_eq, bind_ok, c, ↓reduceIte]
      changed_iff := by simp only [Bool.false_eq_true, false_iff]; omega
      on_true := fun h => absurd h (by decide)
      on_false := fun _ => rfl
      limits_eq := rfl
    }⟩
  have c : ¬ limit > Slice.len (so.view d.table.octets) := fun c => big (by
    have := (UScalar.lt_equiv _ _).mp c; simpa using this)
  by_cases low : limit.val < d.max_size.val
  · have c2 : limit < d.max_size := (UScalar.lt_equiv _ _).mpr low
    obtain ⟨m, hm, hmv⟩ := lower_spec d.pending_min limit
    have hroom : limit.val ≤ (so.view d.table.octets).val.length := by omega
    have hb : BlockHolds { d with limit := limit, pending_min := some m } := {
      table := hd.table
      size := hd.size
      max_room := hd.max_room
      limit_room := hroom
      pending_le := fun m' hm' => by
        simp only [Option.some.injEq] at hm'
        subst hm'
        show m.val ≤ limit.val
        rw [hmv]; split <;> simp only [Nat.min_le_right, Nat.le_refl]
      one := hd.one
    }
    have hbelow : m.val < d.max_size.val := by
      rw [hmv]
      cases hp : d.pending_min with
      | none => simp only [Option.map_none]; omega
      | some least =>
        have := hd.below least hp
        simp only [Option.map_some, Nat.min_def]; split <;> omega
    exact ⟨{
      changed := true
      decoder' := { d with limit := limit, pending_min := some m }
      eq := by
        unfold decoder.Decoder.set_limit
        simp only [table_room_eq, bind_ok, c, ↓reduceIte, c2, hm]
      changed_iff := by simp only [true_iff]; omega
      on_true := fun _ => ⟨by simp only [ctxOf, Hpack.Ctx.setLimit, low, ↓reduceIte, Option.map_some, hmv]; rfl,
        { toBlockHolds := hb
          settled := fun h => absurd h (by simp)
          below := fun m' hm' => by simp only [Option.some.injEq] at hm'; subst hm'; exact hbelow }⟩
      on_false := fun h => absurd h (by decide)
      limits_eq := rfl
    }⟩
  · have c2 : ¬ limit < d.max_size := fun c2 => low ((UScalar.lt_equiv _ _).mp c2)
    have hroom : limit.val ≤ (so.view d.table.octets).val.length := by omega
    have hb : BlockHolds { d with limit := limit } := {
      table := hd.table
      size := hd.size
      max_room := hd.max_room
      limit_room := hroom
      pending_le := fun m hm => by have := hd.below m hm; show m.val ≤ limit.val; omega
      one := hd.one
    }
    exact ⟨{
      changed := true
      decoder' := { d with limit := limit }
      eq := by
        unfold decoder.Decoder.set_limit
        simp only [table_room_eq, bind_ok, c, ↓reduceIte, c2]
      changed_iff := by simp only [true_iff]; omega
      on_true := fun _ => ⟨by simp only [ctxOf, Hpack.Ctx.setLimit, low, ↓reduceIte],
        { toBlockHolds := hb
          settled := fun _ => by show d.max_size.val ≤ limit.val; omega
          below := hd.below }⟩
      on_false := fun h => absurd h (by decide)
      limits_eq := rfl
    }⟩

/-- `Decoder::new`: an empty context (`Ctx.initial limit`) on the caller's
octets and rows, made exactly when the rows are as many as `layout` gives for
the octets, the limit is within the octets, and the name index limits admit
one octet. -/
theorem new_spec (octets : O) (rows : R) (limit : Usize) (limits : decoder.Limits) :
    ∃ o, decoder.Decoder.new so.r so.m sr.r sr.m octets rows limit limits = ok o ∧
      (o.isSome = true ↔ (sr.view rows).length = (so.view octets).length / 32 + 1 ∧
        limit.val ≤ (so.view octets).length ∧ 1 ≤ limits.name_index.octets_max.val) ∧
      ∀ d, o = some d → ctxOf d = Hpack.Ctx.initial limit.val ∧ DecoderHolds d ∧
        d.limits = limits ∧ d.table.octets = octets := by
  unfold decoder.Decoder.new
  obtain ⟨o, ho, hsome, hnone⟩ := ok_of_spec (table_new_spec octets rows)
  simp only [ho, bind_ok]
  by_cases hl : (sr.view rows).length = (so.view octets).length / 32 + 1
  swap
  · rw [hnone hl]
    exact ⟨_, rfl, by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega,
      fun d h => by cases h⟩
  obtain ⟨t, rfl, hth, hto⟩ := hsome hl
  simp only
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (table_room_spec t)
  simp only [hn, bind_ok]
  rw [hto] at hnv
  by_cases big : (so.view octets).length < limit.val
  · have c : limit > n := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [c, ↓reduceIte]
    exact ⟨_, rfl, by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega,
      fun d h => by cases h⟩
  have c : ¬ limit > n := fun c => big (by have := (UScalar.lt_equiv _ _).mp c; omega)
  simp only [c, ↓reduceIte]
  by_cases z : limits.name_index.octets_max.val = 0
  · have c2 : limits.name_index.octets_max = 0#usize := UScalar.val_eq_imp _ _ (by rw [z]; rfl)
    simp only [c2, ↓reduceIte]
    exact ⟨_, rfl, by simp, fun d h => by cases h⟩
  have c2 : ¬ limits.name_index.octets_max = 0#usize := fun e => z (by rw [e]; rfl)
  simp only [c2, ↓reduceIte]
  have hte := hth.tableOf_eq
  refine ⟨_, rfl, by simp only [Option.isSome_some, true_iff]; omega, fun d hd => ?_⟩
  simp only [Option.some.injEq] at hd
  subst hd
  have htl' : (so.view t.octets).val.length = (so.view octets).length := by rw [hto]
  refine ⟨by simp [ctxOf, Hpack.Ctx.initial, hte], ?_, rfl, hto⟩
  exact {
    toBlockHolds := {
      table := hth.self
      size := by show Hpack.tableSize (tableOf t) ≤ limit.val; rw [hte]; exact Nat.zero_le _
      max_room := by show limit.val ≤ (so.view t.octets).val.length; simp only [Slice.length] at big htl'; omega
      limit_room := by show limit.val ≤ (so.view t.octets).val.length; simp only [Slice.length] at big htl'; omega
      pending_le := fun m h => absurd h (by simp)
      one := by show 1 ≤ limits.name_index.octets_max.val; omega
    }
    settled := fun _ => Nat.le_refl _
    below := fun m h => absurd h (by simp)
  }

end

end HpackRefines
