module

public import HpackRefines.Rep

@[expose] public section

set_option autoImplicit false

/-! # Decoding a field block

`Decoder::decode` decodes one complete field block into the arena. The
decode law (`decode_law`) is what the HTTP/2 engine cites: on success the
block decodes (`Hpack.Decodes`, strict) to the arena's fields and the new
context, the decoder invariant holds again, and the fields fit the arena's
budget (the HPACK-bomb bound); a decoding error happens only for a block that
does not decode; a full arena only for a block that does not decode or whose
fields exceed the budget (`Hpack.Exceeds`). `decode_complete` is the
converse: every block that decodes, to fields within the budget, decodes. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-! ## The loop -/

/-- What the decoding loop may end with, for the whole block. -/
def LoopResult (L : Hpack.Limits) (budget : Nat) (c₀ : Hpack.Ctx) (bs : Hpack.Bytes)
    (d' : decoder.Decoder) (out' : decoder.Fields) :
    core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs =
      some (fieldsOf out', ctxOf d') ∧ DecoderHolds d' ∧ charge (fieldsOf out') ≤ budget
  | .Err .Compression => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs = none
  | .Err .TooLarge => interleave L bs.length true false c₀.pendingMin.isNone c₀ bs = none ∨
      Hpack.Exceeds L budget c₀ bs

theorem octs_drop_ne (block : Slice U8) (pos : Nat) (h : pos < block.length) :
    octs (block.val.drop pos) ≠ [] := by
  simp [octs]; simp only [Slice.length] at h; omega

theorem decode_loop_spec (d₀ : decoder.Decoder) (block : Slice U8) (budget : Nat) :
    ∀ (k : Nat) (d : decoder.Decoder) (cursor : decoder.Cursor) (out : decoder.Fields)
      (done : List Hpack.Decoded),
      block.length - cursor.at.val = k → cursor.at.val ≤ block.length →
      BlockHolds d → d.limits = d₀.limits → d.limit = d₀.limit → d.pending_min = d₀.pending_min →
      (cursor.met = true → d.max_size.val ≤ d.limit.val) →
      Arena out done [] → out.budget.val = budget →
      Progress (limitsOf d₀.limits) budget (ctxOf d₀) (octs block.val)
        (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
        (octs (block.val.drop cursor.at.val)) done →
      ∃ r d' out', decoder.Decoder.decode_loop d block out cursor = ok (r, d', out') ∧
        out'.budget = out.budget ∧ FieldsHolds out' ∧
        LoopResult (limitsOf d₀.limits) budget (ctxOf d₀) (octs block.val) d' out' r ∧
        (r = .Ok () → d'.limits = d₀.limits)
  | k, d, cursor, out, done, hk, hle, hd, hlim, hlimit, hpend, hmet, ha, hb, hp => by
    rw [decoder.Decoder.decode_loop]
    by_cases hlt : cursor.at.val < block.length
    · have c : cursor.at < Slice.len block := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      simp only [c, ↓reduceIte]
      obtain ⟨r, d', c', o', hrep, hb1, hh, hres, hok⟩ :=
        representation_spec d hd block cursor out ha hlt hmet
      simp only [hrep, bind_ok, uncurry_apply_pair]
      rw [hlim] at hres
      have hne := octs_drop_ne block cursor.at.val hlt
      rcases r with ⟨⟩ | e
      · obtain ⟨rep, o, hrd, hst, ha', hs', hm'⟩ := hres
        obtain ⟨hd', hl', hp', hli', hat', hle', hmet'⟩ := hok rfl
        have hfit : charge (done ++ o.toList) ≤ budget := by rw [← hb, ← hb1]; exact ha'.within
        have hp2 := hp.next hrd hst hfit
        rw [← hs', ← hm'] at hp2
        have h0 : decide (c'.at.val = 0) = false := by simp; omega
        rw [← h0] at hp2
        obtain ⟨r2, d2, o2, hl2, hb2, hh2, hres2, hlim2⟩ := decode_loop_spec d₀ block budget
          (block.length - c'.at.val) d' c' o' (done ++ o.toList) rfl hle' hd'
          (hli'.trans hlim) (hl'.trans hlimit) (hp'.trans hpend) hmet' ha'
          (by rw [hb1, hb]) hp2
        exact ⟨r2, d2, o2, hl2, hb2.trans hb1, hh2, hres2, hlim2⟩
      · cases e with
        | Compression =>
          exact ⟨_, _, _, rfl, hb1, hh, hp.dead (interleave_rep_none _ _ _ _ _ _ hne hres),
            fun h => absurd h (by simp)⟩
        | TooLarge =>
          refine ⟨_, _, _, rfl, hb1, hh, ?_, fun h => absurd h (by simp)⟩
          rcases hres with hn | ⟨rep, rest, o, c'', hrd, hst, big⟩
          · exact Or.inl (hp.dead (interleave_rep_none _ _ _ _ _ _ hne hn))
          · exact Or.inr (hp.field hrd hst (by rw [← hb]; exact big))
    · have c : ¬ cursor.at < Slice.len block := fun c => hlt (by
        have := (UScalar.lt_equiv _ _).mp c; simpa using this)
      simp only [c, ↓reduceIte]
      have hnil : octs (block.val.drop cursor.at.val) = [] := by
        simp [octs]; simp only [Slice.length] at hlt hle; omega
      rw [hnil] at hp
      have hfin := hp.finish
      have hdone := ha.fieldsOf_eq
      cases hm : cursor.met with
      | true =>
        simp only [↓reduceIte]
        rw [hm] at hfin
        simp only [↓reduceIte] at hfin
        refine ⟨_, _, _, rfl, rfl, ha.holds, ⟨?_, ?_, ?_⟩, fun _ => hlim⟩
        · rw [hfin, hdone]; rfl
        · exact ⟨⟨hd.table, hd.size, hd.max_room, hd.limit_room, fun m h => absurd h (by simp), hd.one⟩,
            fun _ => hmet hm, fun m h => absurd h (by simp)⟩
        · rw [hdone, ← hb]; exact ha.within
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm] at hfin
        simp only [Bool.false_eq_true, ↓reduceIte] at hfin
        exact ⟨_, _, _, rfl, rfl, ha.holds, hfin, fun h => absurd h (by simp)⟩
  termination_by k => k
  decreasing_by omega

/-! ## The decode law -/

/-- What `decode` gives, against `interleave`. -/
theorem decode_spec (d : decoder.Decoder) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) :
    ∃ r d' out', decoder.Decoder.decode d block out = ok (r, d', out') ∧
      FieldsHolds out' ∧ out'.budget = out.budget ∧
      LoopResult (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val) d' out' r ∧
      (r = .Ok () → d'.limits = d.limits) := by
  unfold decoder.Decoder.decode
  obtain ⟨out1, hc, ha1, hb1⟩ := clear_holds out ho
  simp only [hc, decoder.unconstrained, core.option.Option.is_none, bind_ok]
  have hp := Progress.start (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val)
  have hpn : (ctxOf d).pendingMin.isNone = d.pending_min.isNone := by
    simp only [ctxOf]; cases d.pending_min <;> rfl
  rw [hpn] at hp
  have hp' : Progress (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val)
      (decide ((0#usize : Usize).val = 0)) false d.pending_min.isNone (ctxOf d)
      (octs (block.val.drop (0#usize : Usize).val)) [] := by
    simpa using hp
  obtain ⟨r, d', out', hl, hb', hh, hres, hlim⟩ := decode_loop_spec d block out.budget.val _ d
    { «at» := 0#usize, started := false, met := d.pending_min.isNone } out1 [] rfl
    (by simp) hd.toBlockHolds rfl rfl rfl
    (fun hm => hd.settled (by simpa using hm)) ha1 (by rw [hb1]) hp'
  exact ⟨r, d', out', hl, hh, hb'.trans hb1, hres, hlim⟩

/-- The decode law: what the HTTP/2 engine cites (see the module comment). -/
theorem decode_law (d : decoder.Decoder) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) :
    ∃ r d' out', decoder.Decoder.decode d block out = ok (r, d', out') ∧
      FieldsHolds out' ∧ out'.budget = out.budget ∧
      match r with
      | .Ok () => Hpack.Decodes (limitsOf d.limits) true (ctxOf d) (octs block.val)
            (fieldsOf out') (ctxOf d') ∧ DecoderHolds d' ∧ charge (fieldsOf out') ≤ out.budget.val
      | .Err .Compression => Hpack.DecoderAllowed (limitsOf d.limits) (ctxOf d) (octs block.val) .decodingError
      | .Err .TooLarge =>
          Hpack.DecoderAllowed (limitsOf d.limits) (ctxOf d) (octs block.val) .decodingError ∨
          Hpack.Exceeds (limitsOf d.limits) out.budget.val (ctxOf d) (octs block.val) := by
  obtain ⟨r, d', out', hl, hh, hb, hres, -⟩ := decode_spec d hd block out ho
  have one : 1 ≤ (limitsOf d.limits).maxOctets .nameIndex := hd.one
  refine ⟨r, d', out', hl, hh, hb, ?_⟩
  rcases r with ⟨⟩ | e
  · obtain ⟨hi, hd', hc⟩ := hres
    exact ⟨(interleave_iff _ one _ _ _ _).mp hi, hd', hc⟩
  · cases e with
    | Compression => exact (interleave_none_iff _ one _ _).mp hres
    | TooLarge =>
      rcases hres with hn | hx
      · exact Or.inl ((interleave_none_iff _ one _ _).mp hn)
      · exact Or.inr hx

/-! ## Completeness -/

/-- A block has at most one first representation. -/
theorem repWire_unique (L : Hpack.Limits) (one : 1 ≤ L.maxOctets .nameIndex) {r r' : Hpack.Rep}
    {a a' rest rest' : Hpack.Bytes} (h : Hpack.RepWire L.policy r a)
    (h' : Hpack.RepWire L.policy r' a') (e : a ++ rest = a' ++ rest') : r = r' ∧ rest = rest' := by
  have h1 := Hpack.Reference.readRep_complete L false h (fun h => absurd h (by simp)) one rest
  have h2 := Hpack.Reference.readRep_complete L false h' (fun h => absurd h (by simp)) one rest'
  rw [e, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- A block that decodes and exceeds the budget decodes to fields over it. -/
theorem exceeds_charge (L : Hpack.Limits) (one : 1 ≤ L.maxOctets .nameIndex) {B : Nat}
    {c : Hpack.Ctx} {bs : Hpack.Bytes} (hx : Hpack.Exceeds L B c bs) :
    ∀ (rs : List Hpack.Rep) (hs : List Hpack.Decoded) (c₁ : Hpack.Ctx),
      Hpack.BlockWire L.policy rs bs → Hpack.run c rs = some (hs, c₁) → B < charge hs := by
  induction hx with
  | @field budget ctx bytes rest rep o next hw hs big =>
    intro rs hs' c₁ hb hr
    cases rs with
    | nil =>
      have := Hpack.Reference.repWire_ne_nil hw
      simp only [Hpack.BlockWire] at hb
      cases bytes with
      | nil => exact absurd rfl this
      | cons _ _ => simp at hb
    | cons r rs =>
      obtain ⟨a, b, he, hwr, -⟩ := hb
      obtain ⟨rfl, rfl⟩ := repWire_unique L one hw hwr he
      simp only [Hpack.run, hs, Option.bind_eq_bind, Option.bind_some] at hr
      cases ht : Hpack.run next rs with
      | none => rw [ht] at hr; simp at hr
      | some q =>
        rw [ht] at hr
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
        rw [← hr.1]
        simp only [Option.toList_some, List.singleton_append]
        rw [show o :: q.1 = [o] ++ q.1 from rfl, charge_append, charge_singleton]
        omega
  | @next budget ctx bytes rest rep o next hw hs hle hx ih =>
    intro rs hs' c₁ hb hr
    cases rs with
    | nil =>
      have := Hpack.Reference.repWire_ne_nil hw
      simp only [Hpack.BlockWire] at hb
      cases bytes with
      | nil => exact absurd rfl this
      | cons _ _ => simp at hb
    | cons r rs =>
      obtain ⟨a, b, he, hwr, hwb⟩ := hb
      obtain ⟨rfl, rfl⟩ := repWire_unique L one hw hwr he
      simp only [Hpack.run, hs, Option.bind_eq_bind, Option.bind_some] at hr
      cases ht : Hpack.run next rs with
      | none => rw [ht] at hr; simp at hr
      | some q =>
        rw [ht] at hr
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
        have := ih rs q.1 q.2 hwb ht
        rw [← hr.1, charge_append]
        have hco : charge o.toList = o.elim 0 (Hpack.entrySize ∘ Hpack.Decoded.field) := by
          cases o <;> simp [charge_singleton, charge_nil]
        omega

/-- Every block that decodes (strict), to fields within the budget, is
decoded: the decoder gives exactly those fields and that context. -/
theorem decode_complete (d : decoder.Decoder) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) (hs : List Hpack.Decoded) (c' : Hpack.Ctx)
    (h : Hpack.Decodes (limitsOf d.limits) true (ctxOf d) (octs block.val) hs c')
    (fits : charge hs ≤ out.budget.val) :
    ∃ d' out', decoder.Decoder.decode d block out = ok (.Ok (), d', out') ∧
      fieldsOf out' = hs ∧ ctxOf d' = c' ∧ DecoderHolds d' := by
  have one : 1 ≤ (limitsOf d.limits).maxOctets .nameIndex := hd.one
  obtain ⟨r, d', out', hl, hh, hb, hres⟩ := decode_law d hd block out ho
  rcases r with ⟨⟩ | e
  · obtain ⟨hdec, hd', -⟩ := hres
    obtain ⟨e1, e2⟩ := Hpack.Reference.decodes_unique _ one hdec h
    exact ⟨d', out', hl, e1, e2, hd'⟩
  · cases e with
    | Compression => exact absurd ⟨hs, c', h⟩ hres
    | TooLarge =>
      rcases hres with hn | hx
      · exact absurd ⟨hs, c', h⟩ hn
      · obtain ⟨rs, hw, -, -, c₁, hr, -⟩ := h
        exact absurd (exceeds_charge _ one hx rs hs c₁ hw hr) (by omega)

/-! ## Against the reference decoder -/

/-- A block the reference decoder decodes, to fields within the budget, is
decoded to the same fields and context; the limits stay. -/
theorem decode_block (d : decoder.Decoder) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) (hs : List Hpack.Decoded) (c' : Hpack.Ctx)
    (hdec : Hpack.Reference.decode (limitsOf d.limits) (ctxOf d) (octs block.val) = some (hs, c'))
    (fits : charge hs ≤ out.budget.val) :
    ∃ d' out', decoder.Decoder.decode d block out = ok (.Ok (), d', out') ∧
      fieldsOf out' = hs ∧ ctxOf d' = c' ∧ DecoderHolds d' ∧ d'.limits = d.limits ∧
      FieldsHolds out' ∧ out'.budget = out.budget := by
  have one : 1 ≤ (limitsOf d.limits).maxOctets .nameIndex := hd.one
  have hi : interleave (limitsOf d.limits) (octs block.val).length true false
      (ctxOf d).pendingMin.isNone (ctxOf d) (octs block.val) = some (hs, c') := by
    rw [interleave_eq_decode, hdec]
  obtain ⟨r, d', out', hl, hh, hb, hres, hlim⟩ := decode_spec d hd block out ho
  rcases r with ⟨⟩ | e
  · obtain ⟨hi', hd', -⟩ := hres
    rw [hi] at hi'
    simp only [Option.some.injEq, Prod.mk.injEq] at hi'
    exact ⟨d', out', hl, hi'.1.symm, hi'.2.symm, hd', hlim rfl, hh, hb⟩
  · cases e with
    | Compression => simp [LoopResult, hi] at hres
    | TooLarge =>
      rcases hres with hn | hx
      · simp [hi] at hn
      · obtain ⟨rs, hw, -, -, c₁, hr, -⟩ := (interleave_iff _ one _ _ _ _).mp hi
        exact absurd (exceeds_charge _ one hx rs hs c₁ hw hr) (by omega)

/-- A block the reference decoder rejects is rejected. -/
theorem decode_rejects (d : decoder.Decoder) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out)
    (hdec : Hpack.Reference.decode (limitsOf d.limits) (ctxOf d) (octs block.val) = none) :
    ∃ e d' out', decoder.Decoder.decode d block out = ok (.Err e, d', out') := by
  have one : 1 ≤ (limitsOf d.limits).maxOctets .nameIndex := hd.one
  obtain ⟨r, d', out', hl, -, -, hres⟩ := decode_law d hd block out ho
  rcases r with ⟨⟩ | e
  · have := (Hpack.Reference.decode_iff _ one _ _ _ _).mpr hres.1
    rw [hdec] at this; cases this
  · exact ⟨e, d', out', hl⟩

#print axioms decode_law
#print axioms decode_complete
#print axioms set_limit_spec
#print axioms new_spec
#print axioms table_bound

end HpackRefines
