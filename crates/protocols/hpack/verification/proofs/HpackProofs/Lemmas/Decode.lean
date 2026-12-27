module

public import HpackProofs.Effect.Decode

@[expose] public section

set_option autoImplicit false

/-! # Decoding a field block: top laws against `Hpack.Decodes`

`decode_law`, `decode_complete`, `decode_block`, and `decode_rejects`.
Effect lemmas for `decoder.Decoder.decode` and `decode_loop` live in
`HpackProofs.Effect.Decode`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- A block has at most one first representation. -/
theorem repWire_unique (L : Hpack.Limits) {r r' : Hpack.Rep}
    {a a' rest rest' : Hpack.Bytes} (h : Hpack.RepWire L.policy r a)
    (h' : Hpack.RepWire L.policy r' a') (e : a ++ rest = a' ++ rest') : r = r' ∧ rest = rest' := by
  have h1 := Hpack.Reference.readRep_complete L false h (fun h => absurd h (by simp)) rest
  have h2 := Hpack.Reference.readRep_complete L false h' (fun h => absurd h (by simp)) rest'
  rw [e, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Named unpacking of a cons `Hpack.BlockWire`. -/
structure BlockWireCons (P : Hpack.IntPolicy) (r : Hpack.Rep) (rs : List Hpack.Rep)
    (bs : Hpack.Bytes) where
  head : Hpack.Bytes
  tail : Hpack.Bytes
  eq : bs = head ++ tail
  rep_wire : Hpack.RepWire P r head
  rest_wire : Hpack.BlockWire P rs tail

theorem blockWire_cons {P : Hpack.IntPolicy} {r : Hpack.Rep} {rs : List Hpack.Rep}
    {bs : Hpack.Bytes} (hb : Hpack.BlockWire P (r :: rs) bs) :
    Nonempty (BlockWireCons P r rs bs) := by
  unfold Hpack.BlockWire at hb
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    head := _, tail := _, eq := by assumption, rep_wire := by assumption,
    rest_wire := by assumption }⟩

/-- Named unpacking of `Hpack.Decodes` for wire and reference run. -/
structure DecodesRun (L : Hpack.Limits) (c : Hpack.Ctx) (bs : Hpack.Bytes)
    (hs : List Hpack.Decoded) where
  reps : List Hpack.Rep
  wire : Hpack.BlockWire L.policy reps bs
  ctx1 : Hpack.Ctx
  run_eq : Hpack.run c reps = some (hs, ctx1)

theorem decodes_run {L : Hpack.Limits} {strict : Bool} {c c' : Hpack.Ctx} {bs : Hpack.Bytes}
    {hs : List Hpack.Decoded} (hd : Hpack.Decodes L strict c bs hs c') :
    Nonempty (DecodesRun L c bs hs) := by
  unfold Hpack.Decodes at hd
  casesm* ∃ _, _
  casesm* _ ∧ _
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ reps := _, wire := by assumption, ctx1 := _, run_eq := by assumption }⟩

/-- A block that decodes and exceeds the budget decodes to fields over it. -/
theorem exceeds_charge (L : Hpack.Limits) {B : Nat}
    {c : Hpack.Ctx} {bs : Hpack.Bytes} (hx : Exceeds L B c bs) :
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
      obtain ⟨bw⟩ := blockWire_cons hb
      obtain ⟨rfl, htail⟩ := repWire_unique L hw bw.rep_wire bw.eq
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
      obtain ⟨bw⟩ := blockWire_cons hb
      obtain ⟨rfl, htail⟩ := repWire_unique L hw bw.rep_wire bw.eq
      simp only [Hpack.run, hs, Option.bind_eq_bind, Option.bind_some] at hr
      cases ht : Hpack.run next rs with
      | none => rw [ht] at hr; simp at hr
      | some q =>
        rw [ht] at hr
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
        have := ih rs q.1 q.2 (htail ▸ bw.rest_wire) ht
        rw [← hr.1, charge_append]
        have hco : charge o.toList = o.elim 0 (Hpack.entrySize ∘ Hpack.Decoded.field) := by
          cases o <;> simp [charge_singleton, charge_nil]
        omega

/-- Result predicate for `decode_law`. -/
def DecodeLawResult (d : decoder.Decoder O R) (block : Slice U8) (out : decoder.Fields)
    (decoder' : decoder.Decoder O R) (out' : decoder.Fields) :
    core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => Hpack.Decodes (limitsOf d.limits) true (ctxOf d) (octs block.val)
        (fieldsOf out') (ctxOf decoder') ∧ DecoderHolds decoder' ∧
        charge (fieldsOf out') ≤ out.budget.val
  | .Err .Compression => Hpack.DecoderAllowed (limitsOf d.limits) (ctxOf d) (octs block.val)
        .decodingError
  | .Err .TooLarge => ∀ hs c', Hpack.Decodes (limitsOf d.limits) true (ctxOf d) (octs block.val) hs c' →
      out.budget.val < charge hs

/-- Named result of `decode_law`. -/
structure DecodeLawOut (d : decoder.Decoder O R) (block : Slice U8) (out : decoder.Fields) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  eq : decoder.Decoder.decode so.r so.m sr.r sr.m d block out = ok (res, decoder', out')
  holds : FieldsHolds out'
  budget_eq : out'.budget = out.budget
  limits_ok : res = .Ok () → decoder'.limits = d.limits
  law : DecodeLawResult d block out decoder' out' res

/-- The decode law: what the HTTP/2 engine cites. -/
theorem decode_law (d : decoder.Decoder O R) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) :
    Nonempty (DecodeLawOut d block out) := by
  obtain ⟨do_⟩ := decode_spec d hd block out ho
  have hres := do_.loop_res
  refine ⟨{
    res := do_.res
    decoder' := do_.decoder'
    out' := do_.out'
    eq := do_.eq
    holds := do_.holds
    budget_eq := do_.budget_eq
    limits_ok := do_.limits_ok
    law := ?_
  }⟩
  cases hrr : do_.res with
  | Ok u =>
    cases u
    rw [hrr] at hres
    obtain ⟨hi, hd', hc⟩ := hres
    exact ⟨(interleave_iff _ _ _ _ _).mp hi, hd', hc⟩
  | Err e =>
    rw [hrr] at hres
    cases e with
    | Compression => exact (interleave_none_iff _ _ _).mp hres
    | TooLarge =>
      intro hs c' hdec
      rcases hres with hn | hx
      · exact absurd ⟨hs, c', hdec⟩ ((interleave_none_iff _ _ _).mp hn)
      · obtain ⟨dr⟩ := decodes_run hdec
        exact exceeds_charge _ hx dr.reps hs dr.ctx1 dr.wire dr.run_eq

/-! ## Completeness -/

/-- Named result of `decode_complete`. -/
structure DecodeCompleteOut (d : decoder.Decoder O R) (block : Slice U8) (out : decoder.Fields)
    (hs : List Hpack.Decoded) (c' : Hpack.Ctx) where
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  eq : decoder.Decoder.decode so.r so.m sr.r sr.m d block out = ok (.Ok (), decoder', out')
  fields_eq : fieldsOf out' = hs
  ctx_eq : ctxOf decoder' = c'
  holds : DecoderHolds decoder'

/-- Every block that decodes (strict), to fields within the budget, is
decoded: the decoder gives exactly those fields and that context. -/
theorem decode_complete (d : decoder.Decoder O R) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) (hs : List Hpack.Decoded) (c' : Hpack.Ctx)
    (h : Hpack.Decodes (limitsOf d.limits) true (ctxOf d) (octs block.val) hs c')
    (fits : charge hs ≤ out.budget.val) :
    Nonempty (DecodeCompleteOut d block out hs c') := by
  obtain ⟨dl⟩ := decode_law d hd block out ho
  have hlaw := dl.law
  cases hrr : dl.res with
  | Ok u =>
    cases u
    rw [hrr] at hlaw
    obtain ⟨hdec, hd', -⟩ := hlaw
    obtain ⟨e1, e2⟩ := Hpack.Reference.decodes_unique _ hdec h
    exact ⟨{
      decoder' := dl.decoder'
      out' := dl.out'
      eq := by rw [← hrr]; exact dl.eq
      fields_eq := e1
      ctx_eq := e2
      holds := hd'
    }⟩
  | Err e =>
    rw [hrr] at hlaw
    cases e with
    | Compression => exact absurd ⟨hs, c', h⟩ hlaw
    | TooLarge => exact absurd (hlaw hs c' h) (by omega)

/-! ## Against the reference decoder -/

/-- Named result of `decode_block`. -/
structure DecodeBlockOut (d : decoder.Decoder O R) (block : Slice U8) (out : decoder.Fields)
    (hs : List Hpack.Decoded) (c' : Hpack.Ctx) where
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  eq : decoder.Decoder.decode so.r so.m sr.r sr.m d block out = ok (.Ok (), decoder', out')
  fields_eq : fieldsOf out' = hs
  ctx_eq : ctxOf decoder' = c'
  decoder_holds : DecoderHolds decoder'
  limits_eq : decoder'.limits = d.limits
  out_holds : FieldsHolds out'
  budget_eq : out'.budget = out.budget

/-- A block the reference decoder decodes, to fields within the budget, is
decoded to the same fields and context; the limits stay. -/
theorem decode_block (d : decoder.Decoder O R) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out) (hs : List Hpack.Decoded) (c' : Hpack.Ctx)
    (hdec : Hpack.Reference.decode (limitsOf d.limits) (ctxOf d) (octs block.val) = some (hs, c'))
    (fits : charge hs ≤ out.budget.val) :
    Nonempty (DecodeBlockOut d block out hs c') := by
  have hi : interleave (limitsOf d.limits) (octs block.val).length true false
      (ctxOf d).pendingMin.isNone (ctxOf d) (octs block.val) = some (hs, c') := by
    rw [interleave_eq_decode, hdec]
  obtain ⟨do_⟩ := decode_spec d hd block out ho
  have hres := do_.loop_res
  cases hrr : do_.res with
  | Ok u =>
    cases u
    rw [hrr] at hres
    obtain ⟨hi', hd', -⟩ := hres
    rw [hi] at hi'
    simp only [Option.some.injEq, Prod.mk.injEq] at hi'
    exact ⟨{
      decoder' := do_.decoder'
      out' := do_.out'
      eq := by rw [← hrr]; exact do_.eq
      fields_eq := hi'.1.symm
      ctx_eq := hi'.2.symm
      decoder_holds := hd'
      limits_eq := do_.limits_ok hrr
      out_holds := do_.holds
      budget_eq := do_.budget_eq
    }⟩
  | Err e =>
    rw [hrr] at hres
    cases e with
    | Compression => simp [LoopResult, hi] at hres
    | TooLarge =>
      rcases hres with hn | hx
      · simp [hi] at hn
      · obtain ⟨dr⟩ := decodes_run ((interleave_iff _ _ _ _ _).mp hi)
        exact absurd (exceeds_charge _ hx dr.reps hs dr.ctx1 dr.wire dr.run_eq) (by omega)

/-- A block the reference decoder rejects is rejected. -/
theorem decode_rejects (d : decoder.Decoder O R) (hd : DecoderHolds d) (block : Slice U8)
    (out : decoder.Fields) (ho : FieldsHolds out)
    (hdec : Hpack.Reference.decode (limitsOf d.limits) (ctxOf d) (octs block.val) = none) :
    ∃ e d' out', decoder.Decoder.decode so.r so.m sr.r sr.m d block out = ok (.Err e, d', out') := by
  obtain ⟨dl⟩ := decode_law d hd block out ho
  have hlaw := dl.law
  cases hrr : dl.res with
  | Ok u =>
    cases u
    rw [hrr] at hlaw
    have := (Hpack.Reference.decode_iff _ _ _ _ _).mpr hlaw.1
    rw [hdec] at this; cases this
  | Err e =>
    exact ⟨e, dl.decoder', dl.out', by rw [← hrr]; exact dl.eq⟩

#print axioms decode_law
#print axioms decode_complete
#print axioms set_limit_spec
#print axioms new_spec
#print axioms table_bound

end HpackRefines
