module

public import CodecMeaning.Emit
public import CodecMeaning.Uint

@[expose] public section

/-! # What a struct layout's fields write

A `layout!` struct writes its fields one after another. Its emitter is
`Emits::emitter` over the fields as nested pairs: `(W, ())` gives the last
field's emitter, and `(W, (X, R))` gives `Seq` of the field's emitter and
the rest's. A field's refusal becomes the struct's error through `From`.

The struct's lengths are filled from `Wires::length`, which adds up the
sizes of the fields a length covers. Its theorem here says what it computes
from each field's `Layout::size`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## Outcomes -/

/-- An outcome with its refusal turned into another error by `conv`. -/
def mapRefusal {Er E : Type} (conv : Er → E) : core.result.Result Bytes Er →
    core.result.Result Bytes E
  | .Ok W => .Ok W
  | .Err f => .Err (conv f)

/-- One outcome, then another: the bytes of both in order, or the first
refusal. -/
def thenOutcome {E : Type} : core.result.Result Bytes E → core.result.Result Bytes E →
    core.result.Result Bytes E
  | .Ok W, .Ok V => .Ok (W ++ V)
  | .Ok _, .Err e => .Err e
  | .Err f, _ => .Err f

/-- What a `From` impl must do for a struct's refusals to be stated: turn
each error into `conv` of it. Holds for `From<T> for T` (`from_same`). -/
def FromIs {Er E : Type} (F : core.convert.From E Er) (conv : Er → E) : Prop :=
  ∀ f, F.from f = ok (conv f)

theorem from_same (T : Type) : FromIs (core.convert.FromSame T) id := fun _ => rfl

/-- `Into` obtained from `From` delegates to that exact conversion. -/
theorem into_from {A B : Type} (F : core.convert.From B A) (a : A) :
    core.convert.IntoFrom.into F a = F.from a := rfl

#print axioms into_from

/-! ## `Emits` -/

section Emits

variable {E W V Er P Em C : Type} (F : core.convert.From E Er) (conv : Er → E)
  (hF : FromIs F conv) (LW : layout.Layout W V Er P Em C)

include hF in
/-- The last field, `(W, ())`: what the field's emitter gives, its refusal
through `From`. -/
theorem emits_last (v : V) (bytes : Slice U8) (oW : core.result.Result Bytes Er)
    (hW : EmitsAs LW.emitEmitInst (LW.emitter v bytes) oW) :
    EmitsAs
      (PairWTuple.Insts.Fictionet_codecLayoutEmitsAEPairClause1_ValueTupleClause1_Emitter
        F LW).emitEmitInst
      ((PairWTuple.Insts.Fictionet_codecLayoutEmitsAEPairClause1_ValueTupleClause1_Emitter
        F LW).emitter (v, ()) bytes)
      (mapRefusal conv oW) := by
  cases oW with
  | Ok WW =>
    obtain ⟨e, he, hw⟩ := hW
    exact ⟨e, by
      simp [PairWTuple.Insts.Fictionet_codecLayoutEmitsAEPairClause1_ValueTupleClause1_Emitter.emitter,
        he], hw⟩
  | Err f =>
    simp only [EmitsAs] at hW
    simp [EmitsAs, mapRefusal,
      PairWTuple.Insts.Fictionet_codecLayoutEmitsAEPairClause1_ValueTupleClause1_Emitter.emitter,
      hW, hF f]

include hF in
/-- A field and then the rest, `(W, (X, R))`: the field's bytes and then the
rest's, or the field's refusal through `From`, or else the rest's refusal.
The rest's emitter is called only when the field gives one. -/
theorem emits_cons {X R Vs Er2 : Type} (RI : layout.Emits (X × R) E Vs Er2) (v : V) (vs : Vs)
    (bytes : Slice U8) (oW : core.result.Result Bytes Er) (oR : core.result.Result Bytes E)
    (hW : EmitsAs LW.emitEmitInst (LW.emitter v bytes) oW)
    (hR : EmitsAs RI.emitEmitInst (RI.emitter vs bytes) oR) :
    EmitsAs (PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq F LW RI).emitEmitInst
      ((PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq F LW RI).emitter (v, vs) bytes)
      (thenOutcome (mapRefusal conv oW) oR) := by
  cases oW with
  | Err f =>
    simp only [EmitsAs] at hW
    simp [EmitsAs, mapRefusal, thenOutcome,
      PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq.emitter, hW, hF f]
  | Ok WW =>
    obtain ⟨e, he, hw⟩ := hW
    cases oR with
    | Err g =>
      simp only [EmitsAs] at hR
      simp [EmitsAs, mapRefusal, thenOutcome,
        PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq.emitter, he, hR]
    | Ok WR =>
      obtain ⟨r, hr, hrw⟩ := hR
      refine ⟨_, ?_, seq_writes _ _ hw hrw _ rfl⟩
      simp [
        PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq.emitter, he, hr, parse.Seq.new]

end Emits

#print axioms emits_last
#print axioms emits_cons

/-! ## `Wires`: sizes and lengths -/

/-- The bytes the first fields cover, for field sizes `sizes`: the sizes up
to the first clear bit of `covered`, low bit first. -/
def coveredSum : List Nat → Nat → Nat
  | [], _ => 0
  | s :: rest, c => if c % 2 = 0 then 0 else s + coveredSum rest (c / 2)

/-- What the length at place `at` covers: the fields after it, as many as
the bits of `covered` above it say. -/
def lengthSum : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: rest, 0, c => coveredSum rest (c / 2)
  | _ :: rest, pos + 1, c => lengthSum rest pos (c / 2)

/-- The values `vs` of fields with sizes `sizes`: `Wires::size`,
`covered` and `length` give those sums, capped at the largest `usize`. -/
structure WiresSizes {R Vs : Type} (WI : layout.Wires R Vs) (vs : Vs) (sizes : List Nat) :
    Prop where
  size : ∃ n : Usize, WI.size vs = ok n ∧ n.val = min Usize.max sizes.sum
  covered : ∀ c : U64, ∃ n : Usize, WI.covered vs c = ok n ∧
    n.val = min Usize.max (coveredSum sizes c.val)
  length : ∀ (pos : Usize) (c : U64), ∃ n : Usize, WI.length vs pos c = ok n ∧
    n.val = min Usize.max (lengthSum sizes pos.val c.val)

/-- No fields. -/
theorem wires_unit : WiresSizes Tuple.Insts.Fictionet_codecLayoutWiresTuple () [] :=
  ⟨⟨_, rfl, by simp⟩, fun _ => ⟨_, rfl, by simp [coveredSum]⟩,
    fun _ _ => ⟨_, rfl, by simp [lengthSum]⟩⟩

theorem sat_add_min (a : Usize) (b : Usize) (x : Nat) (hb : b.val = min Usize.max x) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + x) := by
  rw [usize_sat_add_val, hb]
  have := a.hBounds
  have hm : a.val ≤ Usize.max := by scalar_tac
  omega

theorem shr_one (c : U64) : ∃ d : U64, c >>> 1#i32 = ok d ∧ d.val = c.val / 2 := by
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec c 1#i32 (by simp) (by simp))
  exact ⟨d, hd, by rw [hdv, Nat.shiftRight_eq_div_pow]; simp⟩

/-- A field of size `s` before fields of sizes `sizes`. -/
theorem wires_pair {W V Er P Em C R Vs : Type} (LW : layout.Layout W V Er P Em C)
    (WI : layout.Wires R Vs) (v : V) (vs : Vs) (s : Usize) (sizes : List Nat)
    (hs : LW.size v = ok s) (hR : WiresSizes WI vs sizes) :
    WiresSizes (Pair.Insts.Fictionet_codecLayoutWiresPair LW WI) (v, vs) (s.val :: sizes) := by
  refine ⟨?_, fun c => ?_, fun pos c => ?_⟩
  · obtain ⟨n, hn, hnv⟩ := hR.size
    refine ⟨core.num.Usize.saturating_add s n, by simp [Pair.Insts.Fictionet_codecLayoutWiresPair.size, hs, hn], ?_⟩
    rw [sat_add_min s n _ hnv, List.sum_cons]
  · obtain ⟨d, hd, hdv⟩ := shr_one c
    obtain ⟨n, hn, hnv⟩ := hR.covered d
    have hand : (c &&& 1#u64).val = c.val % 2 := by
      simp [UScalar.val_and, Nat.and_one_is_mod]
    by_cases h0 : c.val % 2 = 0
    · have : (c &&& 1#u64) = 0#u64 := by apply UScalar.eq_of_val_eq; rw [hand, h0]; rfl
      refine ⟨0#usize, by simp [Pair.Insts.Fictionet_codecLayoutWiresPair.covered, lift, this], ?_⟩
      simp [coveredSum, h0]
    · have : (c &&& 1#u64) ≠ 0#u64 := by
        intro h; apply h0; rw [← hand, h]; rfl
      refine ⟨core.num.Usize.saturating_add s n, by simp [Pair.Insts.Fictionet_codecLayoutWiresPair.covered, lift, this, hs, hd, hn],
        ?_⟩
      rw [sat_add_min s n _ hnv, hdv]
      simp [coveredSum, h0]
  · obtain ⟨d, hd, hdv⟩ := shr_one c
    by_cases h0 : pos.val = 0
    · have hsub : Usize.checked_sub pos 1#usize = none := by
        have := Usize.checked_sub_bv_spec pos 1#usize
        cases h : Usize.checked_sub pos 1#usize with
        | none => rfl
        | some m => rw [h] at this; simp at this; omega
      obtain ⟨n, hn, hnv⟩ := hR.covered d
      refine ⟨n, by simp [Pair.Insts.Fictionet_codecLayoutWiresPair.length, lift, hsub, hd, hn], ?_⟩
      rw [hnv, hdv, h0]
      rfl
    · obtain ⟨a, ha, hav⟩ : ∃ a : Usize, Usize.checked_sub pos 1#usize = some a ∧
          a.val = pos.val - 1 := by
        have := Usize.checked_sub_bv_spec pos 1#usize
        cases h : Usize.checked_sub pos 1#usize with
        | none => rw [h] at this; simp at this; omega
        | some m => rw [h] at this; exact ⟨m, rfl, by simp at this; omega⟩
      obtain ⟨n, hn, hnv⟩ := hR.length a d
      refine ⟨n, by simp [Pair.Insts.Fictionet_codecLayoutWiresPair.length, lift, ha, hd, hn], ?_⟩
      rw [hnv, hav, hdv]
      obtain ⟨k, hk⟩ : ∃ k, pos.val = k + 1 := ⟨pos.val - 1, by omega⟩
      rw [hk]
      rfl

#print axioms wires_pair

/-- The step of `layout!`'s emitter that fills a length field:
`narrow(Wires::length(values, place, COVERED) as u64)`. It gives `ofNat` of
the bytes the length covers when the length type holds that count, and
nothing (the emitter then refuses `Size`) when it does not. -/
theorem length_field {R Vs T : Type} (WI : layout.Wires R Vs) (vs : Vs) (sizes : List Nat)
    (hW : WiresSizes WI vs sizes) (pos : Usize) (c : U64) (NI : parse.Number T) (max : Nat)
    (ofNat : Nat → T) (hN : NumberReads NI max ofNat) :
    ∃ i : Usize, WI.length vs pos c = ok i ∧
      parse.narrow NI (UScalar.cast .U64 i) =
        ok (if min Usize.max (lengthSum sizes pos.val c.val) ≤ max then
          some (ofNat (min Usize.max (lengthSum sizes pos.val c.val))) else none) := by
  obtain ⟨i, hi, hiv⟩ := hW.length pos c
  refine ⟨i, hi, ?_⟩
  have hcast : (UScalar.cast UScalarTy.U64 i).val = i.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have := i.hBounds
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]; omega
  obtain ⟨M, hM, hMv⟩ := hN.max_eq
  simp only [parse.narrow, hM, bind_ok]
  by_cases hle : min Usize.max (lengthSum sizes pos.val c.val) ≤ max
  · have : UScalar.cast UScalarTy.U64 i ≤ M := by scalar_tac
    rw [hN.narrow (UScalar.cast UScalarTy.U64 i) (by omega)]
    simp only [this, hle, ↓reduceIte, hcast, hiv, bind_ok]
  · have : ¬ UScalar.cast UScalarTy.U64 i ≤ M := by scalar_tac
    simp only [this, hle, ↓reduceIte]

#print axioms length_field

/-! ## `Layout::size` of each field kind

A length field counts the bytes its fields write, through `Layout::size`.
For each field kind codec has, `size` is the count of bytes its emitter
writes. -/

/-- A `u8` field is one byte: what `u8_emitter` writes. -/
theorem u8_size (x : U8) :
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.size x =
      ok 1#usize ∧ (beBytes 1 x.val).length = 1 := ⟨rfl, by simp⟩

/-- An `Int<u16, E>` field is two bytes. -/
theorem int16_size {E : Type} (I : parse.Endian E) (x : U16) :
    (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError I).size x =
      ok 2#usize := rfl

/-- Scalar fields have no spans to move. -/
theorem u8_shifted (x : U8) (offset : Usize) :
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.shifted x offset =
      ok (.Ok x) := rfl

theorem int16_shifted {E : Type} (I : parse.Endian E) (x : U16) (offset : Usize) :
    (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError I).shifted x offset =
      ok (.Ok x) := rfl

/-- The empty field tuple contributes no bytes and is unchanged by a shift. -/
theorem wires_unit_size :
    Tuple.Insts.Fictionet_codecLayoutWiresTuple.size () = ok 0#usize := rfl

theorem wires_unit_shifted (offset : Usize) :
    Tuple.Insts.Fictionet_codecLayoutWiresTuple.shifted () offset = ok (.Ok ()) := rfl

/-- The size of a pair is the capped sum of its field sizes. -/
theorem wires_pair_size {W V Er P Em C R Vs : Type}
    (LW : layout.Layout W V Er P Em C) (WI : layout.Wires R Vs)
    (v : V) (vs : Vs) (a b : Usize)
    (ha : LW.size v = ok a) (hb : WI.size vs = ok b) :
    (Pair.Insts.Fictionet_codecLayoutWiresPair LW WI).size (v, vs) =
      ok (core.num.Usize.saturating_add a b) := by
  simp [Pair.Insts.Fictionet_codecLayoutWiresPair.size, ha, hb]

/-- A pair of values with unchanged spans stays unchanged. -/
theorem wires_pair_shifted {W V Er P Em C R Vs : Type}
    (LW : layout.Layout W V Er P Em C) (WI : layout.Wires R Vs)
    (v : V) (vs : Vs) (offset : Usize)
    (hv : LW.shifted v offset = ok (.Ok v))
    (hvs : WI.shifted vs offset = ok (.Ok vs)) :
    (Pair.Insts.Fictionet_codecLayoutWiresPair LW WI).shifted (v, vs) offset =
      ok (.Ok (v, vs)) := by
  simp [Pair.Insts.Fictionet_codecLayoutWiresPair.shifted, hv, hvs]

/-- A viewer supplied by the caller returns from every callback. -/
structure ViewTotal {V : Type} (VI : view.View V) : Prop where
  «open» : ∀ output nm sp, ∃ next, VI.«open» output nm sp = ok next
  field : ∀ output nm sp value, ∃ next, VI.field output nm sp value = ok next
  close : ∀ output, ∃ next, VI.close output = ok next

theorem u8_show_total {V : Type} (VI : view.View V) (h : ViewTotal VI)
    (x : U8) (nm : view.Name) (pos : Usize) (bytes : Slice U8) (output : V) :
    ∃ next,
      U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.show
        VI x nm pos bytes output = ok next := by
  obtain ⟨next, hn⟩ := h.field output nm
    { start := pos, «end» := core.num.Usize.saturating_add pos 1#usize }
    (.Number (core.convert.num.FromU128U8.from x))
  refine ⟨next, ?_⟩
  simp [U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.show,
    layout.span_at, lift, hn]

theorem int16_show_total {E V : Type} (I : parse.Endian E)
    (VI : view.View V) (h : ViewTotal VI)
    (x : U16) (nm : view.Name) (pos : Usize) (bytes : Slice U8) (output : V) :
    ∃ next,
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError I).show
        VI x nm pos bytes output = ok next := by
  obtain ⟨next, hn⟩ := h.field output nm
    { start := pos, «end» := core.num.Usize.saturating_add pos 2#usize }
    (.Number (core.convert.num.FromU128U16.from x))
  refine ⟨next, ?_⟩
  simp [layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.show,
    layout.span_at, lift, hn]

theorem field_name_total (names : Slice Str) (nth : Usize) :
    ∃ nm, layout.field_name names nth = ok nm := by
  cases h : names.val[nth.val]? with
  | none =>
    refine ⟨.Nth nth, ?_⟩
    simp [layout.field_name, core.slice.Slice.get,
      core.slice.index.Usize.get, h]
  | some nm =>
    refine ⟨.Is nm, ?_⟩
    simp [layout.field_name, core.slice.Slice.get,
      core.slice.index.Usize.get, h]

theorem wires_unit_show_total {V : Type} (VI : view.View V)
    (fields : layout.FieldPlace) (pos : Usize) (bytes : Slice U8) (output : V) :
    Tuple.Insts.Fictionet_codecLayoutWiresTuple.«show» VI () fields pos bytes output =
      ok output := rfl

/-- The place of the field after the one `fields` is at. -/
theorem field_place_next (fields : layout.FieldPlace) :
    ∃ openRest coveredRest,
      fields.opens >>> 1#i32 = ok openRest ∧ fields.covered >>> 1#i32 = ok coveredRest ∧
      layout.FieldPlace.next fields =
        ok { fields with nth := core.num.Usize.saturating_add fields.nth 1#usize,
                         opens := openRest, covered := coveredRest } := by
  obtain ⟨openRest, hopenRest, -⟩ := shr_one fields.opens
  obtain ⟨coveredRest, hcoveredRest, -⟩ := shr_one fields.covered
  exact ⟨openRest, coveredRest, hopenRest, hcoveredRest,
    by simp [layout.FieldPlace.next, lift, hopenRest, hcoveredRest]⟩

/-- A lawful field and lawful tail give a total pair viewer. -/
theorem wires_pair_show_total {W Value Er P Em C R Values V : Type}
    (LW : layout.Layout W Value Er P Em C) (WI : layout.Wires R Values)
    (VI : view.View V) (hVI : ViewTotal VI) (v : Value) (vs : Values)
    (hsize : ∃ size, LW.size v = ok size)
    (hcovered : ∀ c, ∃ size, WI.covered vs c = ok size)
    (hfield : ∀ nm pos bytes output, ∃ next,
      LW.«show» VI v nm pos bytes output = ok next)
    (htail : ∀ fields pos bytes output, ∃ next,
      WI.«show» VI vs fields pos bytes output = ok next)
    (fields : layout.FieldPlace) (pos : Usize) (bytes : Slice U8) (output : V) :
    ∃ next,
      (Pair.Insts.Fictionet_codecLayoutWiresPair LW WI).«show» VI
        (v, vs) fields pos bytes output = ok next := by
  obtain ⟨nm, hname⟩ := field_name_total fields.names fields.nth
  obtain ⟨size, hs⟩ := hsize
  obtain ⟨openRest, coveredRest, -, -, hnextPlace⟩ := field_place_next fields
  let rest : layout.FieldPlace :=
    { fields with nth := core.num.Usize.saturating_add fields.nth 1#usize,
                  opens := openRest, covered := coveredRest }
  by_cases opened : fields.opens &&& 1#u64 ≠ 0#u64
  · obtain ⟨length, hlength⟩ := hcovered coveredRest
    have hodd : fields.opens.val % 2 = 1 := by
      have nonzero : (fields.opens &&& 1#u64).val ≠ 0 := by
        intro hz
        apply opened
        apply UScalar.eq_of_val_eq
        simpa using hz
      have hbit : (fields.opens &&& 1#u64).val = fields.opens.val % 2 := by
        simp [UScalar.val_and, Nat.and_one_is_mod]
      omega
    let sp : parse.Span :=
      { start := pos, «end» := core.num.Usize.saturating_add pos size }
    obtain ⟨fieldOutput, hview⟩ := hVI.field output nm sp
      (.Number (UScalar.cast .U128 length))
    obtain ⟨next, hnext⟩ := htail rest (core.num.Usize.saturating_add pos size) bytes fieldOutput
    refine ⟨next, ?_⟩
    simp [Pair.Insts.Fictionet_codecLayoutWiresPair.show, hname, hs, lift, hnextPlace,
      hodd, hlength, layout.span_at, sp, hview]
    exact hnext
  · obtain ⟨fieldOutput, hfieldOutput⟩ := hfield nm pos bytes output
    have heven : fields.opens.val % 2 = 0 := by simpa using opened
    obtain ⟨next, hnext⟩ := htail rest (core.num.Usize.saturating_add pos size) bytes fieldOutput
    refine ⟨next, ?_⟩
    simp [Pair.Insts.Fictionet_codecLayoutWiresPair.show, hname, hs, lift, hnextPlace,
      heven, hfieldOutput]
    exact hnext

#print axioms u8_shifted
#print axioms int16_shifted
#print axioms wires_unit_size
#print axioms wires_unit_shifted
#print axioms wires_pair_size
#print axioms wires_pair_shifted
#print axioms u8_show_total
#print axioms int16_show_total
#print axioms field_name_total
#print axioms wires_unit_show_total
#print axioms field_place_next
#print axioms wires_pair_show_total

/-- An `Int<u32, E>` field is four bytes. -/
theorem int32_size {E : Type} (I : parse.Endian E) (x : U32) :
    (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError I).size x =
      ok 4#usize := rfl

/-- An `Int<u64, E>` field is eight bytes. -/
theorem int64_size {E : Type} (I : parse.Endian E) (x : U64) :
    (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError I).size x =
      ok 8#usize := rfl

/-- A `[u8; N]` field is `N` bytes: the length of what `array_emitter`
writes. -/
theorem array_size {N : Usize} (a : Array U8 N) :
    (ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut N).size a = ok N ∧
      a.val.length = N.val := ⟨rfl, a.property⟩

/-- A `bytes(P)` field is `P`'s size and then the span's length, capped at
the largest `usize`: the length of what `prefixed_emitter` writes when the
span is inside the bytes and `P` writes `s` bytes. -/
theorem prefixed_size {P V PP PE PE2 : Type} (LP : layout.Layout P V error.Flaw PP PE PE2)
    (NI : parse.Number V) (empty : V) (s : Usize) (he : LP.EMPTY = ok empty)
    (hs : LP.size empty = ok s) (span : parse.Span) :
    ∃ n : Usize,
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        LP NI).size span = ok n ∧
      n.val = min Usize.max (s.val + (wireSpan span).len) := by
  refine ⟨core.num.Usize.saturating_add s (core.num.Usize.saturating_sub span.end span.start),
    ?_, ?_⟩
  · simp [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.size,
      he, hs, parse.Span.len]
  · exact sat_add_min _ _ _ (by rw [usize_sat_sub_val]; simp [wireSpan, Wire.Span.len]; scalar_tac)

#print axioms prefixed_size

/-! ## A struct of codec's own wires

The fields of a struct `{ kind: u8, port: Int<u16, Be>, mac: [u8; 6] }`
with error `Flaw`, as `layout!` lays them out. -/

/-- The fields' emitter. -/
abbrev exampleEmits :=
  PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq (core.convert.FromSame error.Flaw)
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    (PairWPair.Insts.Fictionet_codecLayoutEmitsAEPairSeq (core.convert.FromSame error.Flaw)
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian)
      (PairWTuple.Insts.Fictionet_codecLayoutEmitsAEPairClause1_ValueTupleClause1_Emitter
        (core.convert.FromSame error.Flaw)
        (ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut 6#usize)))

/-- The fields' sizes. -/
abbrev exampleWires :=
  Pair.Insts.Fictionet_codecLayoutWiresPair
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    (Pair.Insts.Fictionet_codecLayoutWiresPair
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian)
      (Pair.Insts.Fictionet_codecLayoutWiresPair
        (ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut 6#usize)
        Tuple.Insts.Fictionet_codecLayoutWiresTuple))

/-- The struct's fields write the kind byte, the port big-endian, and the
six bytes of the MAC, in that order, and never refuse. -/
theorem example_fields_write (kind : U8) (port : U16) (mac : Array U8 6#usize)
    (bytes : Slice U8) :
    EmitsAs exampleEmits.emitEmitInst (exampleEmits.emitter (kind, (port, (mac, ()))) bytes)
      (.Ok (beBytes 1 kind.val ++ (beBytes 2 port.val ++ mac.val))) :=
  emits_cons _ id (from_same _) _ _ kind _ bytes _ _ (u8_emitter kind bytes)
    (emits_cons _ id (from_same _) _ _ port _ bytes _ _ (int16_be_emitter port bytes)
      (emits_last _ id (from_same _) _ mac bytes _ (array_emitter mac bytes)))

/-- The fields take 1, 2 and 6 bytes: a length covering the last two (place
0, `covered` bits for places 1 and 2) is 8. -/
theorem example_fields_sizes (kind : U8) (port : U16) (mac : Array U8 6#usize) :
    WiresSizes exampleWires (kind, (port, (mac, ()))) [1, 2, 6] :=
  wires_pair _ _ _ _ 1#usize _ rfl
    (wires_pair _ _ _ _ 2#usize _ rfl (wires_pair _ _ _ _ 6#usize _ rfl wires_unit))

example : lengthSum [1, 2, 6] 0 0b110 = 8 := by decide

#print axioms example_fields_write
#print axioms example_fields_sizes

end CodecMeaning
