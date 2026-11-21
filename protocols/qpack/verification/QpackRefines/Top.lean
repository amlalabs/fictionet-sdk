module

public import QpackRefines.Law

@[expose] public section

set_option autoImplicit false

/-! # The top theorem, stated against the RFC spec alone

`decoder_rfc` names only translated functions and the definitions of the
QPACK RFC spec (`QpackProtoSpec`, `QpackDecodeSpec`; RFC 9204). It is a
simulation: some relation `R` between translated decoders and the spec's
decoder states holds of the decoder `Decoder::new` makes and
`DecoderState.initial`, and from any related pair the encoder stream is
`processEncoderStream`, a field section is `decodeSection` (its lines read
out of the arena in order, the state after it `afterSection`), and
abandoning a stream is `onAbandon`, each leaving a related pair. The only
other section outcomes are the decoder's resource refusals: `TooLarge`
only when every decoding of the section has lines over the arena's budget,
`Full` only for a section the spec holds as blocked when the decoder's
held storage is full. The spec's limits and policy for the decoder's, the
octets, and the lines read out of the arena are written in the statement. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack
open PrefixIntRefines (oct)

namespace QpackRefines

/-- `Lines::with_budget` gives an arena with the storage its budget names. -/
theorem lines_with_budget (budget : Usize) :
    ∃ o, decoder.Lines.with_budget budget = ok o ∧ Storage o ∧ o.budget = budget := by
  unfold decoder.Lines.with_budget
  obtain ⟨v, hv, hvv, hvl⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 budget rfl)
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec budget (y := decoder.OVERHEAD)
    (by rw [overhead_val]; decide))
  obtain ⟨w, hw, hwv, hwl⟩ := ok_of_spec (alloc.vec.from_elem_spec
    decoder.Line.Insts.CoreCloneClone
    { start := 0#usize, «name» := 0#usize, value := 0#usize, never := false } q rfl)
  simp only [hv, hq, hw, bind_ok]
  refine ⟨_, rfl, ⟨hvl, ?_⟩, rfl⟩
  show w.length = budget.val / 32
  simp [hwl, hqv, overhead_val]

/-- The lines an arena holds, read out of its rows and octets. -/
theorem lines_readout (o : decoder.Lines) (ls : List Qpack.FieldLine) (h : LinesHolds o ls) :
    (o.rows.val.take o.count.val).map (fun row =>
      (⟨((o.octets.val.drop row.start.val).take row.name.val).map (fun b => UInt8.ofNat b.val),
        ((o.octets.val.drop (row.start.val + row.name.val)).take row.value.val).map
          (fun b => UInt8.ofNat b.val), row.never⟩ : Qpack.FieldLine)) = ls := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_take, h.count]
  by_cases hi : i < ls.length
  · simp only [hi, ↓reduceIte]
    obtain ⟨row, hrow, -, hn, hv, hnever, hoct⟩ := h.rows i ls[i] (List.getElem?_eq_getElem hi)
    rw [hrow, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.some.injEq]
    have e1 : ((o.octets.val.drop row.start.val).take row.name.val).map oct = ls[i].name := by
      have h1 := congrArg (List.take row.name.val) hoct
      simp only [octs, ← List.map_take, List.take_take] at h1
      rw [Nat.min_eq_left (by omega), hn] at h1
      rw [hn, h1]; simp
    have e2 : ((o.octets.val.drop (row.start.val + row.name.val)).take row.value.val).map oct =
        ls[i].value := by
      have h1 := congrArg (List.drop row.name.val) hoct
      simp only [octs, ← List.map_drop] at h1
      rw [hn] at h1
      have h2 : ((o.octets.val.drop row.start.val).take (ls[i].name.length + row.value.val)).drop
          ls[i].name.length = (o.octets.val.drop (row.start.val + ls[i].name.length)).take
          row.value.val := by
        rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
      rw [h2] at h1
      rw [hn, h1]; simp
    change (⟨((o.octets.val.drop row.start.val).take row.name.val).map oct,
      ((o.octets.val.drop (row.start.val + row.name.val)).take row.value.val).map oct,
      row.never⟩ : Qpack.FieldLine) = ls[i]
    rw [e1, e2, hnever]
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem policyOf_eq (x : decoder.Excess) : policyOf x = ⟨decoder.Excess.rec false true x⟩ := by
  cases x <;> rfl

theorem scopeError_eq (s : decoder.Scope) :
    scopeError s = decoder.Scope.rec Qpack.dfConnection ⟨.decompressionFailed, .stream⟩
      Qpack.dfEither s := by
  cases s <;> rfl

theorem abandon_limits (d d' : decoder.Decoder) (h : HeldOk d) (stream : U64)
    (ha : decoder.Decoder.abandon d stream = ok d') : d'.limits = d.limits ∧ d'.excess = d.excess := by
  obtain ⟨d2, h2, -, -, -, hsame⟩ := abandon_spec d h stream
  rw [ha, ok.injEq] at h2
  subst h2
  have h1 := congrArg decoder.Decoder.limits hsame
  have h2 := congrArg decoder.Decoder.excess hsame
  exact ⟨h1, h2⟩

/-- `TooLarge`: a decoding of the section, if any, has lines over the budget. -/
theorem tooLarge_over (lim : Qpack.Limits) (pol : Qpack.DecoderPolicy) (st : Qpack.DecoderState)
    (sid : Nat) (bytes : Qpack.Bytes) (budget : Nat) (ric base here : Nat)
    (hsec : Qpack.decodeSection lim pol st sid bytes =
      Qpack.decodeBody lim pol st.table ric base (bytes.drop here) (Qpack.isRequestStream sid))
    (hx : Exceeds lim st.table ric base budget (bytes.drop here)) :
    ∀ r ls, Qpack.decodeSection lim pol st sid bytes = .decoded r ls → budget < linesSize ls := by
  intro r ls h
  rw [hsec] at h
  unfold Qpack.decodeBody at h
  split at h
  · cases h
  · rename_i lines need hl
    split at h
    · cases h
    · simp only [Qpack.SectionOutcome.decoded.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact exceeds_size hl hx

/-- RFC 9204 on the translated decoder, from `Decoder::new` on: the encoder
stream, field sections and abandoned streams as the spec says (see the
module comment). -/
theorem decoder_rfc (maxCap blocked held : Usize) (L : decoder.Limits) (x : decoder.Excess)
    (hmax : maxCap.val / 32 + 1 ≤ Usize.max) (hheld : held.val < Usize.max)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) :
    ∃ (R : decoder.Decoder → Qpack.DecoderState → Prop) (F : decoder.Lines → Prop),
      (∃ d, decoder.Decoder.new maxCap blocked held L x = ok (some d) ∧
        R d (Qpack.DecoderState.initial maxCap.val blocked.val)) ∧
      (∀ budget, ∃ out, decoder.Lines.with_budget budget = ok out ∧ F out ∧ out.budget = budget) ∧
      (∀ d st, R d st → ∀ bytes : Slice U8, 2 * bytes.val.length ≤ Usize.max →
        st.table.insertCount + bytes.val.length < 2 ^ 62 →
        ∃ r d', decoder.Decoder.encoder_stream d bytes = ok (r, d') ∧
          match r with
          | .Ok n => ∃ t applied, Qpack.processEncoderStream
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                st.maxTableCapacity st.table (bytes.val.map fun b => UInt8.ofNat b.val) =
                .ok t applied ((bytes.val.drop n.val).map fun b => UInt8.ofNat b.val) ∧
              R d' { st with table := t }
          | .Err _ => Qpack.processEncoderStream
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                st.maxTableCapacity st.table (bytes.val.map fun b => UInt8.ofNat b.val) =
                .error Qpack.encoderStreamError) ∧
      (∀ d st, R d st → ∀ (stream : U64) (sec : Slice U8), 2 * sec.val.length ≤ Usize.max →
        ∀ out, F out →
        ∃ o d' out', decoder.Decoder.decode_section d stream sec out = ok (o, d', out') ∧ F out' ∧
          out'.budget = out.budget ∧
          match o with
          | .Blocked ric base here =>
              Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) =
                .blocked ⟨stream.val, ric.val, base.val,
                  (sec.val.map fun b => UInt8.ofNat b.val).drop here.val⟩ ∧
              R d' (st.afterSection stream.val (.blocked ⟨stream.val, ric.val, base.val,
                (sec.val.map fun b => UInt8.ofNat b.val).drop here.val⟩))
          | .Decoded ric =>
              Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) =
                .decoded ric.val ((out'.rows.val.take out'.count.val).map (fun row =>
                  (⟨((out'.octets.val.drop row.start.val).take row.name.val).map
                      (fun b => UInt8.ofNat b.val),
                    ((out'.octets.val.drop (row.start.val + row.name.val)).take row.value.val).map
                      (fun b => UInt8.ofNat b.val), row.never⟩ : Qpack.FieldLine))) ∧
              R d' (st.afterSection stream.val (.decoded ric.val
                ((out'.rows.val.take out'.count.val).map (fun row =>
                  (⟨((out'.octets.val.drop row.start.val).take row.name.val).map
                      (fun b => UInt8.ofNat b.val),
                    ((out'.octets.val.drop (row.start.val + row.name.val)).take row.value.val).map
                      (fun b => UInt8.ofNat b.val), row.never⟩ : Qpack.FieldLine)))))
          | .Failed s =>
              Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) =
                .error (decoder.Scope.rec Qpack.dfConnection ⟨.decompressionFailed, .stream⟩
                  Qpack.dfEither s) ∧
              R d' st
          | .TooLarge =>
              (∀ r ls, Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) = .decoded r ls →
                out.budget.val < (ls.map fun l => l.name.length + l.value.length + 32).sum) ∧
              R d' st
          | .Full =>
              (∃ b, Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) = .blocked b) ∧
              st.blocked.length = d.held.length ∧ R d' st) ∧
      (∀ d st, R d st → ∀ stream : U64, ∃ d', decoder.Decoder.abandon d stream = ok d' ∧
        R d' (st.onAbandon stream.val)) := by
  refine ⟨fun d st => DecoderHolds d st ∧ d.limits = L ∧ d.excess = x, Storage, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hm⟩ := new_spec maxCap blocked held L x hmax hheld
    cases r with
    | none => exact absurd hL hm
    | some d =>
      obtain ⟨hl, hx, -, hd⟩ := hm
      exact ⟨d, hr, hd, hl, hx⟩
  · intro budget
    obtain ⟨o, ho, hs, hb⟩ := lines_with_budget budget
    exact ⟨o, ho, hs, hb⟩
  · rintro d st ⟨hd, hl, hx⟩ bytes hb hcount
    obtain ⟨r, d', he, hl', hx', hres⟩ := encoder_stream_spec d st hd bytes hb hcount
    refine ⟨r, d', he, ?_⟩
    simp only [limsOf, hl] at hres
    rcases r with n | e
    · obtain ⟨t, applied, hp, hd'⟩ := hres
      exact ⟨t, applied, hp, hd', hl'.trans hl, hx'.trans hx⟩
    · exact hres
  · rintro d st ⟨hd, hl, hx⟩ stream sec hb out hs
    obtain ⟨o, d', out', hdec, ⟨hl', hx'⟩, hbud, ls, hls, hout, hstate⟩ :=
      decode_section_spec d st hd stream sec out hb hs
    refine ⟨o, d', out', hdec, hls.storage, hbud, ?_⟩
    have hread := lines_readout out' ls hls
    simp only [limsOf] at hout
    rw [hl, hx, policyOf_eq] at hout
    have hR : DecoderHolds d' st → (DecoderHolds d' st ∧ d'.limits = L ∧ d'.excess = x) :=
      fun h => ⟨h, hl'.trans hl, hx'.trans hx⟩
    rcases o with ⟨ric, base, here⟩ | ric | s | _ | _
    · refine ⟨hout, ?_, hl'.trans hl, hx'.trans hx⟩
      exact hstate
    · rw [hread]
      exact ⟨hout.1, hstate, hl'.trans hl, hx'.trans hx⟩
    · refine ⟨?_, hstate, hl'.trans hl, hx'.trans hx⟩
      rw [← scopeError_eq]
      exact hout
    · obtain ⟨ric, base, here, hsec, hxs, -⟩ := hout
      simp only [SectionState, specOutcome] at hstate
      subst hstate
      exact ⟨fun r ls' h =>
          tooLarge_over _ _ st stream.val _ out.budget.val ric base here hsec hxs r ls' h,
        hd, hl, hx⟩
    · obtain ⟨hblk, hfull⟩ := hout
      simp only [SectionState, specOutcome] at hstate
      subst hstate
      exact ⟨hblk, hfull, hd, hl, hx⟩
  · rintro d st ⟨hd, hl, hx⟩ stream
    obtain ⟨d', ha, hd'⟩ := abandon_holds d st hd stream
    obtain ⟨hl', hx'⟩ := abandon_limits d d' hd.held stream ha
    exact ⟨d', ha, hd', hl'.trans hl, hx'.trans hx⟩

end QpackRefines
