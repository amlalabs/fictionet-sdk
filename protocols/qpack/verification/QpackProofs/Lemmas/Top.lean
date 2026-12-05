module

public import QpackProofs.Lemmas.Law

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
abandoning a stream is `onAbandon`, each leaving a related pair. The
decoder's table octets and rows, its scratch entry, its held rows and the
lines' octets and rows are any memory the caller provides whose `AsRef` and
`AsMut` show and store one slice (as arrays do), of the lengths `layout` and
`lines_layout` give. The only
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

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]
set_option linter.unusedSectionVars false

/-- `Lines::new` on octets and rows of the length `lines_layout` gives for
them: an arena whose budget is the octets' length. -/
theorem lines_new_spec (octets : LO) (rows : LL)
    (hrows : (ll.view rows).length = (lo.view octets).length / 32) :
    ∃ o, decoder.Lines.new lo.r lo.m ll.r ll.m octets rows = ok (some o) ∧ Storage o ∧
      o.budget.val = (lo.view octets).length := by
  unfold decoder.Lines.new decoder.lines_layout
  simp only [lo.as_ref, ll.as_ref, bind_ok]
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (Slice.len (lo.view octets))
    (y := decoder.OVERHEAD) (by rw [overhead_val]; decide))
  simp only [hq, bind_ok]
  have hsame : ¬ (Slice.len (ll.view rows) != q) = true := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hrows, hqv, Slice.len_val, overhead_val]
  simp only [hsame, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ⟨?_, ?_⟩, Slice.len_val _⟩
  · show (lo.view octets).length = (Slice.len (lo.view octets)).val
    rw [Slice.len_val]
  · show (ll.view rows).length = (Slice.len (lo.view octets)).val / 32
    rw [Slice.len_val, hrows]

/-- The lines an arena holds, read out of its rows and octets. -/
theorem lines_readout (o : decoder.Lines LO LL) (ls : List Qpack.FieldLine) (h : LinesHolds o ls) :
    ((ll.view o.rows).val.take o.count.val).map (fun row =>
      (⟨(((lo.view o.octets).val.drop row.start.val).take row.name.val).map (fun b => UInt8.ofNat b.val),
        (((lo.view o.octets).val.drop (row.start.val + row.name.val)).take row.value.val).map
          (fun b => UInt8.ofNat b.val), row.never⟩ : Qpack.FieldLine)) = ls := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_take, h.count]
  by_cases hi : i < ls.length
  · simp only [hi, ↓reduceIte]
    obtain ⟨row, hrow, -, hn, hv, hnever, hoct⟩ := h.rows i ls[i] (List.getElem?_eq_getElem hi)
    rw [hrow, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.some.injEq]
    have e1 : (((lo.view o.octets).val.drop row.start.val).take row.name.val).map oct = ls[i].name := by
      have h1 := congrArg (List.take row.name.val) hoct
      simp only [octs, ← List.map_take, List.take_take] at h1
      rw [Nat.min_eq_left (by omega), hn] at h1
      rw [hn, h1]; simp
    have e2 : (((lo.view o.octets).val.drop (row.start.val + row.name.val)).take row.value.val).map oct =
        ls[i].value := by
      have h1 := congrArg (List.drop row.name.val) hoct
      simp only [octs, ← List.map_drop] at h1
      rw [hn] at h1
      have h2 : (((lo.view o.octets).val.drop row.start.val).take (ls[i].name.length + row.value.val)).drop
          ls[i].name.length = ((lo.view o.octets).val.drop (row.start.val + ls[i].name.length)).take
          row.value.val := by
        rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
      rw [h2] at h1
      rw [hn, h1]; simp
    change (⟨(((lo.view o.octets).val.drop row.start.val).take row.name.val).map oct,
      (((lo.view o.octets).val.drop (row.start.val + row.name.val)).take row.value.val).map oct,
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

theorem abandon_limits (d d' : decoder.Decoder O R S H) (h : HeldOk d) (stream : U64)
    (ha : decoder.Decoder.abandon so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream = ok d') : d'.limits = d.limits ∧ d'.excess = d.excess := by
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
theorem decoder_rfc {O R S H LO LL : Type}
    (rO : core.convert.AsRef O (Slice U8)) (mO : core.convert.AsMut O (Slice U8))
    (vO : O → Slice U8) (hrO : ∀ s, rO.as_ref s = ok (vO s))
    (hmO : ∀ s, ∃ back, mO.as_mut s = ok (vO s, back) ∧
      ∀ y : Slice U8, y.length = (vO s).length → vO (back y) = y)
    (rR : core.convert.AsRef R (Slice fictionet_proto_hpack.table.Row))
    (mR : core.convert.AsMut R (Slice fictionet_proto_hpack.table.Row))
    (vR : R → Slice fictionet_proto_hpack.table.Row) (hrR : ∀ s, rR.as_ref s = ok (vR s))
    (hmR : ∀ s, ∃ back, mR.as_mut s = ok (vR s, back) ∧
      ∀ y : Slice fictionet_proto_hpack.table.Row, y.length = (vR s).length → vR (back y) = y)
    (rS : core.convert.AsRef S (Slice U8)) (mS : core.convert.AsMut S (Slice U8))
    (vS : S → Slice U8) (hrS : ∀ s, rS.as_ref s = ok (vS s))
    (hmS : ∀ s, ∃ back, mS.as_mut s = ok (vS s, back) ∧
      ∀ y : Slice U8, y.length = (vS s).length → vS (back y) = y)
    (rH : core.convert.AsRef H (Slice decoder.Held)) (mH : core.convert.AsMut H (Slice decoder.Held))
    (vH : H → Slice decoder.Held) (hrH : ∀ s, rH.as_ref s = ok (vH s))
    (hmH : ∀ s, ∃ back, mH.as_mut s = ok (vH s, back) ∧
      ∀ y : Slice decoder.Held, y.length = (vH s).length → vH (back y) = y)
    (rLO : core.convert.AsRef LO (Slice U8)) (mLO : core.convert.AsMut LO (Slice U8))
    (vLO : LO → Slice U8) (hrLO : ∀ s, rLO.as_ref s = ok (vLO s))
    (hmLO : ∀ s, ∃ back, mLO.as_mut s = ok (vLO s, back) ∧
      ∀ y : Slice U8, y.length = (vLO s).length → vLO (back y) = y)
    (rLL : core.convert.AsRef LL (Slice decoder.Line)) (mLL : core.convert.AsMut LL (Slice decoder.Line))
    (vLL : LL → Slice decoder.Line) (hrLL : ∀ s, rLL.as_ref s = ok (vLL s))
    (hmLL : ∀ s, ∃ back, mLL.as_mut s = ok (vLL s, back) ∧
      ∀ y : Slice decoder.Line, y.length = (vLL s).length → vLL (back y) = y)
    (octets : O) (ring : R) (scratch : S) (held : H) (blocked : Usize) (L : decoder.Limits)
    (x : decoder.Excess)
    (hring : (vR ring).length = (vO octets).length / 32 + 1)
    (hscratch : (vS scratch).length = (vO octets).length)
    (hheld : (vH held).length < Usize.max)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) :
    ∃ (Rel : decoder.Decoder O R S H → Qpack.DecoderState → Prop) (F : decoder.Lines LO LL → Prop),
      (∃ d, decoder.Decoder.new rO mO rR mR rS mS rH mH octets ring scratch held blocked L x =
          ok (some d) ∧
        Rel d (Qpack.DecoderState.initial (vO octets).length blocked.val)) ∧
      (∀ (lines : LO) (rows : LL), (vLL rows).length = (vLO lines).length / 32 →
        ∃ out, decoder.Lines.new rLO mLO rLL mLL lines rows = ok (some out) ∧ F out ∧
          out.budget.val = (vLO lines).length) ∧
      (∀ d st, Rel d st → ∀ bytes : Slice U8, 2 * bytes.val.length ≤ Usize.max →
        st.table.insertCount + bytes.val.length < 2 ^ 62 →
        ∃ r d', decoder.Decoder.encoder_stream rO mO rR mR rS mS rH mH d bytes = ok (r, d') ∧
          match r with
          | .Ok n => ∃ t applied, Qpack.processEncoderStream
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                st.maxTableCapacity st.table (bytes.val.map fun b => UInt8.ofNat b.val) =
                .ok t applied ((bytes.val.drop n.val).map fun b => UInt8.ofNat b.val) ∧
              Rel d' { st with table := t }
          | .Err _ => Qpack.processEncoderStream
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                st.maxTableCapacity st.table (bytes.val.map fun b => UInt8.ofNat b.val) =
                .error Qpack.encoderStreamError) ∧
      (∀ d st, Rel d st → ∀ (stream : U64) (sec : Slice U8), 2 * sec.val.length ≤ Usize.max →
        ∀ out, F out →
        ∃ o d' out', decoder.Decoder.decode_section rO mO rR mR rS mS rH mH rLO mLO rLL mLL d stream
          sec out = ok (o, d', out') ∧ F out' ∧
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
              Rel d' (st.afterSection stream.val (.blocked ⟨stream.val, ric.val, base.val,
                (sec.val.map fun b => UInt8.ofNat b.val).drop here.val⟩))
          | .Decoded ric =>
              Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) =
                .decoded ric.val (((vLL out'.rows).val.take out'.count.val).map (fun row =>
                  (⟨(((vLO out'.octets).val.drop row.start.val).take row.name.val).map
                      (fun b => UInt8.ofNat b.val),
                    (((vLO out'.octets).val.drop (row.start.val + row.name.val)).take row.value.val).map
                      (fun b => UInt8.ofNat b.val), row.never⟩ : Qpack.FieldLine))) ∧
              Rel d' (st.afterSection stream.val (.decoded ric.val
                (((vLL out'.rows).val.take out'.count.val).map (fun row =>
                  (⟨(((vLO out'.octets).val.drop row.start.val).take row.name.val).map
                      (fun b => UInt8.ofNat b.val),
                    (((vLO out'.octets).val.drop (row.start.val + row.name.val)).take row.value.val).map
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
              Rel d' st
          | .TooLarge =>
              (∀ r ls, Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) = .decoded r ls →
                out.budget.val < (ls.map fun l => l.name.length + l.value.length + 32).sum) ∧
              Rel d' st
          | .Full =>
              (∃ b, Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) = .blocked b) ∧
              st.blocked.length = (vH d.held).length ∧ Rel d' st) ∧
      (∀ d st, Rel d st → ∀ stream : U64, ∃ d',
        decoder.Decoder.abandon rO mO rR mR rS mS rH mH d stream = ok d' ∧
        Rel d' (st.onAbandon stream.val)) := by
  let so : HpackRefines.Store O U8 := ⟨rO, mO, vO, hrO, hmO⟩
  let sr : HpackRefines.Store R fictionet_proto_hpack.table.Row := ⟨rR, mR, vR, hrR, hmR⟩
  let ss : HpackRefines.Store S U8 := ⟨rS, mS, vS, hrS, hmS⟩
  let sh : HpackRefines.Store H decoder.Held := ⟨rH, mH, vH, hrH, hmH⟩
  let lo : HpackRefines.Store LO U8 := ⟨rLO, mLO, vLO, hrLO, hmLO⟩
  let ll : HpackRefines.Store LL decoder.Line := ⟨rLL, mLL, vLL, hrLL, hmLL⟩
  refine ⟨fun d st => DecoderHolds d st ∧ d.limits = L ∧ d.excess = x, Storage, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hm⟩ := new_spec octets ring scratch held blocked L x hring hscratch hheld
    cases r with
    | none => exact absurd hL hm
    | some d =>
      obtain ⟨hl, hx, -, hd⟩ := hm
      exact ⟨d, hr, hd, hl, hx⟩
  · intro lines rows hrows
    obtain ⟨o, ho, hs, hb⟩ := lines_new_spec lines rows hrows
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
    · erw [hread]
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
