module

public import QpackProofs.Lemmas.Top

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The errors a field section's failure allows

`decoder_errors_rfc`: from every decoder state reachable from
`Decoder::new` by the encoder stream, field sections and abandoned
streams, a field section the decoder fails with a scope gives an error the
RFC allows for that section (`Qpack.QpackError.allows`, RFC 9204 Sections 6
and 7.4, RFC 9114 Section 8): QPACK_DECOMPRESSION_FAILED, as a connection
error where the decoder reports `Connection`, and as a stream or a
connection error otherwise. The reachable states are given as a relation
`R` closed under every step, from `decoder_rfc`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]
set_option linter.unusedSectionVars false

theorem decoder_errors_rfc {O R S H LO LL : Type}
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
        ∃ out, decoder.Lines.new rLO mLO rLL mLL lines rows = ok (some out) ∧ F out) ∧
      (∀ d st, Rel d st → ∀ bytes : Slice U8, 2 * bytes.val.length ≤ Usize.max →
        st.table.insertCount + bytes.val.length < 2 ^ 62 →
        ∃ r d', decoder.Decoder.encoder_stream rO mO rR mR rS mS rH mH d bytes = ok (r, d') ∧
          ∀ n, r = .Ok n → ∃ st', Rel d' st') ∧
      (∀ d st, Rel d st → ∀ (stream : U64) (sec : Slice U8), 2 * sec.val.length ≤ Usize.max →
        ∀ out, F out →
        ∃ o d' out', decoder.Decoder.decode_section rO mO rR mR rS mS rH mH rLO mLO rLL mLL d stream
          sec out = ok (o, d', out') ∧ F out' ∧
          (∃ st', Rel d' st') ∧
          ∀ s, o = .Failed s → ∀ actual : Qpack.QpackError,
            actual.code = .decompressionFailed → actual.scope ≠ .either →
            (s = .Connection → actual.scope = .connection) →
            ∃ expected, Qpack.decodeSection
                { maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 L.octets_max.val,
                  maxStringLength := L.string_max.val, value_floor := fun _ => Nat.le_refl _,
                  octets_floor := fun _ => Nat.le_max_left _ _ }
                ⟨decoder.Excess.rec false true x⟩ st stream.val
                (sec.val.map fun b => UInt8.ofNat b.val) = .error expected ∧
              expected.allows actual) ∧
      (∀ d st, Rel d st → ∀ stream : U64, ∃ d',
        decoder.Decoder.abandon rO mO rR mR rS mS rH mH d stream = ok d' ∧
        ∃ st', Rel d' st') := by
  obtain ⟨Rel, F, hrest⟩ := decoder_rfc rO mO vO hrO hmO rR mR vR hrR hmR
    rS mS vS hrS hmS rH mH vH hrH hmH rLO mLO vLO hrLO hmLO rLL mLL vLL hrLL hmLL octets ring
    scratch held blocked L x hring hscratch hheld hL
  have hinit := hrest.1
  have hbud := hrest.2.1
  have htail := hrest.2.2
  have henc := htail.1
  have hdec := htail.2.1
  have hab := htail.2.2
  exists Rel, F
  refine ⟨hinit, fun lines rows hrows => ?_, ?_, ?_⟩
  · obtain ⟨o, h1, h2, -⟩ := hbud lines rows hrows
    exact ⟨o, h1, h2⟩
  · intro d st hR bytes hb hc
    obtain ⟨r, d', he, hm⟩ := henc d st hR bytes hb hc
    refine ⟨r, d', he, fun n hn => ?_⟩
    subst hn
    obtain ⟨t, -, -, hR'⟩ := hm
    exact ⟨_, hR'⟩
  · refine ⟨?_, ?_⟩
    · intro d st hR stream sec hb out hF
      obtain ⟨o, d', out', hrest⟩ := hdec d st hR stream sec hb out hF
      have hd := hrest.1
      have hF' := hrest.2.1
      have hm := hrest.2.2.2
      exists o, d', out'
      refine ⟨hd, hF', ?_, ?_⟩
      · rcases o with ⟨ric, base, here⟩ | ric | s | _ | _
        · exact ⟨_, hm.2⟩
        · exact ⟨_, hm.2⟩
        · exact ⟨_, hm.2⟩
        · exact ⟨_, hm.2⟩
        · exact ⟨_, hm.2.2⟩
      · intro s hs actual hcode hne hconn
        rcases o with ⟨ric, base, here⟩ | ric | s' | _ | _
        · cases hs
        · cases hs
        · cases hs
          refine ⟨_, hm.1, ?_⟩
          obtain ⟨code, scope⟩ := actual
          simp only at hcode hne hconn
          subst hcode
          cases s <;> cases scope <;>
            simp_all [Qpack.QpackError.allows, Qpack.dfConnection, Qpack.dfEither]
        · cases hs
        · cases hs
    · intro d st hR stream
      obtain ⟨d', ha, hR'⟩ := hab d st hR stream
      exact ⟨d', ha, _, hR'⟩

#print axioms decoder_errors_rfc

end QpackRefines
