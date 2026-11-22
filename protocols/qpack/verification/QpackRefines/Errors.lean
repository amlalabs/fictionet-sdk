module

public import QpackRefines.Top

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

theorem decoder_errors_rfc (maxCap blocked held : Usize) (L : decoder.Limits) (x : decoder.Excess)
    (hmax : maxCap.val / 32 + 1 ≤ Usize.max) (hheld : held.val < Usize.max)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) :
    ∃ (R : decoder.Decoder → Qpack.DecoderState → Prop) (F : decoder.Lines → Prop),
      (∃ d, decoder.Decoder.new maxCap blocked held L x = ok (some d) ∧
        R d (Qpack.DecoderState.initial maxCap.val blocked.val)) ∧
      (∀ budget, ∃ out, decoder.Lines.with_budget budget = ok out ∧ F out) ∧
      (∀ d st, R d st → ∀ bytes : Slice U8, 2 * bytes.val.length ≤ Usize.max →
        st.table.insertCount + bytes.val.length < 2 ^ 62 →
        ∃ r d', decoder.Decoder.encoder_stream d bytes = ok (r, d') ∧
          ∀ n, r = .Ok n → ∃ st', R d' st') ∧
      (∀ d st, R d st → ∀ (stream : U64) (sec : Slice U8), 2 * sec.val.length ≤ Usize.max →
        ∀ out, F out →
        ∃ o d' out', decoder.Decoder.decode_section d stream sec out = ok (o, d', out') ∧ F out' ∧
          (∃ st', R d' st') ∧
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
      (∀ d st, R d st → ∀ stream : U64, ∃ d', decoder.Decoder.abandon d stream = ok d' ∧
        ∃ st', R d' st') := by
  obtain ⟨R, F, hinit, hbud, henc, hdec, hab⟩ := decoder_rfc maxCap blocked held L x hmax hheld hL
  refine ⟨R, F, hinit, fun b => ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, h1, h2, -⟩ := hbud b
    exact ⟨o, h1, h2⟩
  · intro d st hR bytes hb hc
    obtain ⟨r, d', he, hm⟩ := henc d st hR bytes hb hc
    refine ⟨r, d', he, fun n hn => ?_⟩
    subst hn
    obtain ⟨t, -, -, hR'⟩ := hm
    exact ⟨_, hR'⟩
  · intro d st hR stream sec hb out hF
    obtain ⟨o, d', out', hd, hF', -, hm⟩ := hdec d st hR stream sec hb out hF
    refine ⟨o, d', out', hd, hF', ?_, ?_⟩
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
