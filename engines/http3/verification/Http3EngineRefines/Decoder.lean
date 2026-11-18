import Http3EngineRefines.Terminal

/-! # A decoder-stream instruction from the peer

Both sides of `prepare_live` for `decoder` (RFC 9204 section 4.4,
`receiveDecoder`), each plan with its successor named
(`receiveDecoder a w (decoderInstr i)`). The instruction must arrive on a
stream the reader still reads whose type is the decoder stream
(`ParserSource`); otherwise the spec has no step and `prepare_live` gives
none. On a decoder-typed stream that is not the peer's decoder stream it is
H3_FRAME_UNEXPECTED.

What this covers on the peer's decoder stream is the instruction refused or
taken as a no-op from the initial QPACK state, not the whole of RFC 9204
section 4.4. The engine's QPACK state is the initial one (`Unfilled.qpack`:
no section awaits an acknowledgment, nothing was inserted), so a Section
Acknowledgment (section 4.4.1) and an Insert Count Increment (section 4.4.3)
are H3_QPACK_DECODER_STREAM_ERROR and a Stream Cancellation (section 4.4.2)
leaves the state as it was. That is exact for today's engine, which sends no
field section and inserts nothing; the Rust `prepare_decoder` hardcodes the
same three outcomes. When the local encoder starts inserting (brief step
3d), `Unfilled.qpack` goes, `a.qpack.outstanding`, `knownReceived` and
`encoding.insertCount` are related to engine fields, and
`receive_decoder_named` is re-proved as `match applyDecoder a.qpack i`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- What `Unfilled.qpack` gives the decoder-stream step: no outstanding
section, nothing known received, nothing inserted. -/
theorem qpack_initial (h : Core c s a) :
    a.qpack.outstanding = [] ∧ a.qpack.knownReceived = 0 ∧ a.qpack.encoding.insertCount = 0 := by
  have hq := h.unfilled.qpack
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]
  · rw [hq]
  · rw [hq]

/-- `receiveDecoder` on the peer's decoder stream, from the initial QPACK
state. -/
theorem receive_decoder_named (h : Core c s a) {w : Nat} (named : a.peerDecoder = some w)
    (i : fictionet_engine_http3.DecoderInstruction) :
    Http3Engine.receiveDecoder a w (decoderInstr i) =
      match i with
      | .StreamCancel _ => a
      | _ => Http3Engine.connectionError a (error .DecoderStream) := by
  obtain ⟨hout, hkr, hic⟩ := qpack_initial h
  unfold Http3Engine.receiveDecoder
  split
  · rename_i hne; exact absurd named hne
  · cases i with
    | SectionAck x =>
      have hap : Http3Engine.applyDecoder a.qpack (decoderInstr (.SectionAck x)) = none := by
        simp [Http3Engine.applyDecoder, decoderInstr, hout]
      rw [hap]
      rfl
    | StreamCancel x =>
      have hap : Http3Engine.applyDecoder a.qpack (decoderInstr (.StreamCancel x)) = some a.qpack := by
        simp only [decoderInstr, Http3Engine.applyDecoder]
        generalize a.qpack = q at hout ⊢
        cases q
        simp_all
      rw [hap]
    | InsertCountIncrement x =>
      have hap : Http3Engine.applyDecoder a.qpack (decoderInstr (.InsertCountIncrement x)) = none := by
        simp only [decoderInstr, Http3Engine.applyDecoder, hkr, hic]
        split
        · rename_i hc; omega
        · rfl
      rw [hap]
      rfl

/-- `decoder`: an instruction on a stream that is not a decoder stream the
reader still reads has no step; on one that is not the peer's decoder stream
it closes the connection with H3_FRAME_UNEXPECTED; on the peer's decoder
stream, `receive_decoder_named`. Every plan steps to
`receiveDecoder a w (decoderInstr i)`. -/
theorem live_decoder (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (i : fictionet_engine_http3.DecoderInstruction)
    (ready : Http3Engine.InputReady c a (.decoder w.val (decoderInstr i))) :
    ∃ o, Http3.prepare_live s (.Decoder w i) = ok o ∧ Prepared c s a (.decoder w.val (decoderInstr i)) o ∧
      ∀ p, o = some p →
        PreparedTo c s a (.decoder w.val (decoderInstr i)) p
          (Http3Engine.receiveDecoder a w.val (decoderInstr i)) := by
  simp only [Http3.prepare_live, Http3.prepare_decoder]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
    cases hc with
    | decoder _ _ source =>
      obtain ⟨r, hr, _⟩ := source
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
    cases hro : rs[k.val].2.receiving_open with
    | false =>
      refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
      cases hc with
      | decoder _ _ source =>
        obtain ⟨r, hr, hro', _⟩ := source
        rw [hs] at hr; cases hr
        simp [row, hro] at hro'
    | true =>
      simp only [↓reduceIte]
      cases hkd : rs[k.val].2.kind
      case Decoder =>
        have source : Http3Engine.ParserSource a w.val .decoder :=
          ⟨_, hs, by simpa [row] using hro, by simp [row, hkd, kind]⟩
        have cstep := Http3Engine.CoreStep.decoder (c := c) a w.val (decoderInstr i) source
        simp only [fictionet_engine_http3.is_decoder, ↓reduceIte, holds_stream_spec, bind_ok]
        by_cases named : s.peer_decoder.map (·.val) = some w.val
        · have named' : a.peerDecoder = some w.val := by rw [h.peerDecoder]; exact named
          have hrd := receive_decoder_named h.toCore named' i
          rw [hrd] at cstep
          cases i with
          | StreamCancel x =>
            have pt := some_to (t := .Nothing) h closed ready cstep (Or.inl closed)
              (charge_same h.toCore rfl rfl rfl rfl) fun _ => ⟨s, rfl, rfl, h.toCore⟩
            refine ⟨some (.Nothing, s.charge), by simp [named], pt.prepared, fun p hp => ?_⟩
            simp only [Option.some.injEq] at hp
            subst hp
            rw [hrd]
            exact pt
          | SectionAck x =>
            obtain ⟨p, hp, pt⟩ := error_to h closed ready .DecoderStream cstep
            refine ⟨some p, by simp [named, hp], pt.prepared, fun q hq => ?_⟩
            simp only [Option.some.injEq] at hq
            subst hq
            rw [hrd]
            exact pt
          | InsertCountIncrement x =>
            obtain ⟨p, hp, pt⟩ := error_to h closed ready .DecoderStream cstep
            refine ⟨some p, by simp [named, hp], pt.prepared, fun q hq => ?_⟩
            simp only [Option.some.injEq] at hq
            subst hq
            rw [hrd]
            exact pt
        · have e : Http3Engine.receiveDecoder a w.val (decoderInstr i) =
              Http3Engine.connectionError a (error .FrameUnexpected) := by
            have : a.peerDecoder ≠ some w.val := by rw [h.peerDecoder]; exact named
            simp [Http3Engine.receiveDecoder, this, error]
          rw [e] at cstep
          obtain ⟨p, hp, pt⟩ := error_to h closed ready .FrameUnexpected cstep
          refine ⟨some p, by simp [named, hp], pt.prepared, fun q hq => ?_⟩
          simp only [Option.some.injEq] at hq
          subst hq
          rw [e]
          exact pt
      all_goals
        simp only [fictionet_engine_http3.is_decoder, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
        cases hc with
        | decoder _ _ source =>
          obtain ⟨r, hr, _, hkr⟩ := source
          rw [hs] at hr; cases hr
          simp [row, hkd, kind] at hkr

#print axioms live_decoder

end Http3EngineRefines
