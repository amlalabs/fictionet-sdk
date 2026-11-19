import Http2EngineSendFields
import Http2EngineLocal

/-! # Local HEADERS (`sendHeaders`), toward `send_headers_steps`

The translated `send::Http2::send_headers` against the spec's
`admitted`/`advance` on `.sendHeaders id last (fieldsOf octets lengths)`.

Here: the call's first test, before it reads the stream table or writes
classifier scratch. It refuses exactly when the list's `fieldBytes` is past
the output budget (`localReady`'s `fieldsFit`), or the connection has
failed or its transport is closed (`Advance` sends nothing then). In those
cases the engine state is unchanged and no option set admits the input.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineArena Http2EngineStarts Http2EngineSendFields
open Http2EngineLocal
open Http2Spec Http2Spec.Interface

namespace Http2EngineSend

variable {B : Type} {x : Conn B} {a : Interface.State}

/-- A failed connection, or one whose transport is closed, sends no HEADERS:
`localReady` is false under every option set. -/
theorem dead_ready (o : Options) (s : Interface.State) (id : Nat) (last : Bool) (fs : List Field)
    (hd : s.engine.failure.isSome = true ∨ s.engine.transportClosed = true) :
    localReady o s (.sendHeaders id last fs) = false := by
  rcases hd with hf | ht
  · simp [localReady, baseAdvance, Advance, hf, enqueue]
  · by_cases hf : s.engine.failure.isSome = true
    · simp [localReady, baseAdvance, Advance, hf, enqueue]
    · simp [localReady, baseAdvance, Advance, hf, ht, enqueue]

/-- A list past the output budget is not ready under any option set. -/
theorem over_ready (o : Options) (s : Interface.State) (id : Nat) (last : Bool) (fs : List Field)
    (hb : s.outputByteLimit < fieldBytes fs) :
    localReady o s (.sendHeaders id last fs) = false := by
  simp [localReady, Nat.not_le.mpr hb]

theorem u64_cast_usize (v : Usize) : (UScalar.cast .U64 v).val = v.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have := v.hBounds
  rcases System.Platform.numBits_eq with e | e <;>
    simp_all [UScalarTy.numBits]
  all_goals omega

/-- The first test of `send_headers`: its count and octet budget, then the
failure and the transport. Refused, it changes nothing, and the spec
refuses too, under every option set. -/
theorem early_refused (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32) (last : Bool)
    (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hout : a.outputByteLimit < fieldBytes (Http2EngineClassify.fieldsOf o l) ∨
      a.engine.failure.isSome = true ∨ a.engine.transportClosed = true) :
    fictionet_engine_http2.send.Http2.send_headers x id last o l = ok (false, x) ∧
      ∀ opt, admitted opt a (input (.SendHeaders id last o l)) = false := by
  have hfb := fieldBytes_fieldsOf_input o l
  have hlim := h.outputByteLimit
  have hroom := h.outputBytesRoom
  refine ⟨?_, fun opt => ?_⟩
  · unfold fictionet_engine_http2.send.Http2.send_headers
    have hcount : (UScalar.cast .U64 (Slice.len l)).val = l.val.length := by
      rw [u64_cast_usize]; simp
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec x.limits.output_bytes (y := 32#u64) (by simp)
    have hq32 : q.val = x.limits.output_bytes.val / 32 := by rw [hqv]; rfl
    simp only [lift, hq, bind_ok]
    by_cases hc : q < UScalar.cast .U64 (Slice.len l)
    · simp [hc]
    · have hcv := (UScalar.lt_equiv q _).not.mp hc
      rw [hcount, hq32] at hcv
      obtain ⟨e, he, hev⟩ := end_spec o l
      have hev64 : (UScalar.cast .U64 e).val = e.val := u64_cast_usize e
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := 32#u64)
        (y := UScalar.cast .U64 (Slice.len l)) (by
          rw [hcount]; simp [U64.max, U64.numBits]; omega))
      have hm32 : m.val = 32 * l.val.length := by rw [hmv, hcount]; rfl
      obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := x.limits.output_bytes) (y := m)
        (by rw [hm32]; omega))
      have hbad : (decide (rm < UScalar.cast .U64 e) || core.option.Option.is_some x.failure ||
          x.transport_closed) = true := by
        rcases hout with hout | hout | hout
        · have : rm < UScalar.cast .U64 e := (UScalar.lt_equiv _ _).mpr (by
            rw [hrmv.1, hm32, hev64, hev]; omega)
          simp [this]
        · have := failure_none bytes h
          cases e : x.failure <;> simp_all [core.option.Option.is_some]
        · rw [h.transportClosed] at hout; simp [hout]
      simp only [hc, ↓reduceIte, he, bind_ok, hm, hrm]
      simp only [hbad, ↓reduceIte]
  · have hr : localReady opt a (input (.SendHeaders id last o l)) = false := by
      rcases hout with hout | hout
      · exact over_ready opt a _ _ _ hout
      · exact dead_ready opt a _ _ _ hout
    unfold admitted; rw [hr]; simp [Input.localSubmission, input]

#print axioms early_refused

end Http2EngineSend
