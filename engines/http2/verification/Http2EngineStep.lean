import Http2EngineFits

/-! # One shape for every step theorem

`StepRefines bytes i`: from every state the relation `Represents` holds in,
within the spec's memory bound (`Memory.Bounded`, which every reachable spec
state meets) and with the input's trusted facts (`Trusted`), the translated
`Http2::step` returns; it takes the input exactly when the spec admits it
with the engine's options (`engineOptions`); the relation holds after it
with the spec's `advance`; and a refused input leaves the engine state
unchanged and is refused under every option set.

The eight inputs proved so far are never refused by the spec: they are not
local submissions (`Input.localSubmission`), so `admitted` is `true` for
every option set and the engine takes them in every state.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineDrains Http2EngineFail
open Http2Spec Http2Spec.Interface

namespace Http2EngineStep

variable {B : Type}

/-- The facts the engine trusts its driver for. Only the clock: a tick
keeps the millisecond count below 2^64 (about 584 million years). -/
def Trusted (x : Conn B) : fictionet_engine_http2.Input → Prop
  | .Tick ms => x.now.val + ms.val ≤ U64.max
  | _ => True

/-- One Rust input, both sides, over the whole-state relation. -/
def StepRefines (bytes : B → List UInt8) (i : fictionet_engine_http2.Input) : Prop :=
  ∀ (x : Conn B) (a : Interface.State), Represents bytes x a → Memory.Bounded a →
    Trusted x i →
    ∃ taken x', fictionet_engine_http2.Http2.step x i = ok (taken, x') ∧
      admitted engineOptions a (input i) = taken ∧
      Represents bytes x' (advance engineOptions a (input i)) ∧
      (taken = false → x' = x ∧ ∀ o, admitted o a (input i) = false)

/-- An input the spec always admits, taken by the engine, is a `StepRefines`
step: the refusal side cannot occur. -/
theorem of_taken (bytes : B → List UInt8) (i : fictionet_engine_http2.Input)
    (h : ∀ (x : Conn B) a, Represents bytes x a → Memory.Bounded a → Trusted x i →
      ∃ x' a', fictionet_engine_http2.Http2.step x i = ok (true, x') ∧
        Taken a (input i) a' ∧ Represents bytes x' a') :
    StepRefines bytes i := by
  intro x a hr hb ht
  obtain ⟨x', a', hs, ⟨ad, adv⟩, hr'⟩ := h x a hr hb ht
  exact ⟨true, x', hs, ad, adv ▸ hr', fun e => absurd e (by simp)⟩

theorem tick_steps (bytes : B → List UInt8) (ms : U64) : StepRefines bytes (.Tick ms) :=
  of_taken bytes _ fun x a h _ t => tick_refines bytes x a h ms t

theorem rtt_steps (bytes : B → List UInt8) (ms : U64) :
    StepRefines bytes (.RttEstimate ms) :=
  of_taken bytes _ fun x a h _ _ => rtt_refines bytes x a h ms

theorem drain_fields_steps (bytes : B → List UInt8) : StepRefines bytes .DrainFields :=
  of_taken bytes _ fun x a h _ _ => drain_fields_refines bytes x a h

theorem drain_wire_steps (bytes : B → List UInt8) : StepRefines bytes .DrainWire :=
  of_taken bytes _ fun x a h _ _ => drain_wire_refines bytes x a h

theorem drain_event_steps (bytes : B → List UInt8) : StepRefines bytes .DrainEvent :=
  of_taken bytes _ fun x a h _ _ => drain_event_refines bytes x a h

theorem decoder_error_steps (bytes : B → List UInt8) (e : fictionet_engine_http2.ErrorCode) :
    StepRefines bytes (.DecoderError e) :=
  of_taken bytes _ fun x a h b _ => decoder_error_refines bytes x a h b e

theorem compression_failure_steps (bytes : B → List UInt8) :
    StepRefines bytes .CompressionFailure :=
  of_taken bytes _ fun x a h b _ => compression_failure_refines bytes x a h b

theorem settings_timeout_steps (bytes : B → List UInt8) :
    StepRefines bytes .SettingsTimeout :=
  of_taken bytes _ fun x a h b _ => settings_timeout_refines bytes x a h b

#print axioms tick_steps
#print axioms rtt_steps
#print axioms drain_fields_steps
#print axioms drain_wire_steps
#print axioms drain_event_steps
#print axioms decoder_error_steps
#print axioms compression_failure_steps
#print axioms settings_timeout_steps

end Http2EngineStep
