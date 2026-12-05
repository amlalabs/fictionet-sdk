import DhcpEngine.Lemmas.Server.Lib

/-! # `config::param_sound`, the one place proofs read it

`param_sound arena code value`: a configured parameter is a configuration
code other than T1 (58) and T2 (59), its value lies in the arena
(`inside`), is at most 255 octets, and is valid for its code
(`option_valid` of its `octets`).

Form: a check answering a `Bool`. `param_sound_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `param_sound` checks. -/
structure ParamSoundRun (arena : Slice U8) (code : U8) (value : server.config.Span) : Prop where
  config : values.configuration_code code = ok true
  not58 : code ≠ 58#u8
  not59 : code ≠ 59#u8
  inside : server.config.inside arena value = ok true
  short : value.length.val ≤ 255
  valid : ∃ s, server.config.octets arena value = ok s ∧ dhcp.option_valid code s = ok true

/-- The effect lemma of `config::param_sound`. -/
theorem param_sound_true (arena : Slice U8) (code : U8) (value : server.config.Span) :
    server.config.param_sound arena code value = ok true ↔ ParamSoundRun arena code value := by
  unfold server.config.param_sound
  have h255 : value.length > 255#usize ↔ 255 < value.length.val := Iff.rfl
  rw [guard_true]
  constructor
  · rintro ⟨hc, h⟩
    by_cases h58 : code = 58#u8
    · simp [h58] at h
    by_cases h59 : code = 59#u8
    · simp [h59] at h
    simp only [h58, h59, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      guard_true] at h
    obtain ⟨hin, h⟩ := h
    have hl : ¬ value.length > 255#usize := fun hg => by simp [hg] at h
    simp only [hl, ↓reduceIte, bind_ok_iff] at h
    exact { config := hc, not58 := h58, not59 := h59, inside := hin,
            short := by rw [h255] at hl; omega, valid := h }
  · intro r
    have hl : ¬ value.length > 255#usize := by rw [h255]; have := r.short; omega
    refine ⟨r.config, ?_⟩
    simp only [r.not58, r.not59, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      guard_true, hl]
    rw [bind_ok_iff]
    exact ⟨r.inside, r.valid⟩

end DhcpServerEffect
