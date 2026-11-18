import FictionetEngineHttp3
import Table

/-! # The translated constants -/

open Aeneas Aeneas.Std Result
open TableProofs (ok_of_spec)

namespace Http3EngineRefines

theorem code_bound : ∃ v : U64, fictionet_engine_http3.CODE_BOUND = ok v ∧ v.val = 2 ^ 62 := by
  refine ⟨UScalar.ofNat (2 ^ 62), ?_, by simp⟩
  unfold fictionet_engine_http3.CODE_BOUND
  rfl

theorem varint_max : ∃ v : U64, fictionet_engine_http3.VARINT_MAX = ok v ∧ v.val = 2 ^ 62 - 1 := by
  unfold fictionet_engine_http3.VARINT_MAX
  have h : (1#u64 <<< 62#i32 : Result U64) = ok (UScalar.ofNat (2 ^ 62)) := rfl
  rw [h, bind_ok]
  obtain ⟨z, hz, hzv, _⟩ :=
    ok_of_spec (UScalar.sub_spec (x := (UScalar.ofNat (2 ^ 62) : U64)) (y := 1#u64) (by simp))
  exact ⟨z, hz, by rw [hzv]; simp⟩

theorem version_fallback : fictionet_engine_http3.VERSION_FALLBACK = 272#u64 := by
  unfold fictionet_engine_http3.VERSION_FALLBACK
  rfl

end Http3EngineRefines
