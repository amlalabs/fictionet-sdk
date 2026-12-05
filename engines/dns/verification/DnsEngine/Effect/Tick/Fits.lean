import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `tick::fits`, the one place proofs read it

`fits from remote wanted` says whether the configured source `from` may send
to `remote` for a server that asks for source address `wanted`: it must be of
`remote`'s address family, and `wanted` is either unspecified or `from`'s
own address. `fits_effect` states a run as `FitsRun`; this file is the only
proof that unfolds `tick.fits`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

/-- What a run of `fits` answered: `false` across families; within one
family, `true` for an unspecified wanted address, else whether `wanted` is
`from`'s address. -/
inductive FitsRun (frm remote : Endpoint) (wanted : Address) : Bool → Prop
  | family (other : frm.wide ≠ remote.wide) : FitsRun frm remote wanted false
  | any (same : frm.wide = remote.wide) (unspecified : Address.unspecified wanted = ok true) :
      FitsRun frm remote wanted true
  | exact {b : Bool} (same : frm.wide = remote.wide)
      (unspecified : Address.unspecified wanted = ok false)
      (is_of : Address.is_of wanted frm = ok b) : FitsRun frm remote wanted b

private theorem fits_of_run {frm remote : Endpoint} {wanted : Address} {b : Bool}
    (run : FitsRun frm remote wanted b) : tick.fits frm remote wanted = ok b := by
  unfold tick.fits
  cases run with
  | family other =>
    have hc : (frm.wide != remote.wide) = true := by simpa using other
    simp only [hc, ↓reduceIte]
  | any same unspecified =>
    have hc : (frm.wide != remote.wide) = false := by simp [same]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, unspecified, bind_ok]
  | exact same unspecified is_of =>
    have hc : (frm.wide != remote.wide) = false := by simp [same]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, unspecified, bind_ok, is_of]

private theorem run_of_fits {frm remote : Endpoint} {wanted : Address} {b : Bool}
    (h : tick.fits frm remote wanted = ok b) : FitsRun frm remote wanted b := by
  unfold tick.fits at h
  by_cases same : frm.wide = remote.wide
  · have hc : (frm.wide != remote.wide) = false := by simp [same]
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨u, hu, h⟩ := bind_ok_inv h
    cases u with
    | true =>
      simp only [↓reduceIte] at h
      rw [← ok_inj h]; exact .any same hu
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .exact same hu h
  · have hc : (frm.wide != remote.wide) = true := by simpa using same
    simp only [hc, ↓reduceIte] at h
    rw [← ok_inj h]; exact .family same

/-- The effect lemma of `tick::fits`. -/
theorem fits_effect (frm remote : Endpoint) (wanted : Address) (b : Bool) :
    tick.fits frm remote wanted = ok b ↔ FitsRun frm remote wanted b :=
  ⟨run_of_fits, fits_of_run⟩

/-- A source that fits is of the server's family. -/
theorem FitsRun.wide {frm remote : Endpoint} {wanted : Address}
    (run : FitsRun frm remote wanted true) : frm.wide = remote.wide := by
  cases run with
  | any same => exact same
  | exact same => exact same

end DnsEffect.Tick
