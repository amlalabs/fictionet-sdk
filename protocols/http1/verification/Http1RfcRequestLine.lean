import Http1RfcStartWitness
import Http1BridgeStartLineRef

/-! # The request-target form and the version, against RFC 9112 2.3 and 3

* `request_line_fits_method`: `start::request_line`, on a line it accepts,
  reads a request-line whose target fits its method (RFC 9112 3.2, RFC 9110
  9.3.6: `Target.fitsMethod`), in the form the Rust reads: authority-form
  only for CONNECT, asterisk-form only for OPTIONS.
* `request_line_version_valid`: the HTTP-version `start::request_line`
  reads on an accepted line is a valid version (RFC 9112 2.3,
  `Version.Valid`: one decimal digit for each of the major and minor
  numbers). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Rfc

set_option autoImplicit false

/-- A request-line the RFC reads as a valid request-line whose target fits
its method: the target's form, as `start::request_line` reads it, is the one
RFC 9112 3.2 gives that target, and the method is the one it fits
(RFC 9112 3.2.3, 3.2.4, RFC 9110 9.3.6). -/
theorem request_line_fits_method (line : Slice U8) (no_cr : Bool)
    (r : http1.start.RequestLine)
    (hr : http1.start.request_line line no_cr = ok r) (hv : r.valid = true) :
    ∃ rl : RequestLine, rl.Valid ∧ rl.target.fitsMethod rl.method ∧
      rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val) ∧
      (match rl.target, r.target.form with
        | .origin _ _, http1.start.Form.Origin => True
        | .absolute _, http1.start.Form.Absolute => True
        | .authority _ _, http1.start.Form.Authority => True
        | .asterisk, http1.start.Form.Asterisk => True
        | _, _ => False) := by
  obtain ⟨r0, hr0, hiff, -⟩ := request_line_rfc line no_cr
  rw [hr] at hr0
  simp only [ok.injEq] at hr0
  subst hr0
  obtain ⟨rl, hrl, hren⟩ := hiff.mp hv
  refine ⟨rl, hrl, hrl.2.2.2, hren, ?_⟩
  have hp : Ref.parseRequestLine (Http1ChunkLine.specBytes line.val) = some rl :=
    (Ref.parseRequestLine_iff _ _).mpr ⟨hrl, hren⟩
  obtain ⟨T, -, hagree, hm⟩ := Http1Bridge.requestLineM_of_parse hp no_cr
  obtain ⟨r', hr', he⟩ := Http1Bridge.request_line_spec line no_cr
  rw [hr] at hr'
  simp only [ok.injEq] at hr'
  subst hr'
  rw [hm] at he
  have hf : r.target.form = T.form := by
    have := congrArg (fun x : Http1Bridge.RLM => x.target.form) he
    simpa [Http1Bridge.ofRequestLine, Http1Bridge.ofTarget, Http1Bridge.TgtM.shift] using this
  rw [hf]
  cases hrt : rl.target <;> rw [hrt] at hagree <;> simp only [Http1Bridge.TgtAgrees] at hagree <;>
    simp [hagree]

/-- The version `start::request_line` reads on an accepted request-line is a
valid HTTP-version (RFC 9112 2.3). -/
theorem request_line_version_valid (line : Slice U8) (no_cr : Bool)
    (r : http1.start.RequestLine)
    (hr : http1.start.request_line line no_cr = ok r) (hv : r.valid = true) :
    ∃ v : Version, v.Valid ∧ r.version.major.val = v.major ∧ r.version.minor.val = v.minor := by
  obtain ⟨r0, hr0, hiff, hall⟩ := request_line_rfc line no_cr
  rw [hr] at hr0
  simp only [ok.injEq] at hr0
  subst hr0
  obtain ⟨rl, hrl, hren⟩ := hiff.mp hv
  obtain ⟨-, hmaj, hmin⟩ := hall rl hrl hren
  exact ⟨rl.version, hrl.2.2.1, hmaj, hmin⟩

namespace Http1Rfc.Witness

/-- The fits-method and version theorems, each refuted by one broken
translated function. -/
theorem fits_method_refuted
    (claim : ∀ (line : Slice U8) (no_cr : Bool) (r : http1.start.RequestLine),
      (do let r ← http1.start.request_line line no_cr
          ok { r with target := { r.target with form := http1.start.Form.Authority } }) = ok r →
      r.valid = true →
      ∃ rl : RequestLine, rl.Valid ∧ rl.target.fitsMethod rl.method ∧
        rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val) ∧
        (match rl.target, r.target.form with
          | .origin _ _, http1.start.Form.Origin => True
          | .absolute _, http1.start.Form.Absolute => True
          | .authority _ _, http1.start.Form.Authority => True
          | .asterisk, http1.start.Form.Asterisk => True
          | _, _ => False)) : False := by
  obtain ⟨r0, hr0, hiff, -⟩ := request_line_rfc getLine false
  have hv0 : r0.valid = true := hiff.mpr getLine_valid
  have hm : (do
      let r ← http1.start.request_line getLine false
      ok { r with target := { r.target with form := http1.start.Form.Authority } }) =
      ok { r0 with target := { r0.target with form := http1.start.Form.Authority } } := by
    simp only [hr0, bind_ok]
  obtain ⟨rl, h1, -, h3, h4⟩ := claim getLine false _ hm hv0
  have hp : Ref.parseRequestLine (getLine.val.map (fun b : U8 => UInt8.ofNat b.val)) = some rl :=
    (Ref.parseRequestLine_iff _ _).mpr ⟨h1, h3⟩
  have hd : Ref.parseRequestLine (getLine.val.map (fun b : U8 => UInt8.ofNat b.val)) =
      some ⟨[71, 69, 84], .origin [47] none, ⟨1, 1⟩⟩ := by
    rw [getLine, slice_val]
    decide
  rw [hd] at hp
  cases hp
  simp at h4

theorem version_refuted
    (claim : ∀ (line : Slice U8) (no_cr : Bool) (r : http1.start.RequestLine),
      (do let r ← http1.start.request_line line no_cr
          ok { r with version := { r.version with major := 10#u8 } }) = ok r →
      r.valid = true →
      ∃ v : Version, v.Valid ∧ r.version.major.val = v.major ∧ r.version.minor.val = v.minor) :
    False := by
  obtain ⟨r0, hr0, hiff, -⟩ := request_line_rfc getLine false
  have hv0 : r0.valid = true := hiff.mpr getLine_valid
  have hm : (do
      let r ← http1.start.request_line getLine false
      ok { r with version := { r.version with major := 10#u8 } }) =
      ok { r0 with version := { r0.version with major := 10#u8 } } := by
    simp only [hr0, bind_ok]
  obtain ⟨v, hv1, h1, -⟩ := claim getLine false _ hm hv0
  simp at h1
  have := hv1.1
  omega

end Http1Rfc.Witness
