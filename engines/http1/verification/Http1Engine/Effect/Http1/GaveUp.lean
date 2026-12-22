module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_gave_up
@[expose] public section

/-! # Effect lemma for `rules.Http1.gave_up` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section GaveUpEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- A client read state untouched by `rules.Http1.gave_up`. -/
inductive ClientIdleRead (r : Read) : Prop where
  | paused (h : r = .Paused)
  | discard (h : r = .Discard)
  | ended (h : r = .Ended)

/-- Unified pure outcome of `rules.Http1.gave_up`. -/
inductive GaveUpOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | serverNoop (hsrv : s.server = true) (eq : s' = { s with overrun := true })
  | clientHead (hcl : s.server = false) (hhd : s.read = .Head)
      (hrej : rules.Http1.client_rejected aR aM cB hH kK cC s none = ok s')
  | clientBody (hcl : s.server = false) (rd : Receiving) (hbd : s.read = .Body rd)
      (hfb : rules.Http1.fail_body aR aM cB hH kK cC s rd Error.Incomplete 400#u16 = ok s')
  | clientOther (hcl : s.server = false) (hother : ClientIdleRead s.read)
      (eq : s' = s)

/-- Exact two-way effect lemma for `rules.Http1.gave_up`. -/
theorem gave_up_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.gave_up aR aM cB hH kK cC s = ok s' ↔
    GaveUpOutcome aR aM cB hH kK cC s s' := by
  constructor
  · intro h
    unfold rules.Http1.gave_up at h
    cases hsrv : s.server with
    | true =>
      rw [hsrv] at h; simp only [↓reduceIte, ok_eq_ok] at h
      have hsr : ({ s with server := true, overrun := true } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s with overrun := true } := by rw [← hsrv]
      rw [hsr] at h
      exact .serverNoop hsrv h.symm
    | false =>
      rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr : s.read with
      | Head => rw [hr] at h; exact .clientHead hsrv hr h
      | Body rd => rw [hr] at h; exact .clientBody hsrv rd hr h
      | Paused => rw [hr] at h; ok_simp h; exact .clientOther hsrv (.paused hr) h.symm
      | Discard => rw [hr] at h; ok_simp h; exact .clientOther hsrv (.discard hr) h.symm
      | Ended => rw [hr] at h; ok_simp h; exact .clientOther hsrv (.ended hr) h.symm
  · intro h
    unfold rules.Http1.gave_up
    cases h with
    | serverNoop hsrv eq => simp [hsrv, eq]
    | clientHead hcl hhd hrej => simp only [hcl, Bool.false_eq_true, ↓reduceIte, hhd]; exact hrej
    | clientBody hcl rd hbd hfb => simp only [hcl, Bool.false_eq_true, ↓reduceIte, hbd]; exact hfb
    | clientOther hcl hother eq =>
      cases hother with
      | paused hr | discard hr | ended hr => simp [hcl, hr, eq]

theorem gave_up_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.gave_up aR aM cB hH kK cC s = ok s') :
    GaveUpOutcome aR aM cB hH kK cC s s' :=
  (gave_up_iff aR aM cB hH kK cC s s').mp h

theorem gave_up_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (h : rules.Http1.gave_up aR aM cB hH kK cC s = ok s') :
    SameCore s s' ∧ s'.user = s.user := by
  match gave_up_effect aR aM cB hH kK cC s s' h with
  | .serverNoop _ eq => subst eq; exact ⟨SameCore.of_rfl, rfl⟩
  | .clientHead hcl .. | .clientBody hcl .. | .clientOther hcl .. => rw [hsrv] at hcl; cases hcl

theorem gave_up_client_head_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (hhd : s.read = .Head)
    (h : rules.Http1.gave_up aR aM cB hH kK cC s = ok s') :
    rules.Http1.client_rejected aR aM cB hH kK cC s none = ok s' := by
  cases gave_up_effect aR aM cB hH kK cC s s' h with
  | clientHead _ _ hrej => exact hrej
  | serverNoop hsrv _ => rw [hcl] at hsrv; cases hsrv
  | clientBody _ _ hbd _ => rw [hhd] at hbd; cases hbd
  | clientOther _ ho _ => cases ho with | paused ho | discard ho | ended ho => rw [hhd] at ho; cases ho

theorem gave_up_client_body_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (rd : Receiving) (hbd : s.read = .Body rd)
    (h : rules.Http1.gave_up aR aM cB hH kK cC s = ok s') :
    rules.Http1.fail_body aR aM cB hH kK cC s rd Error.Incomplete 400#u16 = ok s' := by
  cases gave_up_effect aR aM cB hH kK cC s s' h with
  | clientBody _ rd' hbd' hfb => rw [hbd] at hbd'; cases hbd'; exact hfb
  | serverNoop hsrv _ => rw [hcl] at hsrv; cases hsrv
  | clientHead _ hhd _ => rw [hbd] at hhd; cases hhd
  | clientOther _ ho _ => cases ho with | paused ho | discard ho | ended ho => rw [hbd] at ho; cases ho

end GaveUpEffect

end Http1EngineRuns
