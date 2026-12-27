module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_message_ready
@[expose] public section

/-! # Effect lemma for `rules.Http1.message_ready` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section MessageReadyEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure read-state room check inside `rules.Http1.message_ready`. -/
def messageReadyReadOk (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Bool :=
  match s.read with
  | .Body rd => if rd.discard then true else !(decide (s.user_octets ≥ s.config.user_octets))
  | .Head | .Paused | .Discard | .Ended => true

/-- Exact branch relation for `rules.Http1.message_ready`. -/
inductive MessageReadyRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (res : Bool) : Prop where
  | noSegment
      (hseg : s.segment = none)
      (hend : rules.Http1.end_ready aR aM cB hH kK cC s = ok res)
  | releasable
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hnone : (decide (held.at < len) || s.reading.again) = false)
      (hrel : rules.Http1.releasable aR aM cB hH kK cC s false = ok res)
  | started
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hsome : (decide (held.at < len) || s.reading.again) = true)
      (hst : s.reading.started = true)
      (hres : res = messageReadyReadOk s)
  | unstartedServer
      (held : Held B) (len : Usize) (bf : Bool)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hsome : (decide (held.at < len) || s.reading.again) = true)
      (hst : s.reading.started = false)
      (hsrv : s.server = true)
      (hfull : connection.Rules.full s.rules = ok bf)
      (hres : res = if bf then false else messageReadyReadOk s)
  | unstartedClient
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hsome : (decide (held.at < len) || s.reading.again) = true)
      (hst : s.reading.started = false)
      (hcl : s.server = false)
      (hres : res = messageReadyReadOk s)

/-- Exact two-way effect lemma for `rules.Http1.message_ready`. -/
theorem message_ready_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (res : Bool) :
    rules.Http1.message_ready aR aM cB hH kK cC s = ok res ↔
    MessageReadyRun aR aM cB hH kK cC s res := by
  have hread_mp : ∀ (r : Bool),
      (match s.read with
        | .Head => ok true
        | .Body rd =>
          if rd.discard then ok true
          else if s.user_octets ≥ s.config.user_octets then ok false else ok true
        | .Paused => ok true
        | .Discard => ok true
        | .Ended => ok true) = ok r → r = messageReadyReadOk s := by
    intro r hr; unfold messageReadyReadOk
    cases hsr : s.read with
    | Head | Paused | Discard | Ended => rw [hsr] at hr; exact (ok_eq_ok.mp hr).symm
    | Body rd =>
      rw [hsr] at hr
      cases hd : rd.discard with
      | true => simp only [hd, ↓reduceIte, ok_eq_ok] at hr ⊢; exact hr.symm
      | false =>
        by_cases ho : s.user_octets ≥ s.config.user_octets <;>
          (simp only [hd, Bool.false_eq_true, ho, ↓reduceIte, ok_eq_ok, decide_true, decide_false,
            Bool.not_true, Bool.not_false] at hr ⊢; exact hr.symm)
  have hread_mpr :
      (match s.read with
        | .Head => ok true
        | .Body rd =>
          if rd.discard then ok true
          else if s.user_octets ≥ s.config.user_octets then ok false else ok true
        | .Paused => ok true
        | .Discard => ok true
        | .Ended => ok true) = ok (messageReadyReadOk s) := by
    unfold messageReadyReadOk
    cases hsr : s.read with
    | Head | Paused | Discard | Ended => rfl
    | Body rd =>
      cases hd : rd.discard with
      | true => simp [hd]
      | false => by_cases ho : s.user_octets ≥ s.config.user_octets <;> simp [hd, ho]
  constructor
  · intro h
    unfold rules.Http1.message_ready at h
    cases hseg : s.segment with
    | none => rw [hseg] at h; exact .noSegment hseg h
    | some held =>
      rw [hseg] at h; dsimp only at h; ok_simp h
      obtain ⟨len, hlen, h⟩ := h
      cases hsome : (decide (held.at < len) || s.reading.again) with
      | false =>
        rw [hsome] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact .releasable held len hseg hlen hsome h
      | true =>
        rw [hsome] at h; simp only [↓reduceIte] at h
        cases hst : s.reading.started with
        | true =>
          rw [hst] at h; simp only [↓reduceIte] at h
          exact .started held len hseg hlen hsome hst
            (hread_mp res (by cases hsr : s.read <;> (simp only [hsr] at h ⊢; exact h)))
        | false =>
          rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hsrv : s.server with
          | true =>
            rw [hsrv] at h; simp only [↓reduceIte] at h; ok_simp h
            obtain ⟨bf, hfull, h⟩ := h
            cases bf with
            | true =>
              simp only [↓reduceIte, ok_eq_ok] at h
              exact .unstartedServer held len true hseg hlen hsome hst hsrv hfull (by simpa using h.symm)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact .unstartedServer held len false hseg hlen hsome hst hsrv hfull
                (by simpa using hread_mp res (by cases hsr : s.read <;> (simp only [hsr] at h ⊢; exact h)))
          | false =>
            rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact .unstartedClient held len hseg hlen hsome hst hsrv
              (hread_mp res (by cases hsr : s.read <;> (simp only [hsr] at h ⊢; exact h)))
  · intro h
    unfold rules.Http1.message_ready
    cases h with
    | noSegment hseg hend => rw [hseg]; exact hend
    | releasable held len hseg hlen hnone hrel =>
      rw [hseg]; dsimp only; rw [hlen]; simp only [bind_ok, hnone, Bool.false_eq_true, ↓reduceIte]
      exact hrel
    | started held len hseg hlen hsome hst hres =>
      rw [hseg]; dsimp only; rw [hlen]; simp only [bind_ok, hsome, ↓reduceIte, hst]
      rw [hres]; cases hsr : s.read <;> (simp only [hsr] at hread_mpr ⊢; exact hread_mpr)
    | unstartedServer held len bf hseg hlen hsome hst hsrv hfull hres =>
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hsome, ↓reduceIte, hst, Bool.false_eq_true, hsrv]
      rw [hfull]; simp only [bind_ok]
      cases bf with
      | true => simp [hres]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        rw [hres]; cases hsr : s.read <;> (simp only [hsr] at hread_mpr ⊢; exact hread_mpr)
    | unstartedClient held len hseg hlen hsome hst hcl hres =>
      rw [hseg]; dsimp only; rw [hlen]
      simp only [bind_ok, hsome, ↓reduceIte, hst, Bool.false_eq_true, hcl]
      rw [hres]; cases hsr : s.read <;> (simp only [hsr] at hread_mpr ⊢; exact hread_mpr)

/-- `message_ready` on a server head with unstarted reading implies `rules.full = false`. -/
theorem message_ready_server_full (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (held : Held B) (len : Usize)
    (hsg : s.segment = some held)
    (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
    (hlt : ¬ (held.at ≥ len)) (hsf : s.reading.started = false)
    (hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok true) :
    connection.Rules.full s.rules = ok false := by
  cases (message_ready_iff aR aM cB hH kK cC s true).mp hmr with
  | noSegment h0 _ => rw [hsg] at h0; cases h0
  | releasable held' len' h0 hlen' hnone _ =>
    rw [hsg] at h0; cases h0
    rw [hlen] at hlen'; cases Result.ok_injective hlen'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnone
    exact False.elim (hnone.1 (by simp [UScalar.lt_equiv, ge_iff_le, UScalar.le_equiv] at hlt ⊢; omega))
  | started _ _ _ _ _ hst _ => rw [hsf] at hst; cases hst
  | unstartedClient _ _ _ _ _ _ hcl _ => rw [hsrv] at hcl; cases hcl
  | unstartedServer _ _ bf _ _ _ _ _ hfull hres =>
    cases bf
    · exact hfull
    · simp at hres

end MessageReadyEffect

end Http1EngineRuns
