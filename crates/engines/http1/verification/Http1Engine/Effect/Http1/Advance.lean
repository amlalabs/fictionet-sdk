module
public import Http1Engine.Effect.Http1.Drive
public import Http1Engine.Effect.Http1.ReleaseSegment
public import Http1Engine.Effect.Http1.TransportFailed
import all FictionetEngineHttp1.Groups.rules_Http1_advance
import all FictionetEngineHttp1.Groups.rules_RULE_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.advance` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.advance`. -/
inductive AdvanceRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) : Prop where
  | transportFailed (hlive : s.connection.live = true) (hbelow : s.below = .Failed)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS 0#usize = ok true)
      (htf : rules.Http1.transport_failed aR aM cB hH kK cC s = ok s') (hb : b = true)
  | transportNoRoom (hlive : s.connection.live = true) (hbelow : s.below = .Failed)
      (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS 0#usize = ok false)
      (hb : b = false) (hs' : s' = s)
  | drove (hlive : s.connection.live = true) (hnbelow : s.below ≠ .Failed)
      (hdr : rules.Http1.drive aR aM cB hH kK cC s = ok (true, s')) (hb : b = true)
  | received (hlive : s.connection.live = true) (hnbelow : s.below ≠ .Failed)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdr : rules.Http1.drive aR aM cB hH kK cC s = ok (false, s1))
      (hrec : rules.Http1.receive aR aM cB hH kK cC s1 = ok (b, s'))
  | deadHanded (hdead : s.connection.live = false) (hhanded : s.handed = true)
      (hb : b = false) (hs' : s' = s)
  | deadRelease (hdead : s.connection.live = false) (hhanded : s.handed = false)
      (hrel : rules.Http1.release_segment aR aM cB hH kK cC s true = ok (b, s'))

/-- Two-way effect lemma for `rules.Http1.advance`. -/
theorem advance_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) :
    rules.Http1.advance aR aM cB hH kK cC s = ok (b, s') ↔
      AdvanceRun aR aM cB hH kK cC s s' b := by
  unfold rules.Http1.advance
  constructor
  · intro h
    cases hlive : s.connection.live with
    | true =>
      rw [hlive] at h; simp only [↓reduceIte] at h
      cases hbl : s.below with
      | Failed =>
        have hs_eq : ({ s with below := Below.Failed } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hbl]
        rw [hbl] at h; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, hs_eq] at h
        ok_simp h; obtain ⟨b2, hrm, h⟩ := h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h; ok_simp h; obtain ⟨s1, htf, h⟩ := h
          simp only [Prod.mk.injEq] at h
          exact .transportFailed hlive hbl hrm (h.2 ▸ htf) h.1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
          exact .transportNoRoom hlive hbl hrm h.1.symm h.2.symm
      | Open | Ended _ =>
        have hs_eq : ∀ b0, b0 = s.below →
            ({ s with below := b0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s :=
          fun b0 h0 => by subst h0; rfl
        rw [hbl] at h; simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eq _ hbl.symm] at h
        ok_simp h; obtain ⟨b2, h⟩ := h; obtain ⟨s1, hdr, h⟩ := h
        have hnb : s.below ≠ .Failed := by rw [hbl]; simp
        cases b2 with
        | true =>
          simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
          exact .drove hlive hnb (h.2 ▸ hdr) h.1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact .received hlive hnb s1 hdr h
    | false =>
      rw [hlive] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hh : s.handed with
      | true =>
        rw [hh] at h; simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
        exact .deadHanded hlive hh h.1.symm h.2.symm
      | false =>
        rw [hh] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact .deadRelease hlive hh h
  · intro h
    cases h with
    | transportFailed hlive hbelow hroom htf hb =>
      have hs_eq : ({ s with below := Below.Failed } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hbelow]
      simp [hlive, hbelow, hs_eq, hroom, htf, hb]
    | transportNoRoom hlive hbelow hroom hb hs' =>
      have hs_eq : ({ s with below := Below.Failed } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hbelow]
      simp [hlive, hbelow, hs_eq, hroom, hb, hs']
    | drove hlive hnbelow hdr hb =>
      have hs_eq : ∀ b0, b0 = s.below →
          ({ s with below := b0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s :=
        fun b0 h0 => by subst h0; rfl
      cases hbl : s.below with
      | Failed => exact absurd hbl hnbelow
      | Open | Ended _ => simp [hlive, hs_eq _ hbl.symm, hdr, hb]
    | received hlive hnbelow s1 hdr hrec =>
      have hs_eq : ∀ b0, b0 = s.below →
          ({ s with below := b0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s :=
        fun b0 h0 => by subst h0; rfl
      cases hbl : s.below with
      | Failed => exact absurd hbl hnbelow
      | Open | Ended _ => simp [hlive, hs_eq _ hbl.symm, hdr, hrec]
    | deadHanded hdead hhanded hb hs' => simp [hdead, hhanded, hb, hs']
    | deadRelease hdead hhanded hrel => simp [hdead, hhanded, hrel]

/-- Outcome of `rules.Http1.advance`. -/
inductive AdvanceOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) : Prop where
  | noop (eq : s' = s) (hreason : s.connection.live = false ∨ s.below = .Failed)
  | transportFailed (hlive : s.connection.live = true) (hbelow : s.below = .Failed)
      (hroom : s.user.len.val + 3 ≤ USER.val)
      (htf : rules.Http1.transport_failed aR aM cB hH kK cC s = ok s')
  | drove (hlive : s.connection.live = true) (hnbelow : s.below ≠ .Failed)
      (hdr : rules.Http1.drive aR aM cB hH kK cC s = ok (true, s'))
  | received (hlive : s.connection.live = true) (hnbelow : s.below ≠ .Failed)
      (hdr : rules.Http1.drive aR aM cB hH kK cC s = ok (false, s))
      (hrec : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s'))
  | deadReleased (hdead : s.connection.live = false)
      (hrel : ReleaseSegmentOutcome s s')

theorem http1_advance_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.advance aR aM cB hH kK cC s = ok (b, s')) :
    AdvanceOutcome aR aM cB hH kK cC s s' b := by
  cases (advance_iff aR aM cB hH kK cC s s' b).mp h with
  | transportFailed hlive hbelow hroom htf _ =>
    have hl := room_spec aR aM cB hH kK cC s rules.RULE_EVENTS _ true hroom rfl
    exact .transportFailed hlive hbelow (by simpa [rules.RULE_EVENTS] using hl) htf
  | transportNoRoom _ hbelow _ _ hs' => exact .noop hs' (Or.inr hbelow)
  | drove hlive hnbelow hdr _ => exact .drove hlive hnbelow hdr
  | received hlive hnbelow s1 hdr hrec =>
    have hs1 := http1_drive_false_eq aR aM cB hH kK cC s s1 hdr; subst hs1
    exact .received hlive hnbelow hdr hrec
  | deadHanded hdead _ _ hs' => exact .noop hs' (Or.inl hdead)
  | deadRelease hdead _ hrel =>
    exact .deadReleased hdead (http1_release_segment_effect aR aM cB hH kK cC s s' true b hrel)

end Http1EngineRuns
