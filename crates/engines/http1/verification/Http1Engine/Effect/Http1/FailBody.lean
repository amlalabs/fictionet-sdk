module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_fail_body
@[expose] public section

/-! # Effect lemma for `rules.Http1.fail_body` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section FailBodyEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.fail_body`. -/
inductive FailBodyRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16) : Prop where
  | server
      (hsrv : s.server = true) (r : connection.Rules PENDING)
      (hcf : connection.Rules.content_failed s.rules rd.number reason status = ok r)
      (hem : rules.Http1.emit aR aM cB hH kK cC { s with read := .Discard, rules := r }
        (Event.Error rd.number reason) = ok s')
  | clientIncomplete
      (hcl : s.server = false) (hinc : reason = Error.Incomplete)
      (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (he2 : rules.Http1.emit aR aM cB hH kK cC s (Event.Error rd.number Error.Incomplete) = ok s2)
      (hclose : rules.Http1.close aR aM cB hH kK cC s2 = ok s')
  | clientOther
      (hcl : s.server = false) (hne : reason ≠ Error.Incomplete)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (he1 : rules.Http1.emit aR aM cB hH kK cC s (Event.Error rd.number reason) = ok s1)
      (he2 : rules.Http1.emit aR aM cB hH kK cC s1 (Event.Error rd.number Error.Incomplete) = ok s2)
      (hclose : rules.Http1.close aR aM cB hH kK cC s2 = ok s')

/-- Exact two-way effect lemma for `rules.Http1.fail_body`. -/
theorem fail_body_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16) :
    rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s' ↔
    FailBodyRun aR aM cB hH kK cC s s' rd reason status := by
  constructor
  · intro h
    unfold rules.Http1.fail_body at h
    cases hsrv : s.server with
    | true =>
      rw [hsrv] at h; simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨r, hcf, hem⟩ := h
      rw [← hsrv] at hem
      exact .server hsrv r hcf hem
    | false =>
      rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
      obtain ⟨b, hb, h⟩ := h
      cases reason with
      | Incomplete =>
        simp only [ok_eq_ok] at hb; subst hb
        simp only [↓reduceIte, ok_eq_ok] at h
        obtain ⟨s1a, h⟩ := h; obtain ⟨rd1, h1, h⟩ := h
        simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨s2, he2, hcl⟩ := h
        exact .clientIncomplete hsrv rfl s2 he2 hcl
      | Malformed | BadHost | BadTargetPort | InvalidLength | NonfinalChunked | BothFraming
      | RepeatedLength | CodingParameters | UnknownCoding | MethodTooLong | TargetTooLong
      | FieldsTooLarge | ContentTooLarge | BrokenChunked | UnsupportedVersion | InvalidSwitch =>
        simp only [ok_eq_ok] at hb; subst hb
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1a, h⟩ := h; obtain ⟨rd1, h1, h⟩ := h
        ok_simp h1; obtain ⟨s2a, he1, hp⟩ := h1
        simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨s2, he2, hcl⟩ := h
        exact .clientOther hsrv (by intro hc; cases hc) s2a s2 he1 he2 hcl
  · intro h
    unfold rules.Http1.fail_body
    cases h with
    | server hsrv r hcf hem =>
      simp only [hsrv, ↓reduceIte]; rw [hcf]; simp only [bind_ok]; rw [← hsrv]; exact hem
    | clientIncomplete hcl hinc s2 he2 hclose =>
      subst hinc; simp [hcl, he2, hclose]
    | clientOther hcl hne s1 s2 he1 he2 hclose =>
      cases reason <;> first | exact absurd rfl hne | simp [hcl, he1, he2, hclose]

/-- Pure client postcondition of `rules.Http1.fail_body`. -/
structure FailBodyClientPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) where
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core1 : SameCore s s1
  core2 : SameCore s1 s2
  close : rules.Http1.close aR aM cB hH kK cC s2 = ok s'
  es1 : List (Event B)
  es2 : List (Event B)
  push1 : Pushed s.user s1.user es1
  push2 : Pushed s1.user s2.user es2
  es1_cases : (reason = Error.Incomplete ∧ es1 = []) ∨
    (reason ≠ Error.Incomplete ∧
      ((s.user.len.val < USER.val ∧ es1 = [Event.Error rd.number reason]) ∨
       (USER.val ≤ s.user.len.val ∧ es1 = [])))
  es2_cases : (s1.user.len.val < USER.val ∧ es2 = [Event.Error rd.number Error.Incomplete]) ∨
    (USER.val ≤ s1.user.len.val ∧ es2 = [])

/-- Unified pure outcome of `rules.Http1.fail_body`. -/
inductive FailBodyOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16) : Prop where
  | server (hsrv : s.server = true) (r : connection.Rules PENDING)
      (hcf : connection.Rules.content_failed s.rules rd.number reason status = ok r)
      (hem : rules.Http1.emit aR aM cB hH kK cC
        { s with read := .Discard, rules := r }
        (Event.Error rd.number reason) = ok s')
  | client (hcl : s.server = false) (h : FailBodyClientPost aR aM cB hH kK cC s s' rd reason)

theorem fail_body_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    FailBodyOutcome aR aM cB hH kK cC s s' rd reason status := by
  cases (fail_body_iff aR aM cB hH kK cC s s' rd reason status).mp h with
  | server hsrv r hcf hem => exact .server hsrv r hcf hem
  | clientIncomplete hcl hinc s2 he2 hclose =>
    obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s _ s2 he2
    rcases hp2 with ⟨hlt, hp2⟩ | ⟨hge, hp2⟩
    · exact .client hcl {
        s1 := s, s2 := s2, core1 := SameCore.refl _, core2 := sc2, close := hclose
        es1 := [], es2 := _, push1 := Pushed.refl _, push2 := hp2
        es1_cases := Or.inl ⟨hinc, rfl⟩, es2_cases := Or.inl ⟨hlt, rfl⟩
      }
    · exact .client hcl {
        s1 := s, s2 := s2, core1 := SameCore.refl _, core2 := sc2, close := hclose
        es1 := [], es2 := [], push1 := Pushed.refl _, push2 := hp2
        es1_cases := Or.inl ⟨hinc, rfl⟩, es2_cases := Or.inr ⟨hge, rfl⟩
      }
  | clientOther hcl hne s1 s2 he1 he2 hclose =>
    obtain ⟨sc1, hp1⟩ := emit_core aR aM cB hH kK cC s _ s1 he1
    obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 _ s2 he2
    have h1 : ∃ es1, Pushed s.user s1.user es1 ∧
        ((s.user.len.val < USER.val ∧ es1 = [Event.Error rd.number reason]) ∨
         (USER.val ≤ s.user.len.val ∧ es1 = [])) := by
      rcases hp1 with ⟨hlt, hp1⟩ | ⟨hge, hp1⟩
      · exact ⟨_, hp1, Or.inl ⟨hlt, rfl⟩⟩
      · exact ⟨[], hp1, Or.inr ⟨hge, rfl⟩⟩
    have h2 : ∃ es2, Pushed s1.user s2.user es2 ∧
        ((s1.user.len.val < USER.val ∧ es2 = [Event.Error rd.number Error.Incomplete]) ∨
         (USER.val ≤ s1.user.len.val ∧ es2 = [])) := by
      rcases hp2 with ⟨hlt, hp2⟩ | ⟨hge, hp2⟩
      · exact ⟨_, hp2, Or.inl ⟨hlt, rfl⟩⟩
      · exact ⟨[], hp2, Or.inr ⟨hge, rfl⟩⟩
    obtain ⟨es1, hp1', hc1⟩ := h1
    obtain ⟨es2, hp2', hc2⟩ := h2
    exact .client hcl {
      s1 := s1, s2 := s2, core1 := sc1, core2 := sc2, close := hclose
      es1 := es1, es2 := es2, push1 := hp1', push2 := hp2'
      es1_cases := Or.inr ⟨hne, hc1⟩, es2_cases := hc2
    }

theorem fail_body_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (rd : Receiving) (reason : fictionet_engine_http1.Error)
    (status : U16) (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    ∃ r, connection.Rules.content_failed s.rules rd.number reason status = ok r ∧
      rules.Http1.emit aR aM cB hH kK cC
        { s with read := .Discard, rules := r }
        (Event.Error rd.number reason) = ok s' := by
  cases fail_body_effect aR aM cB hH kK cC s s' rd reason status h with
  | server _ r hcf hem => exact ⟨r, hcf, hem⟩
  | client hcl _ => rw [hsrv] at hcl; cases hcl

theorem client_fail_body_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    Nonempty (ClientPreClosePost aR aM cB hH kK cC s s') := by
  cases fail_body_effect aR aM cB hH kK cC s s' rd reason status h with
  | server hsrv _ _ _ => rw [hcl] at hsrv; cases hsrv
  | client _ hc =>
    refine ⟨{
      mid := hc.s2, core := hc.core1.trans hc.core2, close := hc.close
      user_push := ⟨hc.es1 ++ hc.es2, hc.push1.trans hc.push2, fun e he => ?_⟩
      user_non_head := ⟨hc.es1 ++ hc.es2, hc.push1.trans hc.push2, fun e he => ?_⟩
    }⟩
    · rcases List.mem_append.mp he with h1 | h2
      · rcases hc.es1_cases with ⟨-, heq⟩ | ⟨-, ⟨-, heq⟩ | ⟨-, heq⟩⟩ <;> rw [heq] at h1 <;> simp [NoRespEvt] at h1 ⊢
        subst h1; trivial
      · rcases hc.es2_cases with ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq] at h2 <;> simp [NoRespEvt] at h2 ⊢
        subst h2; trivial
    · rcases List.mem_append.mp he with h1 | h2
      · rcases hc.es1_cases with ⟨-, heq⟩ | ⟨hne, ⟨-, heq⟩ | ⟨-, heq⟩⟩
        · rw [heq] at h1; cases h1
        · rw [heq] at h1; simp at h1; subst h1; left
          cases reason <;> first | exact trivial | exact absurd rfl hne
        · rw [heq] at h1; cases h1
      · rcases hc.es2_cases with ⟨-, heq⟩ | ⟨-, heq⟩
        · rw [heq] at h2; simp at h2; subst h2; exact Or.inr ⟨rd.number, rfl⟩
        · rw [heq] at h2; cases h2

end FailBodyEffect

end Http1EngineRuns
