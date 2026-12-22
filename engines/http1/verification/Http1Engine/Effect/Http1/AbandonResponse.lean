module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_abandon_response
@[expose] public section

/-! # Effect lemma for `rules.Http1.abandon_response` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok Pushed ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.abandon_response`. -/
inductive AbandonResponseRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notBody (hnb : ∀ rd, s.read ≠ .Body rd) (hs' : s' = s)
  | serverDiscard (rd : Receiving) (hrd : s.read = .Body rd) (hsrv : s.server = true)
      (hdis : rd.discard = true) (hs' : s' = s)
  | serverEmit (rd : Receiving) (hrd : s.read = .Body rd) (hsrv : s.server = true)
      (hdis : rd.discard = false)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s (Event.Error rd.number Error.Incomplete) = ok s')
  | clientEmit (rd : Receiving) (hrd : s.read = .Body rd) (hsrv : s.server = false)
      (hemit : rules.Http1.emit aR aM cB hH kK cC { s with abandoned := some rd.number }
        (Event.Error rd.number Error.Incomplete) = ok s')

/-- Two-way effect lemma for `rules.Http1.abandon_response`. -/
theorem abandon_response_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.abandon_response aR aM cB hH kK cC s = ok s' ↔
      AbandonResponseRun aR aM cB hH kK cC s s' := by
  unfold rules.Http1.abandon_response
  constructor
  · intro h
    cases hrd : s.read with
    | Body rd =>
      rw [hrd] at h
      cases hsrv : s.server with
      | true =>
        rw [hsrv] at h; simp only [↓reduceIte] at h
        cases hdis : rd.discard with
        | true => rw [hdis] at h; simp only [↓reduceIte] at h; exact .serverDiscard rd hrd hsrv hdis (ok_eq_ok.mp h).symm
        | false => rw [hdis] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact .serverEmit rd hrd hsrv hdis h
      | false =>
        rw [hsrv] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hs_eq : ({ s with server := false, read := Read.Body rd, abandoned := some rd.number } :
            Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with abandoned := some rd.number } := by
          rw [← hsrv, ← hrd]
        rw [hs_eq] at h
        exact .clientEmit rd hrd hsrv h
    | Head | Paused | Discard | Ended =>
      rw [hrd] at h
      exact .notBody (fun _ hc => by rw [hrd] at hc; cases hc) (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | notBody hnb hs' =>
      cases hrd : s.read with
      | Body rd => exact absurd hrd (hnb rd)
      | Head | Paused | Discard | Ended => simp [hs']
    | serverDiscard rd hrd hsrv hdis hs' => simp [hrd, hsrv, hdis, hs']
    | serverEmit rd hrd hsrv hdis hemit => simp [hrd, hsrv, hdis, hemit]
    | clientEmit rd hrd hsrv hemit =>
      rw [hrd]; dsimp only
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hsrv]
      have hs_eq : ({ s with read := Read.Body rd, abandoned := some rd.number } :
          Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with abandoned := some rd.number } := by
        rw [← hrd]
      rw [hite, hs_eq]; exact hemit

/-- Full postcondition of `rules.Http1.abandon_response`. -/
structure AbandonResponsePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  core : SameCore s s'
  pushed : Pushed s.user s'.user es
  events : es = [] ∨ ∃ rd, s.read = .Body rd ∧ es = [Event.Error rd.number Error.Incomplete]
  when_body : ∀ rd, s.read = .Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    s.user.len.val < USER.val → es = [Event.Error rd.number Error.Incomplete]

theorem abandon_response_effect (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.abandon_response aR aM cB hH kK cC s) fun s' =>
      ∃ es, AbandonResponsePost s s' es := by
  intro s' h
  cases (abandon_response_iff aR aM cB hH kK cC s s').mp h with
  | notBody hnb hs' =>
    subst hs'
    exact ⟨[], { core := SameCore.refl _, pushed := Pushed.refl _, events := Or.inl rfl,
                 when_body := fun rd hrd => absurd hrd (hnb rd) }⟩
  | serverDiscard rd hrd hsrv hdis hs' =>
    subst hs'
    exact ⟨[], { core := SameCore.refl _, pushed := Pushed.refl _, events := Or.inl rfl,
                 when_body := fun rd' hrd' hn => by rw [hrd] at hrd'; cases hrd'; exact absurd ⟨hsrv, hdis⟩ hn }⟩
  | serverEmit rd hrd _ _ hemit =>
    obtain ⟨hsc, hp⟩ := emit_core aR aM cB hH kK cC s _ s' hemit
    rcases hp with ⟨_, hp⟩ | ⟨hge, hp⟩
    · exact ⟨_, { core := hsc, pushed := hp, events := Or.inr ⟨rd, hrd, rfl⟩,
                  when_body := fun rd' hrd' _ _ => by rw [hrd] at hrd'; cases hrd'; rfl }⟩
    · exact ⟨[], { core := hsc, pushed := hp, events := Or.inl rfl,
                   when_body := fun _ _ _ hlt => by omega }⟩
  | clientEmit rd hrd _ hemit =>
    obtain ⟨hsc, hp⟩ := emit_core aR aM cB hH kK cC { s with abandoned := some rd.number } _ s' hemit
    have hsc' : SameCore s s' :=
      { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
        write := hsc.write, connection := hsc.connection, decoder := hsc.decoder,
        reading := hsc.reading, segment := hsc.segment, carry := hsc.carry,
        below := hsc.below, exchanges := hsc.exchanges,
        oldest := hsc.oldest, handoff := hsc.handoff }
    rcases hp with ⟨_, hp⟩ | ⟨hge, hp⟩
    · exact ⟨_, { core := hsc', pushed := hp, events := Or.inr ⟨rd, hrd, rfl⟩,
                  when_body := fun rd' hrd' _ _ => by rw [hrd] at hrd'; cases hrd'; rfl }⟩
    · exact ⟨[], { core := hsc', pushed := hp, events := Or.inl rfl,
                   when_body := fun _ _ _ hlt => by simp at hge; omega }⟩

theorem abandon_response_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.abandon_response aR aM cB hH kK cC s) fun s' =>
      SameCore s s' ∧ ∃ es, Pushed s.user s'.user es ∧
        (es = [] ∨ ∃ rd, s.read = .Body rd ∧ es = [Event.Error rd.number Error.Incomplete]) := by
  intro s' h
  obtain ⟨es, ha⟩ := abandon_response_effect aR aM cB hH kK cC s s' h
  exact ⟨ha.core, es, ha.pushed, ha.events⟩

end Http1EngineRuns
