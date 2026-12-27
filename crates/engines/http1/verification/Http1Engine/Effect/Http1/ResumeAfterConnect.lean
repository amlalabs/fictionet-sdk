module
public import Http1Engine.Effect.Http1.Shared
public import Http1Engine.Effect.Rules.StopRequests
import all FictionetEngineHttp1.Groups.connection_Rules_impl_stop_requests
import all FictionetEngineHttp1.Groups.rules_Http1_resume_after_connect
@[expose] public section

/-! # Effect lemma for `rules.Http1.resume_after_connect` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ResumeAfterConnectEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.resume_after_connect`. -/
theorem resume_after_connect_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (connect : Bool) :
    rules.Http1.resume_after_connect aR aM cB hH kK cC s connect =
    ok (match s.read with
      | .Paused =>
        if connect then
          if s.rules.stop_requests then { s with read := .Discard }
          else { s with read := .Head }
        else s
      | _ => s) := by
  unfold rules.Http1.resume_after_connect
  cases hr : s.read with
  | Paused =>
    cases connect with
    | false => simp; cases s; simp_all
    | true =>
      simp only [bind_ok, Http1EngineRules.rules_stop_requests_eq]
      cases s.rules.stop_requests <;> simp
  | Head | Body _ | Discard | Ended =>
    simp; cases s; simp_all

/-- Postcondition of `rules.Http1.resume_after_connect`. -/
structure ResumeConnectPost (s s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) : Prop where
  server : s2.server = s.server
  config : s2.config = s.config
  rules : s2.rules = r
  write : s2.write = s.write
  connection : s2.connection = s.connection
  decoder : s2.decoder = s.decoder
  reading : s2.reading = s.reading
  segment : s2.segment = s.segment
  carry : s2.carry = s.carry
  below : s2.below = s.below
  exchanges : s2.exchanges = s.exchanges
  oldest : s2.oldest = s.oldest
  user : s2.user = s.user
  handoff : s2.pending_handoff = s.pending_handoff
  read_cases : s2.read = s.read ∨
    (s.read = .Paused ∧ ((s2.read = .Discard ∧ r.stop_requests = true) ∨
      (s2.read = .Head ∧ r.stop_requests = false)))

theorem resume_after_connect_effect (s s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) (connect : Bool)
    (hres : rules.Http1.resume_after_connect aR aM cB hH kK cC { s with rules := r } connect = ok s2) :
    ResumeConnectPost s s2 r := by
  rw [resume_after_connect_eq, ok_eq_ok] at hres
  subst hres
  cases hr : s.read with
  | Paused =>
    cases connect with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact { server := rfl, config := rfl, rules := rfl, write := rfl, connection := rfl,
              decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl,
              exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl,
              read_cases := Or.inl (by simp [hr]) }
    | true =>
      cases hsr : r.stop_requests with
      | true =>
        simp only [↓reduceIte]
        exact { server := rfl, config := rfl, rules := rfl, write := rfl, connection := rfl,
                decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl,
                exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl,
                read_cases := Or.inr ⟨hr, Or.inl ⟨rfl, hsr⟩⟩ }
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true]
        exact { server := rfl, config := rfl, rules := rfl, write := rfl, connection := rfl,
                decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl,
                exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl,
                read_cases := Or.inr ⟨hr, Or.inr ⟨rfl, hsr⟩⟩ }
  | Head | Body _ | Discard | Ended =>
    dsimp only
    exact { server := rfl, config := rfl, rules := rfl, write := rfl, connection := rfl,
            decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl,
            exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl,
            read_cases := Or.inl (by simp [hr]) }

end ResumeAfterConnectEffect

end Http1EngineRuns
