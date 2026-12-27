module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_start_request_body
@[expose] public section

/-! # Effect lemma for `rules.Http1.start_request_body` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `left` field computed by `rules.Http1.start_request_body`. -/
def startRequestBodyLeft : fictionet_proto_http1.http1.head.BodyKind → Option U64
  | .Length n => some n
  | _ => none

/-- Field-wise specification of the `Sending` state created by `start_request_body`. -/
structure StartRequestBodySending (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (waiting : Option fictionet_core.Time) (expects : Bool) (w : Sending) : Prop where
  number_eq : w.number = number
  left_eq : w.left = startRequestBodyLeft kind
  waiting_eq : w.waiting = waiting
  content_allowed_eq : w.content_allowed = true
  expects_eq : w.expects = expects
  sent_eq : w.sent = false
  to_close_eq : w.close.to_close = false
  closing_eq : w.close.closing = false

/-- Exact run relation of `rules.Http1.start_request_body`. -/
inductive StartRequestBodyRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (wait expects : Bool) : Prop where
  | wait (hw : wait = true) (waiting : Option fictionet_core.Time)
      (hlater : rules.later s.now s.config.continue_wait = ok waiting)
      (w : Sending) (hw_eq : StartRequestBodySending number kind waiting expects w)
      (hs' : s' = { s with write := .Body w })
  | noWait (hw : wait = false)
      (w : Sending) (hw_eq : StartRequestBodySending number kind none expects w)
      (hs' : s' = { s with write := .Body w })

/-- Two-way effect lemma for `rules.Http1.start_request_body`. -/
theorem start_request_body_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (wait expects : Bool) :
    rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok s' ↔
      StartRequestBodyRun s s' number kind wait expects := by
  unfold rules.Http1.start_request_body
  constructor
  · intro h
    cases hw : wait with
    | true =>
      rw [hw] at h; simp only [↓reduceIte] at h
      ok_simp h
      obtain ⟨s1, h⟩ := h
      obtain ⟨waiting, hw1, h⟩ := h
      obtain ⟨w1, hlat, hpair⟩ := hw1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      cases kind <;> (ok_simp h; exact .wait rfl w1 hlat _ { number_eq := rfl, left_eq := rfl, waiting_eq := rfl, content_allowed_eq := rfl, expects_eq := rfl, sent_eq := rfl, to_close_eq := rfl, closing_eq := rfl } h.symm)
    | false =>
      rw [hw] at h; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases kind <;> (ok_simp h; exact .noWait rfl _ { number_eq := rfl, left_eq := rfl, waiting_eq := rfl, content_allowed_eq := rfl, expects_eq := rfl, sent_eq := rfl, to_close_eq := rfl, closing_eq := rfl } h.symm)
  · intro h
    cases h with
    | wait hw waiting hlat w hw_eq hs' =>
      have h1 := hw_eq.number_eq; have h2 := hw_eq.left_eq; have h3 := hw_eq.waiting_eq
      have h4 := hw_eq.content_allowed_eq; have h5 := hw_eq.expects_eq; have h6 := hw_eq.sent_eq
      have h7 := hw_eq.to_close_eq; have h8 := hw_eq.closing_eq
      cases w; cases ‹SendClose›; simp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8
      simp only [hw, ↓reduceIte, hlat, bind_ok]
      cases kind <;> simp [startRequestBodyLeft, hs']
    | noWait hw w hw_eq hs' =>
      have h1 := hw_eq.number_eq; have h2 := hw_eq.left_eq; have h3 := hw_eq.waiting_eq
      have h4 := hw_eq.content_allowed_eq; have h5 := hw_eq.expects_eq; have h6 := hw_eq.sent_eq
      have h7 := hw_eq.to_close_eq; have h8 := hw_eq.closing_eq
      cases w; cases ‹SendClose›; simp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8
      simp only [hw, Bool.false_eq_true, ↓reduceIte, bind_ok]
      cases kind <;> simp [startRequestBodyLeft, hs']

/-- Pure postcondition of `rules.Http1.start_request_body`. -/
structure StartRequestBodyPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff
  write_body : ∃ w, s'.write = .Body w ∧ w.close.closing = false ∧ w.close.to_close = false

theorem start_request_body_effect (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (wait expects : Bool) :
    Ok (rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects) fun s' =>
      StartRequestBodyPost s s' := by
  intro s' h
  cases (start_request_body_iff aR aM cB hH kK cC s s' number kind wait expects).mp h with
  | wait _ _ _ w hw_eq hs' | noWait _ w hw_eq hs' =>
    subst hs'
    exact {
      server := rfl, config := rfl, rules := rfl, read := rfl, connection := rfl
      decoder := rfl, reading := rfl, segment := rfl, carry := rfl, below := rfl
      exchanges := rfl, oldest := rfl, user := rfl, handoff := rfl
      write_body := ⟨w, rfl, hw_eq.closing_eq, hw_eq.to_close_eq⟩
    }

end Http1EngineRuns
