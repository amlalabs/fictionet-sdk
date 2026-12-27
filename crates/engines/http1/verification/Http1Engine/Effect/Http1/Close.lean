module
public import Http1Engine.Effect.Http1.CancelRequests
public import Http1Engine.Effect.Http1.ClearPending
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Rules.First
public import Http1Engine.Effect.Rules.Pending
public import Http1Engine.Effect.Rules.Close
import all FictionetEngineHttp1.Groups.rules_Http1_close
@[expose] public section

/-! # Effect lemma for `rules.Http1.close` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok Pushed Benign ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure `isBody` predicate in `rules.Http1.close`. -/
def readIsBody : Read → Bool
  | .Body _ => true
  | _ => false

/-- Shared tail of `rules.Http1.close` after client recovery emission. -/
structure CloseTail (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hclear : rules.Http1.clear_pending aR aM cB hH kK cC
    { s1 with read := .Ended, write := .Ended, connection := { s1.connection with live := false } } = ok s2
  r : connection.Rules PENDING
  hr : connection.Rules.close s2.rules = ok r
  s3 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hsend : rules.Http1.send aR aM cB hH kK cC { s2 with rules := r } Wire.Close = ok s3
  hemit : rules.Http1.emit aR aM cB hH kK cC s3 Event.Closed = ok s'

/-- Exact run relation of `rules.Http1.close`. -/
inductive CloseRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | server (hsrv : s.server = true) (tail : CloseTail aR aM cB hH kK cC s s')
  | client (hsrv : s.server = false)
      (s1a : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hcan : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok s1a)
      (from_ : U64)
      (hfrom : (if readIsBody s1a.read || core.option.Option.is_some s1a.abandoned then
        if s1a.rules.first != 0#u64 then s1a.rules.first - 1#u64 else ok s1a.rules.first
        else ok s1a.rules.first) = ok from_)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hrec : rules.Http1.emit aR aM cB hH kK cC s1a
        (Event.Recovery from_
          (core.num.U64.wrapping_add s1a.rules.first (UScalar.cast .U64 s1a.rules.pending))
          s1a.history.pipelined
          (if s1a.history.pipelined then !s1a.history.last_complete_closed else false)
          s1a.history.last_complete_closed) = ok s1)
      (tail : CloseTail aR aM cB hH kK cC s1 s')

/-- Two-way effect lemma for `rules.Http1.close`. -/
theorem close_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.close aR aM cB hH kK cC s = ok s' ↔ CloseRun aR aM cB hH kK cC s s' := by
  unfold rules.Http1.close
  constructor
  · intro h
    ok_simp h
    obtain ⟨s1, h1, h⟩ := h
    obtain ⟨s2, hclear, h⟩ := h
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨s3, hsend, hemit⟩ := h
    have htail : CloseTail aR aM cB hH kK cC s1 s' :=
      { s2 := s2, hclear := hclear, r := r, hr := hr, s3 := s3, hsend := hsend, hemit := hemit }
    cases hsrv : s.server with
    | true =>
      rw [hsrv] at h1; simp only [↓reduceIte, ok_eq_ok] at h1; subst h1
      exact .server hsrv htail
    | false =>
      rw [hsrv] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      ok_simp h1
      obtain ⟨s1a, hcan, h1⟩ := h1
      obtain ⟨r_rd, h1⟩ := h1
      obtain ⟨b_rd, hbrd, h1⟩ := h1
      have hrb : r_rd = s1a.read ∧ b_rd = readIsBody s1a.read := by
        unfold readIsBody
        cases hr0 : s1a.read <;> rw [hr0] at hbrd <;>
          simp only [ok_eq_ok, Prod.mk.injEq] at hbrd <;> exact ⟨hbrd.1.symm, hbrd.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hrb
      obtain ⟨first, hfirst, h1⟩ := h1
      rw [Http1EngineRules.rules_first_eq, ok_eq_ok] at hfirst; subst hfirst
      obtain ⟨from_, hfrom, h1⟩ := h1
      obtain ⟨pend, hpend, h1⟩ := h1
      rw [Http1EngineRules.rules_pending_eq, ok_eq_ok] at hpend; subst hpend
      obtain ⟨i1, hi1, h1⟩ := h1
      simp only [lift, ok_eq_ok] at hi1; subst hi1
      obtain ⟨i2, hi2, h1⟩ := h1
      simp only [lift, ok_eq_ok] at hi2; subst hi2
      obtain ⟨b2, hb2, h1⟩ := h1
      have hb2' : b2 = (if s1a.history.pipelined then !s1a.history.last_complete_closed else false) := by
        cases e : s1a.history.pipelined <;> rw [e] at hb2 <;>
          cases e2 : s1a.history.last_complete_closed <;> rw [e2] at hb2 <;>
          simp at hb2 ⊢ <;> exact hb2
      subst hb2'
      have hs1a_eq : ({ s1a with read := s1a.read } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s1a := rfl
      rw [hs1a_eq] at h1
      exact .client hsrv s1a hcan from_ hfrom s1 h1 htail
  · intro h
    cases h with
    | server hsrv tail =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = a := fun _ _ => by simp [hsrv]
      rw [hite]; simp only [bind_ok]; rw [tail.hclear]; simp only [bind_ok]
      rw [tail.hr]; simp only [bind_ok]; rw [tail.hsend]; simp only [bind_ok]; exact tail.hemit
    | client hsrv s1a hcan from_ hfrom s1 hrec tail =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hsrv]
      have hb2 : (if s1a.history.pipelined = true then ok (decide ¬s1a.history.last_complete_closed = true) else ok false) =
          ok (if s1a.history.pipelined then !s1a.history.last_complete_closed else false) := by
        cases s1a.history.pipelined <;> cases s1a.history.last_complete_closed <;> rfl
      have hs1a_r : ∀ r, r = s1a.read →
          ({ s1a with read := r } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s1a :=
        fun r hr => by subst hr; rfl
      rw [hite]
      cases hr0 : s1a.read <;> (
        have hfrom' := hfrom
        simp only [hr0, readIsBody] at hfrom'
        conv_lhs =>
          arg 1
          rw [hcan]; simp only [bind_ok, hr0, uncurry_apply_pair]
          rw [Http1EngineRules.rules_first_eq]; simp +zeta only [bind_ok]
          rw [hfrom']; simp only [bind_ok]
          rw [Http1EngineRules.rules_pending_eq]; simp only [bind_ok, lift]
          rw [hb2]; simp only [bind_ok, hs1a_r _ hr0.symm]
          rw [hrec]
        simp only [bind_ok]; rw [tail.hclear]; simp only [bind_ok]
        rw [tail.hr]; simp only [bind_ok]; rw [tail.hsend]; simp only [bind_ok]; exact tail.hemit)

/-- Postcondition of `rules.Http1.close`. -/
structure ClosePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : connection.Rules.close s.rules = ok s'.rules
  read : s'.read = .Ended
  write : s'.write = .Ended
  not_live : s'.connection.live = false
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e

private theorem close_tail_post {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (sc1 : SameCore s s1) {es1 : List (Event B)} (hp1 : Pushed s.user s1.user es1)
    (hb1 : ∀ e ∈ es1, QuietEvt e) (tail : CloseTail aR aM cB hH kK cC s1 s') :
    ClosePost s s' := by
  have hc := clear_pending_core aR aM cB hH kK cC _ tail.s2 tail.hclear
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC _ _ tail.s3 tail.hsend
  obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC tail.s3 _ s' tail.hemit
  have hpush : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
    have hp13 : Pushed s.user tail.s3.user es1 := by rw [hu3, hc.user]; exact hp1
    rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
    · refine ⟨es1 ++ [Event.Closed], hp13.trans hp4, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hb1 e he
      · simp at he; subst he; simp [QuietEvt, Benign]
    · exact ⟨es1, by simpa using hp13.trans hp4, hb1⟩
  exact {
    server := sc4.server.trans (sc3.server.trans (hc.server.trans sc1.server))
    config := sc4.config.trans (sc3.config.trans (hc.config.trans sc1.config))
    rules := by rw [sc4.rules, sc3.rules]; exact (hc.rules.trans sc1.rules) ▸ tail.hr
    read := sc4.read.trans (sc3.read.trans hc.read)
    write := sc4.write.trans (sc3.write.trans hc.write)
    not_live := by rw [sc4.connection, sc3.connection, hc.connection]
    decoder := sc4.decoder.trans (sc3.decoder.trans (hc.decoder.trans sc1.decoder))
    reading := sc4.reading.trans (sc3.reading.trans (hc.reading.trans sc1.reading))
    segment := sc4.segment.trans (sc3.segment.trans (hc.segment.trans sc1.segment))
    carry := sc4.carry.trans (sc3.carry.trans (hc.carry.trans sc1.carry))
    below := sc4.below.trans (sc3.below.trans (hc.below.trans sc1.below))
    user_quiet := hpush
  }

theorem close_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.close aR aM cB hH kK cC s) fun s' => ClosePost s s' := by
  intro s' h
  cases (close_iff aR aM cB hH kK cC s s').mp h with
  | server _ tail =>
    exact close_tail_post aR aM cB hH kK cC (SameCore.refl s) (Pushed.refl _) (by simp) tail
  | client _ s1a hcan _ _ s1 hrec tail =>
    obtain ⟨sc1a, hu1a⟩ := cancel_requests_core aR aM cB hH kK cC s s1a hcan
    obtain ⟨sc1b, hp1b⟩ := emit_core aR aM cB hH kK cC s1a _ s1 hrec
    have hsc : SameCore s s1 := sc1a.trans sc1b
    rcases hp1b with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact close_tail_post aR aM cB hH kK cC hsc (hu1a ▸ hp) (by simp [QuietEvt, Benign]) tail
    · exact close_tail_post aR aM cB hH kK cC hsc (hu1a ▸ hp) (by simp) tail

end Http1EngineRuns
