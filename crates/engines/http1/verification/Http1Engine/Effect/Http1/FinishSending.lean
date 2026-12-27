module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
public import Http1Engine.Effect.Http1.HandOver
import all FictionetEngineHttp1.Groups.rules_Http1_finish_sending
@[expose] public section

/-! # Effect lemma for `rules.Http1.finish_sending` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section FinishSendingEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.finish_sending`. -/
inductive FinishSendingRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) : Prop where
  | closing
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hr : (if s1.server then ok s1.rules else connection.Rules.request_sent s1.rules w.number) = ok r)
      (hcl : w.close.closing = true)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC { s1 with rules := r } = ok s2)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s2 false = ok s')
  | ready
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hr : (if s1.server then ok s1.rules else connection.Rules.request_sent s1.rules w.number) = ok r)
      (hcl : w.close.closing = false)
      (hph : s1.pending_handoff = none)
      (hs' : s' = { s1 with write := .Ready, rules := r, pending_handoff := none })
  | handOver
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (hand : Handoff)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hr : (if s1.server then ok s1.rules else connection.Rules.request_sent s1.rules w.number) = ok r)
      (hcl : w.close.closing = false)
      (hph : s1.pending_handoff = some hand)
      (hho : rules.Http1.hand_over aR aM cB hH kK cC
        { s1 with write := .Ready, rules := r, pending_handoff := none } hand = ok s')

/-- Exact two-way effect lemma for `rules.Http1.finish_sending`. -/
theorem finish_sending_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending) :
    rules.Http1.finish_sending aR aM cB hH kK cC s w = ok s' ↔
    FinishSendingRun aR aM cB hH kK cC s s' w := by
  constructor
  · intro h
    unfold rules.Http1.finish_sending at h
    ok_simp h
    obtain ⟨s1, hact, h⟩ := h
    obtain ⟨r, h⟩ := h
    obtain ⟨w1, hrw, h⟩ := h
    have hr : (if s1.server then ok s1.rules else connection.Rules.request_sent s1.rules w.number) = ok r ∧
        w1 = w := by
      cases hs1 : s1.server <;> rw [hs1] at hrw
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrw ⊢
        ok_simp hrw; obtain ⟨r1, hr1, hp⟩ := hrw
        simp only [Prod.mk.injEq] at hp; exact ⟨hp.1 ▸ hr1, hp.2.symm⟩
      · simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hrw ⊢
        exact ⟨hrw.1, hrw.2.symm⟩
    obtain ⟨hr, hw1⟩ := hr
    rw [hw1] at h
    cases hcl : w.close.closing with
    | true =>
      rw [hcl] at h; simp only [↓reduceIte] at h
      ok_simp h; obtain ⟨s2, hhc, hfc⟩ := h
      exact .closing s1 s2 r hact hr hcl hhc hfc
    | false =>
      rw [hcl] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hph : s1.pending_handoff with
      | none =>
        simp only [hph, core.option.Option.take, uncurry_apply_pair, ok_eq_ok] at h
        exact .ready s1 r hact hr hcl hph h.symm
      | some hand =>
        simp only [hph, core.option.Option.take, uncurry_apply_pair] at h
        exact .handOver s1 r hand hact hr hcl hph h
  · intro h
    unfold rules.Http1.finish_sending
    have hstep : ∀ (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING),
        (if s1.server then ok s1.rules else connection.Rules.request_sent s1.rules w.number) = ok r →
        (if s1.server = true then ok (s1.rules, w) else do let r1 ← connection.Rules.request_sent s1.rules w.number; ok (r1, w)) =
        ok (r, w) := by
      intro s1 r hr
      cases hs1 : s1.server <;> rw [hs1] at hr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢; rw [hr]; simp only [bind_ok]
      · simp only [↓reduceIte, ok_eq_ok] at hr ⊢; rw [hr]
    cases h with
    | closing s1 s2 r hact hr hcl hhc hfc =>
      rw [hact]; simp only [bind_ok]; rw [hstep s1 r hr]
      simp only [bind_ok, uncurry_apply_pair, hcl, ↓reduceIte]
      rw [hhc]; simp only [bind_ok]; exact hfc
    | ready s1 r hact hr hcl hph hs' =>
      rw [hact]; simp only [bind_ok]; rw [hstep s1 r hr]
      simp [hcl, hph, core.option.Option.take, hs']
    | handOver s1 r hand hact hr hcl hph hho =>
      rw [hact]; simp only [bind_ok]; rw [hstep s1 r hr]
      simp only [bind_ok, uncurry_apply_pair, hcl, Bool.false_eq_true, ↓reduceIte, hph, core.option.Option.take]
      exact hho

/-- Fields always kept by `finish_sending`. -/
structure FinishSendingBase (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below

/-- Closing branch of `finish_sending` that stopped at `half_close`. -/
structure FinishHalfClosed (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r1 : connection.Rules PENDING) : Prop where
  rules : connection.Rules.half_close r1 = ok s'.rules
  read : s'.read = .Discard ∨ s'.read = .Ended
  write : s'.write = .Ended
  connection : s'.connection = s.connection
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff

/-- Closing branch of `finish_sending` that ran `half_close` then `close`. -/
structure FinishClosed (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r1 r2 : connection.Rules PENDING) : Prop where
  half_close : connection.Rules.half_close r1 = ok r2
  close : connection.Rules.close r2 = ok s'.rules
  read : s'.read = .Ended
  write : s'.write = .Ended
  not_live : s'.connection.live = false
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e

/-- Non-closing branch of `finish_sending` returning to `Write.Ready`. -/
structure FinishReady (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r1 : connection.Rules PENDING) : Prop where
  rules : s'.rules = r1
  read : s'.read = s.read
  write : s'.write = .Ready
  connection : s'.connection = s.connection
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  user : s'.user = s.user
  handoff : s'.pending_handoff = none

/-- Non-closing branch of `finish_sending` completing a pending handoff. -/
structure FinishHandedOver (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r1 : connection.Rules PENDING) : Prop where
  had_handoff : s.pending_handoff ≠ none
  rules : connection.Rules.end_requests r1 = ok s'.rules
  read : s'.read = s.read
  not_live : s'.connection.live = false
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e

/-- Case split of `finish_sending` after updating `r1`. -/
inductive FinishSendingOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) (r1 : connection.Rules PENDING) : Prop where
  | halfClosed (hcl : w.close.closing = true) (h : FinishHalfClosed s s' r1)
  | closed (hcl : w.close.closing = true) (r2 : connection.Rules PENDING)
      (h : FinishClosed s s' r1 r2)
  | ready (hcl : w.close.closing = false) (h : FinishReady s s' r1)
  | handedOver (hcl : w.close.closing = false) (h : FinishHandedOver s s' r1)

/-- Postcondition of `rules.Http1.finish_sending`. -/
structure FinishSendingPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) (r1 : connection.Rules PENDING) : Prop where
  base : FinishSendingBase s s'
  rules_req : (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) = ok r1
  outcome : FinishSendingOutcome s s' w r1

theorem finish_sending_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending) :
    Ok (rules.Http1.finish_sending aR aM cB hH kK cC s w) fun s' =>
      ∃ r1, FinishSendingPost s s' w r1 := by
  intro s' h
  cases (finish_sending_iff aR aM cB hH kK cC s s' w).mp h with
  | closing s1 s2 r1 hact hr hcl hhc hfc =>
    obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 hact
    have hr1' : (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) = ok r1 := by
      rw [← sc1.server, ← sc1.rules]; exact hr
    have hc := half_close_core aR aM cB hH kK cC _ s2 hhc
    rcases finish_closure_core aR aM cB hH kK cC s2 s' hfc with rfl | hfc'
    · exact ⟨r1, {
        base := { server := hc.server.trans sc1.server, config := hc.config.trans sc1.config,
                  decoder := hc.decoder.trans sc1.decoder, reading := hc.reading.trans sc1.reading,
                  segment := hc.segment.trans sc1.segment, carry := hc.carry.trans sc1.carry,
                  below := hc.below.trans sc1.below }
        rules_req := hr1'
        outcome := .halfClosed hcl {
          rules := hc.rules, read := hc.read, write := hc.write,
          connection := hc.connection.trans sc1.connection,
          exchanges := hc.exchanges.trans sc1.exchanges, oldest := hc.oldest.trans sc1.oldest,
          user := hc.user.trans hu1, handoff := hc.handoff.trans sc1.handoff
        }
      }⟩
    · exact ⟨r1, {
        base := { server := hfc'.server.trans (hc.server.trans sc1.server),
                  config := hfc'.config.trans (hc.config.trans sc1.config),
                  decoder := hfc'.decoder.trans (hc.decoder.trans sc1.decoder),
                  reading := hfc'.reading.trans (hc.reading.trans sc1.reading),
                  segment := hfc'.segment.trans (hc.segment.trans sc1.segment),
                  carry := hfc'.carry.trans (hc.carry.trans sc1.carry),
                  below := hfc'.below.trans (hc.below.trans sc1.below) }
        rules_req := hr1'
        outcome := .closed hcl s2.rules {
          half_close := hc.rules, close := hfc'.rules, read := hfc'.read, write := hfc'.write,
          not_live := hfc'.not_live,
          user_quiet := by
            obtain ⟨es, hp, hb⟩ := hfc'.user_quiet
            exact ⟨es, (hc.user.trans hu1) ▸ hp, hb⟩
        }
      }⟩
  | ready s1 r1 hact hr hcl _ hs' =>
    obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 hact
    have hr1' : (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) = ok r1 := by
      rw [← sc1.server, ← sc1.rules]; exact hr
    subst hs'
    exact ⟨r1, {
      base := { server := sc1.server, config := sc1.config, decoder := sc1.decoder,
                reading := sc1.reading, segment := sc1.segment, carry := sc1.carry,
                below := sc1.below }
      rules_req := hr1'
      outcome := .ready hcl {
        rules := rfl, read := sc1.read, write := rfl, connection := sc1.connection,
        exchanges := sc1.exchanges, oldest := sc1.oldest, user := hu1, handoff := rfl
      }
    }⟩
  | handOver s1 r1 hand hact hr hcl hph hho =>
    obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 hact
    have hr1' : (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) = ok r1 := by
      rw [← sc1.server, ← sc1.rules]; exact hr
    have hho' := hand_over_core aR aM cB hH kK cC _ hand s' hho
    have hne : s.pending_handoff ≠ none := by rw [← sc1.handoff, hph]; simp
    exact ⟨r1, {
      base := { server := hho'.server.trans sc1.server, config := hho'.config.trans sc1.config,
                decoder := hho'.decoder.trans sc1.decoder, reading := hho'.reading.trans sc1.reading,
                segment := hho'.segment.trans sc1.segment, carry := hho'.carry.trans sc1.carry,
                below := hho'.below.trans sc1.below }
      rules_req := hr1'
      outcome := .handedOver hcl {
        had_handoff := hne, rules := hho'.rules, read := hho'.read.trans sc1.read,
        not_live := hho'.not_live,
        user_quiet := by
          obtain ⟨es, hp, hb⟩ := hho'.user_quiet
          exact ⟨es, hu1 ▸ hp, hb⟩
      }
    }⟩

end FinishSendingEffect

end Http1EngineRuns
