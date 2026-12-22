module
public import Http1Engine.Effect.Http1.CancelRequests
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_stop_body
@[expose] public section

/-! # Effect lemma for `rules.Http1.stop_body` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok Pushed Benign ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.stop_body`. -/
inductive StopBodyRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | ready (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hcan : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok s1)
      (hw : s1.write = .Ready) (hs' : s' = s1)
  | body (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hcan : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok s1)
      (w : Sending) (hw : s1.write = .Body w)
      (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hsend : rules.Http1.send aR aM cB hH kK cC { s1 with write := .Ended } Wire.Finish = ok s2)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s2 (Event.StoppedBody w.number) = ok s')
  | ended (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hcan : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok s1)
      (hw : s1.write = .Ended) (hs' : s' = s1)

/-- Two-way effect lemma for `rules.Http1.stop_body`. -/
theorem stop_body_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.stop_body aR aM cB hH kK cC s = ok s' ↔
      StopBodyRun aR aM cB hH kK cC s s' := by
  unfold rules.Http1.stop_body
  constructor
  · intro h
    ok_simp h
    obtain ⟨s1, hcan, h⟩ := h
    cases hw : s1.write with
    | Ready => rw [hw] at h; exact .ready s1 hcan hw (ok_eq_ok.mp h).symm
    | Body w =>
      rw [hw] at h
      ok_simp h
      obtain ⟨s2, hsend, hemit⟩ := h
      exact .body s1 hcan w hw s2 hsend hemit
    | Ended => rw [hw] at h; exact .ended s1 hcan hw (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | ready s1 hcan hw hs' => simp [hcan, hw, hs']
    | body s1 hcan w hw s2 hsend hemit => simp [hcan, hw, hsend, hemit]
    | ended s1 hcan hw hs' => simp [hcan, hw, hs']

/-- Postcondition of `rules.Http1.stop_body`. -/
structure StopBodyPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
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
  handoff : s'.pending_handoff = s.pending_handoff
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e
  user_len_le : s'.user.len.val ≤ s.user.len.val + 1

theorem stop_body_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.stop_body aR aM cB hH kK cC s) fun s' => StopBodyPost s s' := by
  intro s' h
  cases (stop_body_iff aR aM cB hH kK cC s s').mp h with
  | ready s1 hcan _ hs' | ended s1 hcan _ hs' =>
    subst hs'
    obtain ⟨sc1, hu1⟩ := cancel_requests_core aR aM cB hH kK cC s s' hcan
    exact {
      server := sc1.server, config := sc1.config, rules := sc1.rules, read := sc1.read,
      connection := sc1.connection, decoder := sc1.decoder, reading := sc1.reading,
      segment := sc1.segment, carry := sc1.carry, below := sc1.below,
      exchanges := sc1.exchanges, oldest := sc1.oldest, handoff := sc1.handoff,
      user_quiet := ⟨[], hu1 ▸ Pushed.refl _, by simp⟩
      user_len_le := by rw [hu1]; omega
    }
  | body s1 hcan w _ s2 hsend hemit =>
    obtain ⟨sc1, hu1⟩ := cancel_requests_core aR aM cB hH kK cC s s1 hcan
    obtain ⟨sc2, hu2⟩ := send_core aR aM cB hH kK cC _ _ s2 hsend
    obtain ⟨sc3, hp3⟩ := emit_core aR aM cB hH kK cC s2 _ s' hemit
    have hp : (∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e) ∧
        s'.user.len.val ≤ s.user.len.val + 1 := by
      rcases hp3 with ⟨-, hp3⟩ | ⟨-, hp3⟩
      · have hlen := hp3.len; rw [hu2, hu1] at hlen
        exact ⟨⟨_, (hu1 ▸ hu2 ▸ hp3), by simp [QuietEvt, Benign]⟩, by simp at hlen; omega⟩
      · have hlen := hp3.len; rw [hu2, hu1] at hlen
        exact ⟨⟨[], (hu1 ▸ hu2 ▸ hp3), by simp⟩, by simp at hlen; omega⟩
    exact {
      server := sc3.server.trans (sc2.server.trans sc1.server)
      config := sc3.config.trans (sc2.config.trans sc1.config)
      rules := sc3.rules.trans (sc2.rules.trans sc1.rules)
      read := sc3.read.trans (sc2.read.trans sc1.read)
      connection := sc3.connection.trans (sc2.connection.trans sc1.connection)
      decoder := sc3.decoder.trans (sc2.decoder.trans sc1.decoder)
      reading := sc3.reading.trans (sc2.reading.trans sc1.reading)
      segment := sc3.segment.trans (sc2.segment.trans sc1.segment)
      carry := sc3.carry.trans (sc2.carry.trans sc1.carry)
      below := sc3.below.trans (sc2.below.trans sc1.below)
      exchanges := sc3.exchanges.trans (sc2.exchanges.trans sc1.exchanges)
      oldest := sc3.oldest.trans (sc2.oldest.trans sc1.oldest)
      handoff := sc3.handoff.trans (sc2.handoff.trans sc1.handoff)
      user_quiet := hp.1
      user_len_le := hp.2
    }

end Http1EngineRuns
