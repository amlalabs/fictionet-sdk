module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_client_interim
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_interim` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientInterimEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure `After.Close` check for `rules.Http1.client_interim`. -/
def afterIsClose : fictionet_proto_http1.http1.head.After → Bool
  | .Close => true
  | _ => false

/-- Optional `BodyMayProceed` step in `rules.Http1.client_interim` on 100 Continue. -/
def clientInterimProceed (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (status : U16) (num : U64) : Result (Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  if status = 100#u16 then
    match s.write with
    | .Ready => ok s
    | .Body w =>
      if w.number = num then
        rules.Http1.emit aR aM cB hH kK cC
          { s with write := .Body { w with waiting := none } } (Event.BodyMayProceed num)
      else ok s
    | .Ended => ok s
  else ok s

/-- Exact branch relation for `rules.Http1.client_interim`. -/
inductive ClientInterimRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (status : U16) (modern close faulty : Bool)
    (after : fictionet_proto_http1.http1.head.After) : Prop where
  | closing
      (num : U64) (effVal : U16)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (hnum : connection.Rules.impl.first s.rules = ok num)
      (hs1 : clientInterimProceed aR aM cB hH kK cC s status num = ok s1)
      (hact : rules.Http1.active aR aM cB hH kK cC s1 = ok s2)
      (hint : connection.Rules.interim_received s2.rules ((close || afterIsClose after) || faulty) = ok r)
      (heff : rules.effective_status status = ok effVal)
      (he3 : rules.Http1.emit aR aM cB hH kK cC
        { s2 with rules := r, connection := { s2.connection with peer11 := s2.connection.peer11 || modern } }
        (Event.Interim num status effVal) = ok s3)
      (hfc : (faulty || close) = true)
      (he4 : rules.Http1.emit aR aM cB hH kK cC
        { s3 with history := { s3.history with last_complete_closed := close } }
        (Event.Error num Error.Incomplete) = ok s4)
      (hcl : rules.Http1.close aR aM cB hH kK cC s4 = ok s')
  | stay
      (num : U64) (effVal : U16)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (hnum : connection.Rules.impl.first s.rules = ok num)
      (hs1 : clientInterimProceed aR aM cB hH kK cC s status num = ok s1)
      (hact : rules.Http1.active aR aM cB hH kK cC s1 = ok s2)
      (hint : connection.Rules.interim_received s2.rules ((close || afterIsClose after) || faulty) = ok r)
      (heff : rules.effective_status status = ok effVal)
      (he3 : rules.Http1.emit aR aM cB hH kK cC
        { s2 with rules := r, connection := { s2.connection with peer11 := s2.connection.peer11 || modern } }
        (Event.Interim num status effVal) = ok s')
      (hfc : (faulty || close) = false)

/-- Exact two-way effect lemma for `rules.Http1.client_interim`. -/
theorem client_interim_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (status : U16) (modern close faulty : Bool)
    (after : fictionet_proto_http1.http1.head.After) :
    rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after = ok s' ↔
    ClientInterimRun aR aM cB hH kK cC s s' status modern close faulty after := by
  constructor
  · intro h
    unfold rules.Http1.client_interim at h
    ok_simp h
    obtain ⟨ends, hends, h⟩ := h
    have he : ends = afterIsClose after := by
      cases after <;> exact (ok_eq_ok.mp hends).symm
    subst he
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨s1, hs1, h⟩ := h
    have hs1' : clientInterimProceed aR aM cB hH kK cC s status num = ok s1 := by
      unfold clientInterimProceed
      by_cases h100 : status = 100#u16
      · simp only [h100, ↓reduceIte] at hs1 ⊢
        cases hw : s.write <;> rw [hw] at hs1 <;> exact hs1
      · simp only [h100, ↓reduceIte] at hs1 ⊢; exact hs1
    obtain ⟨s2, hact, h⟩ := h
    obtain ⟨r, hint, h⟩ := h
    obtain ⟨effVal, heff, h⟩ := h
    obtain ⟨s3, he3, h⟩ := h
    cases hfc : (faulty || close) with
    | true =>
      rw [hfc] at h; simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨s4, he4, hcl⟩ := h
      exact .closing num effVal s1 s2 s3 s4 r hnum hs1' hact hint heff he3 hfc he4 hcl
    | false =>
      rw [hfc] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h; subst h
      exact .stay num effVal s1 s2 r hnum hs1' hact hint heff he3 hfc
  · intro h
    unfold rules.Http1.client_interim
    cases h with
    | closing num effVal s1 s2 s3 s4 r hnum hs1 hact hint heff he3 hfc he4 hcl =>
      cases after <;> (
        simp only [afterIsClose] at hint
        simp only [bind_ok]; rw [hnum]; simp only [bind_ok]
        unfold clientInterimProceed at hs1
        by_cases h100 : status = 100#u16
        · rw [h100] at heff he3
          simp only [h100, ↓reduceIte] at hs1 ⊢
          cases hw : s.write with
          | Ready | Ended =>
            rw [hw] at hs1; rw [ok_eq_ok] at hs1; subst hs1
            simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
            rw [heff]; simp only [bind_ok]; rw [he3]; simp only [bind_ok, hfc, ↓reduceIte]
            rw [he4]; simp only [bind_ok]; exact hcl
          | Body w =>
            rw [hw] at hs1; dsimp only at hs1
            by_cases hwn : w.number = num
            · simp only [hwn, ↓reduceIte] at hs1 ⊢
              rw [hs1]; simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
              rw [heff]; simp only [bind_ok]; rw [he3]; simp only [bind_ok, hfc, ↓reduceIte]
              rw [he4]; simp only [bind_ok]; exact hcl
            · simp only [hwn, ↓reduceIte, ok_eq_ok] at hs1 ⊢; subst hs1
              simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
              rw [heff]; simp only [bind_ok]; rw [he3]; simp only [bind_ok, hfc, ↓reduceIte]
              rw [he4]; simp only [bind_ok]; exact hcl
        · simp only [h100, ↓reduceIte, ok_eq_ok] at hs1 ⊢; subst hs1
          simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
          rw [heff]; simp only [bind_ok]; rw [he3]; simp only [bind_ok, hfc, ↓reduceIte]
          rw [he4]; simp only [bind_ok]; exact hcl)
    | stay num effVal s1 s2 r hnum hs1 hact hint heff he3 hfc =>
      cases after <;> (
        simp only [afterIsClose] at hint
        simp only [bind_ok]; rw [hnum]; simp only [bind_ok]
        unfold clientInterimProceed at hs1
        by_cases h100 : status = 100#u16
        · rw [h100] at heff he3
          simp only [h100, ↓reduceIte] at hs1 ⊢
          cases hw : s.write with
          | Ready | Ended =>
            rw [hw] at hs1; rw [ok_eq_ok] at hs1; subst hs1
            simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
            rw [heff]; simp only [bind_ok]; rw [he3]; simp [hfc]
          | Body w =>
            rw [hw] at hs1; dsimp only at hs1
            by_cases hwn : w.number = num
            · simp only [hwn, ↓reduceIte] at hs1 ⊢
              rw [hs1]; simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
              rw [heff]; simp only [bind_ok]; rw [he3]; simp [hfc]
            · simp only [hwn, ↓reduceIte, ok_eq_ok] at hs1 ⊢; subst hs1
              simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
              rw [heff]; simp only [bind_ok]; rw [he3]; simp [hfc]
        · simp only [h100, ↓reduceIte, ok_eq_ok] at hs1 ⊢; subst hs1
          simp only [bind_ok]; rw [hact]; simp only [bind_ok]; rw [hint]; simp only [bind_ok]
          rw [heff]; simp only [bind_ok]; rw [he3]; simp [hfc])

/-- Postcondition of `response_head` on a 1xx interim response (status ≠ 101). -/
structure ClientInterimPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  status_ne_101 : s.decoder.response.status ≠ 101#u16
  status_1xx : 100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199
  modern : Bool
  faulty : Bool
  faulty_iff : faulty = true ↔
    (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0)
  ends : Bool
  ends_iff : ends = true ↔ s.decoder.response.after = .Close
  r_int : connection.Rules PENDING
  interim_recv : connection.Rules.interim_received s.rules
    ((s.decoder.response.connection_close || ends) || faulty) = ok r_int
  s3 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core_s3 : SameCore
    { s with rules := r_int, write := s3.write,
             connection := { s.connection with peer11 := s.connection.peer11 || modern } } s3
  push_s3 : ClientHeadPush s s3 none (some s.decoder.response.status)
  push_s3_benign : ∀ e ∈ push_s3.es, Benign e
  on_close : (faulty || s.decoder.response.connection_close) = true →
    Nonempty (ClientPreClosePost aR aM cB hH kK cC s3 s')
  on_stay : (faulty || s.decoder.response.connection_close) = false → s' = s3

private theorem client_interim_prefix
    (s s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (num : U64) (status effVal : U16) (modern close faulty : Bool)
    (after : fictionet_proto_http1.http1.head.After) (r_int : connection.Rules PENDING)
    (hs1 : clientInterimProceed aR aM cB hH kK cC s status num = ok s1)
    (hact : rules.Http1.active aR aM cB hH kK cC s1 = ok s2)
    (hint : connection.Rules.interim_received s2.rules ((close || afterIsClose after) || faulty) = ok r_int)
    (he3 : rules.Http1.emit aR aM cB hH kK cC
      { s2 with rules := r_int, connection := { s2.connection with peer11 := s2.connection.peer11 || modern } }
      (Event.Interim num status effVal) = ok s3) :
    connection.Rules.interim_received s.rules ((close || afterIsClose after) || faulty) = ok r_int ∧
    SameCore { s with rules := r_int, write := s3.write,
                      connection := { s.connection with peer11 := s.connection.peer11 || modern } } s3 ∧
    ∃ p : ClientHeadPush s s3 none (some status), ∀ e ∈ p.es, Benign e := by
  have hs1_c : SameCore { s with write := s1.write } s1 ∧
      ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, QuietEvt e := by
    unfold clientInterimProceed at hs1
    split at hs1
    · cases hw : s.write with
      | Ready | Ended =>
        rw [hw] at hs1; ok_simp hs1; subst hs1
        exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
      | Body wb =>
        rw [hw] at hs1; dsimp only at hs1
        split at hs1
        · obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s1 hs1
          refine ⟨{ server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
                    write := rfl, connection := sc.connection, decoder := sc.decoder,
                    reading := sc.reading, segment := sc.segment, carry := sc.carry,
                    below := sc.below, exchanges := sc.exchanges,
                    oldest := sc.oldest, handoff := sc.handoff }, ?_⟩
          rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
          · exact ⟨_, hp, by simp [QuietEvt, Benign]⟩
          · exact ⟨[], hp, by simp⟩
        · ok_simp hs1; subst hs1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    · ok_simp hs1; subst hs1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
  obtain ⟨sc1, es1, hp1, hb1⟩ := hs1_c
  obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC s1 s2 hact
  obtain ⟨sc3, hp3⟩ := emit_core aR aM cB hH kK cC _ _ s3 he3
  refine ⟨by rw [← sc1.rules, ← sc2.rules]; exact hint,
    { server := sc3.server.trans (sc2.server.trans sc1.server)
      config := sc3.config.trans (sc2.config.trans sc1.config)
      rules := sc3.rules, read := sc3.read.trans (sc2.read.trans sc1.read), write := rfl
      connection := by rw [sc3.connection]; dsimp only; rw [sc2.connection, sc1.connection]
      decoder := sc3.decoder.trans (sc2.decoder.trans sc1.decoder)
      reading := sc3.reading.trans (sc2.reading.trans sc1.reading)
      segment := sc3.segment.trans (sc2.segment.trans sc1.segment)
      carry := sc3.carry.trans (sc2.carry.trans sc1.carry)
      below := sc3.below.trans (sc2.below.trans sc1.below)
      exchanges := sc3.exchanges.trans (sc2.exchanges.trans sc1.exchanges)
      oldest := sc3.oldest.trans (sc2.oldest.trans sc1.oldest)
      handoff := sc3.handoff.trans (sc2.handoff.trans sc1.handoff) }, ?_⟩
  have hp12 : Pushed s.user s2.user es1 := hu2 ▸ hp1
  rcases hp3 with ⟨-, hp3⟩ | ⟨-, hp3⟩
  · refine ⟨{ es := es1 ++ [Event.Interim num status effVal],
              pushed := hp12.trans hp3,
              on_resp := fun _ _ _ hm => ?_, on_interim := fun _ _ _ hm => ?_ }, fun e he => ?_⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact False.elim (noRespEvt_of_quiet (hb1 _ h1))
      · simp at h2
    · rcases List.mem_append.mp hm with h1 | h2
      · exact False.elim (noRespEvt_of_quiet (hb1 _ h1))
      · simp at h2; exact congrArg some h2.2.1.symm
    · rcases List.mem_append.mp he with h1 | h2
      · exact (hb1 _ h1).1
      · simp at h2; subst h2; simp [Benign]
  · exact ⟨{ es := es1, pushed := by simpa using hp12.trans hp3,
             on_resp := fun _ _ _ hm => False.elim (noRespEvt_of_quiet (hb1 _ hm)),
             on_interim := fun _ _ _ hm => False.elim (noRespEvt_of_quiet (hb1 _ hm)) },
           fun e he => (hb1 _ he).1⟩

theorem client_interim_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (modern faulty : Bool)
    (hne101 : s.decoder.response.status ≠ 101#u16)
    (h1xx : 100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199)
    (hfaulty : faulty = true ↔
      (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0))
    (h : rules.Http1.client_interim aR aM cB hH kK cC s s.decoder.response.status
      modern s.decoder.response.connection_close faulty s.decoder.response.after = ok s') :
    Nonempty (ClientInterimPost aR aM cB hH kK cC s s') := by
  have hends_iff : afterIsClose s.decoder.response.after = true ↔
      s.decoder.response.after = .Close := by
    cases s.decoder.response.after <;> simp [afterIsClose]
  cases (client_interim_iff aR aM cB hH kK cC s s' s.decoder.response.status modern
      s.decoder.response.connection_close faulty s.decoder.response.after).mp h with
  | closing num effVal s1 s2 s3 s4 r_int _ hs1 hact hint _ he3 hfc he4 hcl =>
    obtain ⟨hint', hcore_s3, ps3, hps3_b⟩ :=
      client_interim_prefix aR aM cB hH kK cC s s1 s2 s3 num s.decoder.response.status effVal
        modern s.decoder.response.connection_close faulty s.decoder.response.after r_int hs1 hact hint he3
    obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC _ _ s4 he4
    have sc4' : SameCore s3 s4 := {
      server := sc4.server, config := sc4.config, rules := sc4.rules, read := sc4.read
      write := sc4.write, connection := sc4.connection, decoder := sc4.decoder
      reading := sc4.reading, segment := sc4.segment, carry := sc4.carry, below := sc4.below
      exchanges := sc4.exchanges, oldest := sc4.oldest, handoff := sc4.handoff
    }
    have hup4 : ∃ es, Pushed s3.user s4.user es ∧ ∀ e ∈ es, NoRespEvt e := by
      rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
      · exact ⟨_, hp4, by simp [NoRespEvt]⟩
      · exact ⟨[], hp4, by simp⟩
    have hunh4 : ∃ es, Pushed s3.user s4.user es ∧
        ∀ e ∈ es, Benign e ∨ ∃ n, e = Event.Error n Error.Incomplete := by
      rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
      · exact ⟨_, hp4, fun e he => by simp at he; subst he; exact Or.inr ⟨_, rfl⟩⟩
      · exact ⟨[], hp4, by simp⟩
    refine ⟨{
      status_ne_101 := hne101, status_1xx := h1xx, modern := modern, faulty := faulty
      faulty_iff := hfaulty, ends := afterIsClose s.decoder.response.after, ends_iff := hends_iff
      r_int := r_int, interim_recv := hint', s3 := s3, core_s3 := hcore_s3
      push_s3 := ps3, push_s3_benign := hps3_b
      on_close := fun _ => ⟨{ mid := s4, core := sc4', close := hcl,
                              user_push := hup4, user_non_head := hunh4 }⟩
      on_stay := fun hf => by rw [hfc] at hf; cases hf
    }⟩
  | stay num effVal s1 s2 r_int _ hs1 hact hint _ he3 hfc =>
    obtain ⟨hint', hcore_s3, ps3, hps3_b⟩ :=
      client_interim_prefix aR aM cB hH kK cC s s1 s2 s' num s.decoder.response.status effVal
        modern s.decoder.response.connection_close faulty s.decoder.response.after r_int hs1 hact hint he3
    exact ⟨{
      status_ne_101 := hne101, status_1xx := h1xx, modern := modern, faulty := faulty
      faulty_iff := hfaulty, ends := afterIsClose s.decoder.response.after, ends_iff := hends_iff
      r_int := r_int, interim_recv := hint', s3 := s', core_s3 := hcore_s3
      push_s3 := ps3, push_s3_benign := hps3_b
      on_close := fun ht => by rw [hfc] at ht; cases ht
      on_stay := fun _ => rfl
    }⟩

end ClientInterimEffect

end Http1EngineRuns
