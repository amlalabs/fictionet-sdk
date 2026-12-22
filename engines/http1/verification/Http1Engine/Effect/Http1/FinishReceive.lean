module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Rules.StopRequests
public import Http1Engine.Effect.Rules.AfterRequest
public import Http1Engine.Effect.Rules.ContentEnd
import all FictionetEngineHttp1.Groups.connection_Rules_impl_stop_requests
import all FictionetEngineHttp1.Groups.rules_Http1_finish_receive
@[expose] public section

/-! # Effect lemma for `rules.Http1.finish_receive` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section FinishReceiveEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.finish_receive`. -/
inductive FinishReceiveRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize) : Prop where
  | server
      (hsrv : s.server = true) (pend : Bool) (r2 : connection.Rules PENDING) (r3 : Read)
      (hp : connection.Rules.is_pending s.rules rd.number = ok pend)
      (hce : connection.Rules.content_end s.rules rd.number = ok r2)
      (hr3 : (if r2.stop_requests then ok Read.Discard
        else if rd.after.connect then if pend then rules.after_request rd.close true else ok Read.Head
        else rules.after_request rd.close false) = ok r3)
      (hs' : (if rd.discard then ok { s with read := r3, rules := r2 }
        else rules.Http1.emit aR aM cB hH kK cC { s with read := r3, rules := r2 }
          (Event.EndMessage rd.number trailers)) = ok s')
  | clientClose
      (hcl : s.server = false) (hca : rd.after.close_after = true) (pend : Bool)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hp : connection.Rules.is_pending s.rules rd.number = ok pend)
      (hs1 : (if rd.discard then
          ok { s with read := .Ended,
                      history := { s.history with last_complete_closed := rd.after.explicit } }
        else rules.Http1.emit aR aM cB hH kK cC
          { s with read := .Ended,
                   history := { s.history with last_complete_closed := rd.after.explicit } }
          (Event.EndMessage rd.number trailers)) = ok s1)
      (hclose : rules.Http1.close aR aM cB hH kK cC s1 = ok s')
  | clientHead
      (hcl : s.server = false) (hca : rd.after.close_after = false) (pend : Bool)
      (hp : connection.Rules.is_pending s.rules rd.number = ok pend)
      (hs' : (if rd.discard then
          ok { s with read := .Head,
                      history := { s.history with last_complete_closed := rd.after.explicit } }
        else rules.Http1.emit aR aM cB hH kK cC
          { s with read := .Head,
                   history := { s.history with last_complete_closed := rd.after.explicit } }
          (Event.EndMessage rd.number trailers)) = ok s')

/-- Exact two-way effect lemma for `rules.Http1.finish_receive`. -/
theorem finish_receive_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize) :
    rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s' ↔
    FinishReceiveRun aR aM cB hH kK cC s s' rd trailers := by
  have hs1_srv : ∀ {r3 : Read} {r2 : connection.Rules PENDING} {rh : RecoveryHistory}
      {s1 : Http1 B H K C HEAD LINES PENDING USER WIRE},
      (if rd.discard then ok { s with read := r3, rules := r2, history := rh }
       else rules.Http1.emit aR aM cB hH kK cC { s with read := r3, rules := r2, history := rh }
         (Event.EndMessage rd.number trailers)) = ok s1 →
      s1.server = s.server := by
    intro r3 r2 rh s1 h1
    cases hd : rd.discard <;> rw [hd] at h1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact (emit_core aR aM cB hH kK cC _ _ s1 h1).1.server
    · simp only [↓reduceIte, ok_eq_ok] at h1; subst h1; rfl
  constructor
  · intro h
    unfold rules.Http1.finish_receive at h
    ok_simp h
    obtain ⟨pend, hp, h⟩ := h
    obtain ⟨rread, h⟩ := h
    obtain ⟨rrules, h⟩ := h
    obtain ⟨rhist, h⟩ := h
    obtain ⟨rb, hbr, h⟩ := h
    obtain ⟨s1, hs1, h⟩ := h
    have hs1s : s1.server = s.server := hs1_srv hs1
    cases hsrv : s.server with
    | true =>
      rw [hsrv] at hbr; simp only [↓reduceIte] at hbr; ok_simp hbr
      obtain ⟨r2, hce, hbr⟩ := hbr
      rw [Http1EngineRules.rules_stop_requests_eq] at hbr
      obtain ⟨bsr, hbsr, hbr⟩ := hbr
      rw [ok_eq_ok] at hbsr; subst hbsr
      obtain ⟨r3, hbr⟩ := hbr
      obtain ⟨rb1, hr3, heq⟩ := hbr
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hrb1 : rb1 = rd.after ∧
          (if r2.stop_requests then ok Read.Discard
           else if rd.after.connect then if pend then rules.after_request rd.close true else ok Read.Head
           else rules.after_request rd.close false) = ok r3 := by
        cases hsr : r2.stop_requests
        · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hr3 ⊢; ok_simp hr3
          obtain ⟨r4, hr4, heq4⟩ := hr3; simp only [Prod.mk.injEq] at heq4
          obtain ⟨rfl, rfl⟩ := heq4
          cases hc : rd.after.connect <;> simp [hc] at hr4 ⊢ <;> exact hr4
        · simp only [hsr, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hr3 ⊢
          exact ⟨hr3.2.symm, hr3.1⟩
      obtain ⟨rfl, hr3'⟩ := hrb1
      rw [hs1s, hsrv] at h
      simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      subst h
      have hsh : ({ s with read := r3, rules := r2, history := s.history } :
          Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with read := r3, rules := r2 } := rfl
      rw [hsh] at hs1
      exact .server hsrv pend r2 r3 hp hce hr3' hs1
    | false =>
      rw [hsrv] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr; ok_simp hbr
      obtain ⟨r2', hr2', heq⟩ := hbr
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsr : ({ s with read := r2', rules := s.rules, history := { s.history with last_complete_closed := rd.after.explicit } } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with read := r2', history := { s.history with last_complete_closed := rd.after.explicit } } := rfl
      rw [hsr] at hs1
      cases hca : rd.after.close_after with
      | true =>
        rw [hca] at hr2'; simp only [↓reduceIte, ok_eq_ok] at hr2'; subst hr2'
        rw [hs1s, hsrv, hca] at h
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte] at h
        exact .clientClose hsrv hca pend s1 hp hs1 h
      | false =>
        rw [hca] at hr2'; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr2'; subst hr2'
        rw [hs1s, hsrv, hca] at h
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_false, ↓reduceIte, ok_eq_ok] at h
        subst h
        exact .clientHead hsrv hca pend hp hs1
  · intro h
    unfold rules.Http1.finish_receive
    cases h with
    | server hsrv pend r2 r3 hp hce hr3 hs' =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = a := fun _ _ => by simp [hsrv]
      rw [hp]; simp only [bind_ok]; rw [hite, hce]
      simp only [bind_ok, Http1EngineRules.rules_stop_requests_eq]
      have hr3m : (if r2.stop_requests = true then ok (Read.Discard, rd.after)
          else do
            let r4 ← if rd.after.connect = true then
              if pend = true then rules.after_request rd.close rd.after.connect else ok Read.Head
              else rules.after_request rd.close rd.after.connect
            ok (r4, rd.after)) = ok (r3, rd.after) := by
        cases hsr : r2.stop_requests <;> rw [hsr] at hr3
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr3 ⊢
          cases hc : rd.after.connect <;> simp [hc] at hr3 ⊢ <;> (rw [hr3]; simp only [bind_ok])
        · simp only [↓reduceIte, ok_eq_ok] at hr3 ⊢; rw [hr3]
      rw [hr3m]; simp only [bind_ok, uncurry_apply_pair]
      have hsh : ({ s with read := r3, rules := r2, history := s.history } :
          Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with read := r3, rules := r2 } := rfl
      rw [hsh, hs']; simp only [bind_ok]
      have hs1s : s'.server = s.server := hs1_srv (hsh.symm ▸ hs')
      simp [hs1s, hsrv]
    | clientClose hcl hca pend s1 hp hs1 hclose =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hcl]
      rw [hp]; simp only [bind_ok]; rw [hite]
      simp only [hca, ↓reduceIte, bind_ok, uncurry_apply_pair]
      have hsr : ({ s with read := .Ended, rules := s.rules, history := { s.history with last_complete_closed := rd.after.explicit } } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with read := .Ended, history := { s.history with last_complete_closed := rd.after.explicit } } := rfl
      rw [hsr, hs1]; simp only [bind_ok]
      have hs1s : s1.server = s.server := hs1_srv (hsr.symm ▸ hs1)
      simp only [hs1s, hcl, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      exact hclose
    | clientHead hcl hca pend hp hs' =>
      have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hcl]
      rw [hp]; simp only [bind_ok]; rw [hite]
      simp only [hca, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      have hsr : ({ s with read := .Head, rules := s.rules, history := { s.history with last_complete_closed := rd.after.explicit } } : Http1 B H K C HEAD LINES PENDING USER WIRE) = { s with read := .Head, history := { s.history with last_complete_closed := rd.after.explicit } } := rfl
      rw [hsr, hs']; simp only [bind_ok]
      have hs1s : s'.server = s.server := hs1_srv (hsr.symm ▸ hs')
      simp [hs1s, hcl]

/-- Unified pure postcondition of `rules.Http1.finish_receive`. -/
structure FinishReceiveGeneralPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize) where
  r_next : Read
  r2 : connection.Rules PENDING
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  rules_step :
    (s.server = true ∧ connection.Rules.content_end s.rules rd.number = ok r2 ∧
      ((r_next = .Discard ∧ r2.stop_requests = true) ∨
       (r2.stop_requests = false ∧
         (r_next = .Head ∨ rules.after_request rd.close rd.after.connect = ok r_next)))) ∨
    (s.server = false ∧ r2 = s.rules ∧
      ((rd.after.close_after = true ∧ r_next = .Ended) ∨
       (rd.after.close_after = false ∧ r_next = .Head)))
  core1 : SameCore { s with read := r_next, rules := r2 } s1
  es : List (Event B)
  push1 : Pushed s.user s1.user es
  es_cases : (rd.discard = true ∧ es = []) ∨
    (rd.discard = false ∧
      ((s.user.len.val < USER.val ∧ es = [Event.EndMessage rd.number trailers]) ∨
       (USER.val ≤ s.user.len.val ∧ es = [])))
  after :
    (s.server = false ∧ rd.after.close_after = true ∧
      rules.Http1.close aR aM cB hH kK cC s1 = ok s') ∨
    ((s.server = true ∨ rd.after.close_after = false) ∧ s' = s1)

private theorem finish_receive_emit_summary
    (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) (trailers : Usize)
    (rread : Read) (rrules : connection.Rules PENDING) (rhist : RecoveryHistory)
    (hs1 : (if rd.discard then ok { s with read := rread, rules := rrules, history := rhist }
      else rules.Http1.emit aR aM cB hH kK cC { s with read := rread, rules := rrules, history := rhist }
        (Event.EndMessage rd.number trailers)) = ok s1) :
    SameCore { s with read := rread, rules := rrules } s1 ∧
    ∃ es, Pushed s.user s1.user es ∧
      ((rd.discard = true ∧ es = []) ∨
       (rd.discard = false ∧
         ((s.user.len.val < USER.val ∧ es = [Event.EndMessage rd.number trailers]) ∨
          (USER.val ≤ s.user.len.val ∧ es = [])))) := by
  cases hd : rd.discard
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC { s with read := rread, rules := rrules, history := rhist } _ s1 hs1
    have sc' : SameCore { s with read := rread, rules := rrules } s1 :=
      { server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
        write := sc.write, connection := sc.connection, decoder := sc.decoder,
        reading := sc.reading, segment := sc.segment, carry := sc.carry,
        below := sc.below, exchanges := sc.exchanges, oldest := sc.oldest, handoff := sc.handoff }
    rcases hp with ⟨hlt, hp⟩ | ⟨hge, hp⟩
    · exact ⟨sc', _, hp, Or.inr ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩⟩
    · exact ⟨sc', [], hp, Or.inr ⟨rfl, Or.inr ⟨hge, rfl⟩⟩⟩
  · simp only [hd, ↓reduceIte, ok_eq_ok] at hs1; subst hs1
    exact ⟨SameCore.of_rfl, [], Pushed.refl _, Or.inl ⟨rfl, rfl⟩⟩

theorem finish_receive_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    Nonempty (FinishReceiveGeneralPost aR aM cB hH kK cC s s' rd trailers) := by
  cases (finish_receive_iff aR aM cB hH kK cC s s' rd trailers).mp h with
  | server hsrv pend r2 r3 _ hce hr3 hs' =>
    obtain ⟨sc1, es, hp1, hes⟩ := finish_receive_emit_summary aR aM cB hH kK cC s s' rd trailers r3 r2 s.history hs'
    have hrc : (r3 = .Discard ∧ r2.stop_requests = true) ∨
        (r2.stop_requests = false ∧ (r3 = .Head ∨ rules.after_request rd.close rd.after.connect = ok r3)) := by
      cases hsr : r2.stop_requests
      · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hr3
        refine Or.inr ⟨rfl, ?_⟩
        cases hc : rd.after.connect
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr3; exact Or.inr (hc ▸ hr3)
        · simp only [hc, ↓reduceIte] at hr3
          cases pend
          · simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr3; exact Or.inl hr3.symm
          · simp only [↓reduceIte] at hr3; exact Or.inr (hc ▸ hr3)
      · simp only [hsr, ↓reduceIte, ok_eq_ok] at hr3; exact Or.inl ⟨hr3.symm, rfl⟩
    exact ⟨{
      r_next := r3, r2 := r2, s1 := s', rules_step := Or.inl ⟨hsrv, hce, hrc⟩
      core1 := sc1, es := es, push1 := hp1, es_cases := hes
      after := Or.inr ⟨Or.inl hsrv, rfl⟩
    }⟩
  | clientClose hcl hca _ s1 _ hs1 hclose =>
    obtain ⟨sc1, es, hp1, hes⟩ := finish_receive_emit_summary aR aM cB hH kK cC s s1 rd trailers .Ended s.rules
      { s.history with last_complete_closed := rd.after.explicit } hs1
    exact ⟨{
      r_next := .Ended, r2 := s.rules, s1 := s1, rules_step := Or.inr ⟨hcl, rfl, Or.inl ⟨hca, rfl⟩⟩
      core1 := sc1, es := es, push1 := hp1, es_cases := hes
      after := Or.inl ⟨hcl, hca, hclose⟩
    }⟩
  | clientHead hcl hca _ _ hs' =>
    obtain ⟨sc1, es, hp1, hes⟩ := finish_receive_emit_summary aR aM cB hH kK cC s s' rd trailers .Head s.rules
      { s.history with last_complete_closed := rd.after.explicit } hs'
    exact ⟨{
      r_next := .Head, r2 := s.rules, s1 := s', rules_step := Or.inr ⟨hcl, rfl, Or.inr ⟨hca, rfl⟩⟩
      core1 := sc1, es := es, push1 := hp1, es_cases := hes
      after := Or.inr ⟨Or.inr hca, rfl⟩
    }⟩

/-- Server read state installed after `rules.Http1.finish_receive`. -/
inductive ServerNextRead (r3 : Read) (r2 : connection.Rules PENDING) : Prop where
  | discard (hr : r3 = .Discard) (hstop : r2.stop_requests = true)
  | head (hr : r3 = .Head) (hopen : r2.stop_requests = false)
  | paused (hr : r3 = .Paused)

/-- Postcondition of `rules.Http1.finish_receive` on a server state. -/
structure FinishReceiveServerPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize) (r2 : connection.Rules PENDING) (r3 : Read) : Prop where
  content_end : connection.Rules.content_end s.rules rd.number = ok r2
  read_cases : ServerNextRead r3 r2
  core : SameCore { s with read := r3, rules := r2 } s'
  user_push : ∃ es, Pushed s.user s'.user es ∧
    (es = [] ∨ es = [Event.EndMessage rd.number trailers])

theorem finish_receive_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (rd : Receiving) (hrd_cl : rd.close = true → s.rules.stop_requests = true)
    (trailers : Usize) (hst_r : s.rules.start.val < PENDING.val)
    (hpP : s.rules.pending.val ≤ PENDING.val)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    ∃ r2 r3, FinishReceiveServerPost s s' rd trailers r2 r3 := by
  obtain ⟨hf⟩ := finish_receive_effect aR aM cB hH kK cC s s' rd trailers h
  rcases hf.rules_step with ⟨-, hce, hrc⟩ | ⟨hbad, -⟩
  · have hs' : s' = hf.s1 := by
      rcases hf.after with ⟨hbad, -⟩ | ⟨-, heq⟩
      · rw [hsrv] at hbad; cases hbad
      · exact heq
    rw [hs']
    have hsr2 : hf.r2.stop_requests = s.rules.stop_requests := by
      rcases Http1EngineRules.content_end_ok s.rules rd.number hf.r2 hst_r hpP hce with
        ⟨heq, _⟩ | ⟨_, _, hcep⟩
      · rw [heq]
      · rw [hcep.state]
    have hrc' : ServerNextRead hf.r_next hf.r2 := by
      rcases hrc with ⟨heq, ht⟩ | ⟨hsrf, heq | har⟩
      · exact .discard heq ht
      · exact .head heq hsrf
      · cases Http1EngineRules.after_request_effect rd.close rd.after.connect hf.r_next har with
        | discard hcl heq => exact .discard heq (hsr2.trans (hrd_cl hcl))
        | paused _ _ heq => exact .paused heq
        | head _ _ heq => exact .head heq hsrf
    refine ⟨hf.r2, hf.r_next, {
      content_end := hce, read_cases := hrc', core := hf.core1,
      user_push := ⟨hf.es, hf.push1, ?_⟩
    }⟩
    rcases hf.es_cases with ⟨-, heq⟩ | ⟨-, ⟨-, heq⟩ | ⟨-, heq⟩⟩
    · exact Or.inl heq
    · exact Or.inr heq
    · exact Or.inl heq
  · rw [hsrv] at hbad; cases hbad

/-- Postcondition of `rules.Http1.finish_receive` on a client state. -/
inductive FinishReceiveClientOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) : Prop where
  | closed (hca : rd.after.close_after = true)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (core : SameCore { s with read := s1.read } s1)
      (hclose : rules.Http1.close aR aM cB hH kK cC s1 = ok s')
      (user_push : ∃ es, Pushed s.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e)
  | toHead (hca : rd.after.close_after = false)
      (core : SameCore { s with read := .Head } s')
      (user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e)

theorem client_finish_receive_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (rd : Receiving) (trailers : Usize)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    FinishReceiveClientOutcome aR aM cB hH kK cC s s' rd := by
  obtain ⟨hf⟩ := finish_receive_effect aR aM cB hH kK cC s s' rd trailers h
  rcases hf.rules_step with ⟨hbad, -⟩ | ⟨-, hr2_eq, hrc⟩
  · rw [hcl] at hbad; cases hbad
  · have hno : ∀ e ∈ hf.es, NoRespEvt e := fun e he => by
      rcases hf.es_cases with ⟨-, heq⟩ | ⟨-, ⟨-, heq⟩ | ⟨-, heq⟩⟩ <;> rw [heq] at he <;> simp [NoRespEvt] at he ⊢
      subst he; trivial
    rcases hrc with ⟨hca, hrn⟩ | ⟨hca, hrn⟩
    · rcases hf.after with ⟨-, -, hcl_call⟩ | ⟨hbad | hbad, -⟩
      · exact .closed hca hf.s1
          { server := hf.core1.server, config := hf.core1.config
            rules := hf.core1.rules.trans hr2_eq, read := rfl, write := hf.core1.write
            connection := hf.core1.connection, decoder := hf.core1.decoder
            reading := hf.core1.reading, segment := hf.core1.segment, carry := hf.core1.carry
            below := hf.core1.below, exchanges := hf.core1.exchanges
            oldest := hf.core1.oldest, handoff := hf.core1.handoff }
          hcl_call ⟨hf.es, hf.push1, hno⟩
      · rw [hcl] at hbad; cases hbad
      · rw [hca] at hbad; cases hbad
    · rcases hf.after with ⟨-, hbad, -⟩ | ⟨-, hs'⟩
      · rw [hca] at hbad; cases hbad
      · rw [hs']
        exact .toHead hca
          { server := hf.core1.server, config := hf.core1.config
            rules := hf.core1.rules.trans hr2_eq, read := hf.core1.read.trans hrn
            write := hf.core1.write, connection := hf.core1.connection
            decoder := hf.core1.decoder, reading := hf.core1.reading
            segment := hf.core1.segment, carry := hf.core1.carry, below := hf.core1.below
            exchanges := hf.core1.exchanges, oldest := hf.core1.oldest
            handoff := hf.core1.handoff }
          ⟨hf.es, hf.push1, hno⟩

end FinishReceiveEffect

end Http1EngineRuns
