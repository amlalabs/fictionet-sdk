module
public import Http1Engine.Effect.Http1.Room
public import Http1Engine.Effect.Rules.Owed
import all FictionetEngineHttp1.Groups.rules_Http1_own_work
import all FictionetEngineHttp1.Groups.rules_Http1_timed_out
import all FictionetEngineHttp1.Groups.rules_Http1_idle_deadline
import all FictionetEngineHttp1.Groups.rules_RULE_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.own_work` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure `isDiscard` test in `rules.Http1.own_work`. -/
def readIsDiscard : Read → Bool
  | .Discard => true
  | _ => false

/-- Pure `tickDue` test in `rules.Http1.own_work`. -/
def writeTickDue (now : fictionet_core.Time) : Write → Bool
  | .Body w =>
    match w.waiting with
    | some deadline => decide (deadline ≤ now)
    | none => false
  | _ => false

/-- Exact run relation of `rules.Http1.own_work`. -/
inductive OwnWorkRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (o : Option rules.Own) : Prop where
  | noRoom (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok false)
      (bt : Bool) (hto : rules.Http1.timed_out aR aM cB hH kK cC s = ok bt)
      (ho : o = if bt then some .Timeout else none)
  | tick (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)
      (htick : writeTickDue s.now s.write = true) (ho : o = some .Tick)
  | sendError (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (howed : connection.Rules.owed s.rules = ok .Error) (ho : o = some .SendError)
  | continueNow (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (howed : connection.Rules.owed s.rules = ok .Continue) (ho : o = some .ContinueNow)
  | finishServer (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (howed : connection.Rules.owed s.rules = ok .Idle)
      (hfin : (s.connection.peer_ended || readIsDiscard s.read) = true) (ho : o = some .FinishServer)
  | timeoutChecked (hroom : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)
      (hntick : writeTickDue s.now s.write = false)
      (hnotSrv : s.server = true → s.write = .Ready →
        (connection.Rules.owed s.rules = ok .Nothing ∨
         (connection.Rules.owed s.rules = ok .Idle ∧ (s.connection.peer_ended || readIsDiscard s.read) = false)))
      (bt : Bool) (hto : rules.Http1.timed_out aR aM cB hH kK cC s = ok bt)
      (ho : o = if bt then some .Timeout else none)

/-- Two-way effect lemma for `rules.Http1.own_work`. -/
theorem own_work_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (o : Option rules.Own) :
    rules.Http1.own_work aR aM cB hH kK cC s = ok o ↔
      OwnWorkRun aR aM cB hH kK cC s o := by
  unfold rules.Http1.own_work
  constructor
  · intro h
    ok_simp h
    obtain ⟨br, hbr, h⟩ := h
    split at h
    · rename_i hbrt; subst hbrt
      have hto_branch : ∀ (hnt : writeTickDue s.now s.write = false)
          (hns : s.server = true → s.write = .Ready →
            (connection.Rules.owed s.rules = ok .Nothing ∨
             (connection.Rules.owed s.rules = ok .Idle ∧ (s.connection.peer_ended || readIsDiscard s.read) = false))),
          (do let b1 ← rules.Http1.timed_out aR aM cB hH kK cC s
              if b1 then ok (some rules.Own.Timeout) else ok none) = ok o →
          OwnWorkRun aR aM cB hH kK cC s o := by
        intro hnt hns ht
        ok_simp ht
        obtain ⟨bt, hto, ht⟩ := ht
        split at ht
        · rename_i hbt; subst hbt; exact .timeoutChecked hbr hnt hns true hto (ok_eq_ok.mp ht).symm
        · rename_i hbf; have hbf' : bt = false := by simpa using hbf
          subst hbf'; exact .timeoutChecked hbr hnt hns false hto (ok_eq_ok.mp ht).symm
      cases hw : s.write with
      | Ready =>
        rw [hw] at h; dsimp only at h
        cases hsrv : s.server with
        | true =>
          rw [hsrv] at h; simp only [Bool.and_self, ↓reduceIte] at h
          ok_simp h
          obtain ⟨ow, how, h⟩ := h
          cases ow with
          | Error => exact .sendError hbr hsrv hw how (ok_eq_ok.mp h).symm
          | Continue => exact .continueNow hbr hsrv hw how (ok_eq_ok.mp h).symm
          | Nothing =>
            exact hto_branch (by simp [writeTickDue, hw]) (fun _ _ => Or.inl how) h
          | Idle =>
            cases hsr : s.read with
            | Discard =>
              rw [hsr] at h; simp at h
              exact .finishServer hbr hsrv hw how (by simp [readIsDiscard, hsr]) h.symm
            | Head | Body _ | Paused | Ended =>
              rw [hsr] at h; simp at h
              split at h
              · rename_i hf
                exact .finishServer hbr hsrv hw how (by simp [readIsDiscard, hsr, hf]) (ok_eq_ok.mp h).symm
              · rename_i hnf
                have hnf' : (s.connection.peer_ended || readIsDiscard s.read) = false := by
                  simpa [readIsDiscard, hsr] using hnf
                try rw [← hsr] at h
                have hs_eq : ({ s with server := true, read := s.read, write := Write.Ready } :
                    Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hsrv, ← hw]
                rw [hs_eq] at h
                exact hto_branch (by simp [writeTickDue, hw]) (fun _ _ => Or.inr ⟨how, hnf'⟩) h
        | false =>
          rw [hsrv] at h; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          exact hto_branch (by simp [writeTickDue, hw]) (fun hs _ => by rw [hsrv] at hs; cases hs) h
      | Body w =>
        rw [hw] at h; dsimp only at h
        cases hwt : w.waiting with
        | none =>
          rw [hwt] at h; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
          exact hto_branch (by simp [writeTickDue, hw, hwt]) (fun _ h0 => by rw [hw] at h0; cases h0) h
        | some deadline =>
          rw [hwt] at h; dsimp only at h
          split at h
          · rename_i hle
            exact .tick hbr (by simp only [writeTickDue, hw, hwt, hle, decide_true]) (ok_eq_ok.mp h).symm
          · rename_i hnle
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
            exact hto_branch (by simp only [writeTickDue, hw, hwt, hnle, decide_false])
              (fun _ h0 => by rw [hw] at h0; cases h0) h
      | Ended =>
        rw [hw] at h; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        exact hto_branch (by simp [writeTickDue, hw]) (fun _ h0 => by rw [hw] at h0; cases h0) h
    · rename_i hbrf
      have hbrf' : br = false := by simpa using hbrf
      subst hbrf'
      ok_simp h
      obtain ⟨bt, hto, ht⟩ := h
      cases bt <;> exact .noRoom hbr _ hto (ok_eq_ok.mp ht).symm
  · intro h
    cases h with
    | noRoom hroom bt hto ho => cases bt <;> simp [hroom, hto, ho]
    | tick hroom htick ho =>
      cases hw : s.write with
      | Ready | Ended => simp [writeTickDue, hw] at htick
      | Body w =>
        cases hwt : w.waiting with
        | none => simp [writeTickDue, hw, hwt] at htick
        | some dl =>
          have hle : dl ≤ s.now := by
            simp only [writeTickDue, hw, hwt, decide_eq_true_eq] at htick; exact htick
          rw [hroom]; simp only [bind_ok, hwt, hle, ↓reduceIte, ho]
    | sendError hroom hsrv hw howed ho => simp [hroom, hw, hsrv, howed, ho]
    | continueNow hroom hsrv hw howed ho => simp [hroom, hw, hsrv, howed, ho]
    | finishServer hroom hsrv hw howed hfin ho =>
      rw [hroom]; simp only [bind_ok, hw, hsrv, Bool.and_self, ↓reduceIte]
      rw [howed]; simp only [bind_ok]
      cases hsr : s.read <;> simp [readIsDiscard, hsr] at hfin ⊢ <;> simp [hfin, ho]
    | timeoutChecked hroom hntick hnotSrv bt hto ho =>
      have hres : (if bt = true then ok (some rules.Own.Timeout) else ok none) =
          ok (if bt then some rules.Own.Timeout else none) := by cases bt <;> rfl
      cases hw : s.write with
      | Ready =>
        cases hsrv : s.server with
        | true =>
          rcases hnotSrv hsrv hw with hoth | ⟨hidle, hnf⟩
          · simp [hroom, hoth, hto, hres, ho]
          · rw [hroom]; simp only [bind_ok, Bool.and_self, ↓reduceIte]
            rw [hidle]; simp only [bind_ok]
            cases hsr : s.read with
            | Discard => simp [readIsDiscard, hsr] at hnf
            | Head | Body _ | Paused | Ended =>
              simp only [readIsDiscard, hsr, Bool.or_false] at hnf
              have hs_eq : ({ s with server := true, read := s.read, write := Write.Ready } :
                  Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hsrv, ← hw]
              rw [hsr] at hs_eq
              simp [hnf, hs_eq, hto, hres, ho]
        | false => simp [hroom, hto, hres, ho]
      | Body w =>
        cases hwt : w.waiting with
        | none => simp [hroom, hwt, hto, hres, ho]
        | some dl =>
          have hgt : ¬ dl ≤ s.now := by
            simp only [writeTickDue, hw, hwt, decide_eq_false_iff_not] at hntick; exact hntick
          rw [hroom]; simp only [bind_ok, hwt, hgt, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
          rw [hto]; simp only [bind_ok, hres, ho]
      | Ended => simp [hroom, hto, hres, ho]

def stopEvents : Read → Usize
  | .Body _ => rules.RULE_EVENTS
  | _ => 2#usize

theorem stop_events_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.stop_events aR aM cB hH kK cC s = ok (stopEvents s.read) := by
  cases read : s.read <;> simp [rules.Http1.stop_events, read, stopEvents]

theorem timed_out_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.timed_out aR aM cB hH kK cC s = ok true) :
    ∃ writes, rules.Http1.stop_writes aR aM cB hH kK cC s = ok writes ∧
      rules.Http1.room aR aM cB hH kK cC s (stopEvents s.read) writes = ok true := by
  unfold rules.Http1.timed_out at h
  ok_simp h
  obtain ⟨deadline, hd, h⟩ := h
  cases deadline with
  | none => simp at h
  | some due =>
    unfold rules.Http1.idle_deadline at hd
    cases hi : s.config.idle_timeout with
    | none => simp [hi] at hd
    | some duration =>
      simp only [hi, stop_events_eq, bind_ok] at hd
      ok_simp hd
      refine hd.elim fun writes check => ?_
      obtain ⟨stop, room, hroom, hd⟩ := check
      cases room with
      | false => simp at hd
      | true => exact ⟨writes, stop, hroom⟩

/-- Even a stop with no body reserves room for recovery and closure. -/
theorem own_work_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : rules.Own)
    (h : rules.Http1.own_work aR aM cB hH kK cC s = ok (some w)) :
    s.user.len.val + 2 ≤ USER.val := by
  cases (own_work_iff aR aM cB hH kK cC s (some w)).mp h with
  | noRoom _ bt hto ho =>
    cases bt with
    | false => cases ho
    | true =>
      obtain ⟨writes, _, hroom⟩ := timed_out_room aR aM cB hH kK cC s hto
      have space := room_spec aR aM cB hH kK cC s _ writes true hroom rfl
      cases e : s.read <;> simp [e, stopEvents, rules.RULE_EVENTS] at space <;> omega
  | tick hroom _ _ | sendError hroom _ _ _ _ | continueNow hroom _ _ _ _
  | finishServer hroom _ _ _ _ _ | timeoutChecked hroom _ _ _ _ _ =>
    have space := room_spec aR aM cB hH kK cC s _ _ true hroom rfl
    simp [rules.RULE_EVENTS] at space
    omega

theorem own_work_server_owed (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (_hsrv : s.server = true) (ow : rules.Own)
    (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some ow)) :
    (ow = .SendError → s.write = .Ready ∧ connection.Rules.owed s.rules = ok connection.Owed.Error) ∧
    (ow = .ContinueNow → s.write = .Ready ∧ connection.Rules.owed s.rules = ok connection.Owed.Continue) := by
  cases (own_work_iff aR aM cB hH kK cC s (some ow)).mp how with
  | tick _ _ ho | finishServer _ _ _ _ _ ho =>
    have := Option.some.inj ho; subst this; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | sendError _ _ hw howed ho =>
    have := Option.some.inj ho; subst this; exact ⟨fun _ => ⟨hw, howed⟩, (fun h => by cases h)⟩
  | continueNow _ _ hw howed ho =>
    have := Option.some.inj ho; subst this; exact ⟨(fun h => by cases h), fun _ => ⟨hw, howed⟩⟩
  | noRoom _ bt _ ho | timeoutChecked _ _ _ bt _ ho =>
    cases bt <;> simp at ho
    subst ho; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- Client-side outcomes of `rules.Http1.own_work`. -/
inductive ClientOwnKind (o : Option rules.Own) : Prop where
  | none (h : o = none)
  | tick (h : o = some .Tick)
  | timeout (h : o = some .Timeout)

theorem own_work_client_kind (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (o : Option rules.Own)
    (ho : rules.Http1.own_work aR aM cB hH kK cC s = ok o) :
    ClientOwnKind o := by
  cases (own_work_iff aR aM cB hH kK cC s o).mp ho with
  | tick _ _ heq => exact .tick heq
  | sendError _ hsrv _ _ _ | continueNow _ hsrv _ _ _ | finishServer _ hsrv _ _ _ _ =>
    rw [hcl] at hsrv; cases hsrv
  | noRoom _ bt _ heq | timeoutChecked _ _ _ bt _ heq =>
    cases bt
    · exact .none heq
    · exact .timeout heq

/-- A host without an idle timeout never reaches the timeout deadline. -/
theorem timed_out_none (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (idle : s.config.idle_timeout = none) :
    rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
  simp only [rules.Http1.timed_out, rules.Http1.idle_deadline, idle, bind_ok]

end Http1EngineRuns
