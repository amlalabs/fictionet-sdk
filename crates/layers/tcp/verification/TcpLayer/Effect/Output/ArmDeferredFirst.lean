import FictionetLayerTcp.Groups.output_Conn_arm_deferred_first
import TcpLayer.Effect.Alive.Rearmed
import TcpLayer.Effect.Seq.Reached
import Library

/-! # `Conn::arm_deferred_first`, the one place proofs read it

`arm_deferred_first` arms the retransmit timer and marks `first_handoff :=
.Deferred` when a row with no data in flight, no retransmit timer armed, and
`first_handoff = .None` defers its first sequence-occupying segment at `SND.UNA`
in an active state, stops a persist timer that has not run out and
arms the idle timer again, whose user timeout runs from now (`rearmed`); otherwise it
leaves `self` unchanged.

`arm_deferred_first_effect` states both outcomes as `ArmDeferredFirstRun`. This
is the only file that unfolds `output.Conn.arm_deferred_first`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Active states eligible for `arm_deferred_first`. -/
def armDeferredActiveState (st : conn.State) : Bool :=
  match st with
  | .Closed | .Listen | .TimeWait => false
  | _ => true

/-- Guard for whether `arm_deferred_first` arms the deferred handoff. -/
def armDeferredEligible (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  decide (self.incarnation.send.max = self.incarnation.send.una) &&
    decide (self.incarnation.timers.retransmit = seq.FAR) &&
    (match self.incarnation.retrans.first_handoff with | .None => true | .Deferred => false) &&
    decide (plan.seq = self.incarnation.send.una) &&
    armDeferredActiveState self.incarnation.state &&
    ((plan.text != 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8))

/-- `probe_since` chosen when arming deferred first handoff. -/
def armDeferredProbeSince (self : conn.Conn B E) (now : U64) : U64 :=
  if (self.incarnation.send.una != self.incarnation.send.iss) &&
      decide (self.incarnation.send.window = 0#u64) then
    now
  else self.incarnation.retrans.probe_since

/-- The persist timer when arming deferred first handoff: stopped, unless it
has run out by `now`. -/
def armDeferredPersist (self : conn.Conn B E) (now : U64) : U64 :=
  if self.incarnation.timers.persist.val ≤ now.val ∧ self.incarnation.timers.persist.val < seq.FAR.val then
    self.incarnation.timers.persist
  else seq.FAR

/-- Row with `retrans` and the persist timer updated before `rto_ms` and `set_retransmit`. -/
abbrev armDeferredMarked (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      timers := { self.incarnation.timers with persist := armDeferredPersist self now },
      retrans := { self.incarnation.retrans with
        retry_since := now,
        probe_since := armDeferredProbeSince self now,
        retransmissions := 0#u8,
        first_handoff := .Deferred,
        r1_advised := false } } }

/-- What a run of `arm_deferred_first` answers. -/
inductive ArmDeferredFirstRun (self : conn.Conn B E) (plan : output.Plan) (now : U64) :
    conn.Conn B E → Prop
  | unchanged
      (not_elig : armDeferredEligible self plan = false) :
      ArmDeferredFirstRun self plan now self
  | armed {rto : U64} {set : conn.Conn B E}
      (elig : armDeferredEligible self plan = true)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (armDeferredMarked self now) = ok rto)
      (set_ok : conn.Conn.set_retransmit iR iM eR eM (armDeferredMarked self now)
        (if self.incarnation.ecn.timer_hold then self.incarnation.timers.retransmit
          else core.num.U64.saturating_add now rto) = ok set) :
      ArmDeferredFirstRun self plan now (rearmed set)

/-- `ArmDeferredFirstRun` is deterministic. -/
theorem ArmDeferredFirstRun.det {self : conn.Conn B E} {plan : output.Plan} {now : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : ArmDeferredFirstRun iR iM eR eM self plan now r1)
    (h2 : ArmDeferredFirstRun iR iM eR eM self plan now r2) : r1 = r2 := by
  match h1, h2 with
  | .unchanged .., .unchanged .. => rfl
  | .unchanged (not_elig := hn), .armed (elig := he) ..
  | .armed (elig := he) .., .unchanged (not_elig := hn) =>
    rw [he] at hn; cases hn
  | .armed (rto_ok := hr1) (set_ok := hs1) ..,
    .armed (rto_ok := hr2) (set_ok := hs2) .. =>
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hs1, Result.ok.injEq] at hs2; rw [hs2]

private theorem with_fh_eq (c : conn.Conn B E) (fh : conn.FirstHandoff)
    (h : c.incarnation.retrans.first_handoff = fh) :
    { c with incarnation := { c.incarnation with
      retrans := { c.incarnation.retrans with first_handoff := fh } } } = c := by
  rw [← h]

private theorem with_st_fh_eq (c : conn.Conn B E) (s : conn.State) (fh : conn.FirstHandoff)
    (hs : c.incarnation.state = s) (hfh : c.incarnation.retrans.first_handoff = fh) :
    { c with incarnation := { c.incarnation with
      state := s,
      retrans := { c.incarnation.retrans with first_handoff := fh } } } = c := by
  rw [← hs, ← hfh]

private theorem marked_with_st_eq (c : conn.Conn B E) (s : conn.State) (now : U64)
    (hs : c.incarnation.state = s) (hr : c.incarnation.timers.retransmit = seq.FAR) :
    { c with incarnation := { c.incarnation with
      state := s,
      timers := { c.incarnation.timers with
        retransmit := seq.FAR, persist := armDeferredPersist c now },
      retrans := { c.incarnation.retrans with
        retry_since := now,
        probe_since := armDeferredProbeSince c now,
        retransmissions := 0#u8,
        first_handoff := .Deferred,
        r1_advised := false } } } = armDeferredMarked c now := by
  rw [← hs, ← hr]

private theorem probe_step_eq (c : conn.Conn B E) (now : U64) :
    (if c.incarnation.send.una != c.incarnation.send.iss then
      if c.incarnation.send.window = 0#u64 then ok now else ok c.incarnation.retrans.probe_since
    else ok c.incarnation.retrans.probe_since) = ok (armDeferredProbeSince c now) := by
  unfold armDeferredProbeSince
  by_cases h1 : c.incarnation.send.una != c.incarnation.send.iss
  · by_cases h2 : c.incarnation.send.window = 0#u64 <;> simp [h1, h2]
  · simp [h1]

private theorem persist_step_eq (c : conn.Conn B E) (now : U64) :
    (if decide (c.incarnation.timers.persist.val ≤ now.val ∧ c.incarnation.timers.persist.val < seq.FAR.val) then
      ok c.incarnation.timers.persist else ok seq.FAR) = ok (armDeferredPersist c now) := by
  unfold armDeferredPersist
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem arm_deferred_first_to_run {self : conn.Conn B E} {plan : output.Plan} {now : U64}
    {out : conn.Conn B E}
    (h : output.Conn.arm_deferred_first iR iM eR eM self plan now = ok out) :
    ArmDeferredFirstRun iR iM eR eM self plan now out := by
  unfold output.Conn.arm_deferred_first at h
  by_cases h1 : self.incarnation.send.max = self.incarnation.send.una
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : self.incarnation.timers.retransmit = seq.FAR
    · simp only [h2, ↓reduceIte] at h
      cases hfh : self.incarnation.retrans.first_handoff with
      | Deferred =>
        rw [hfh] at h
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
          Result.ok.injEq] at h
        subst h
        rw [with_fh_eq self .Deferred hfh]
        exact .unchanged (by simp [armDeferredEligible, hfh])
      | None =>
        rw [hfh] at h
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
        by_cases h3 : plan.seq = self.incarnation.send.una
        · simp only [h3, ↓reduceIte] at h
          cases hst : self.incarnation.state <;> rw [hst] at h <;>
            simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at h
          all_goals
            (try (have ho := Library.ok_inj h; subst ho; rw [with_st_fh_eq self _ _ hst hfh]
                  exact .unchanged (by simp [armDeferredEligible, armDeferredActiveState, hst])))
          all_goals
            (simp only [lift, bind_ok] at h
             cases hocc : (plan.text != 0#u64) ||
                 ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) with
             | true =>
               simp only [hocc, ↓reduceIte] at h
               rw [probe_step_eq self now, bind_ok, TcpLayerTier1.seq_reached_eq, bind_ok,
                 persist_step_eq self now, bind_ok, marked_with_st_eq self _ now hst h2] at h
               obtain ⟨rto, hrto, hrest⟩ := Library.bind_ok_inv h
               have helig : armDeferredEligible self plan = true := by
                 simp [armDeferredEligible, armDeferredActiveState, h1, h2, hfh, h3, hst, hocc]
               cases hecn : self.incarnation.ecn.timer_hold with
               | true =>
                 simp only [hecn, ↓reduceIte] at hrest
                 obtain ⟨set, hset, rearm⟩ := Library.bind_ok_inv hrest
                 rw [TcpLayerIdleOn.idle_on_eq, bind_ok, rearm_eq] at rearm
                 cases Library.ok_inj rearm
                 exact .armed helig hrto (by simp only [hecn, ↓reduceIte]; rw [h2]; exact hset)
               | false =>
                 simp only [hecn, Bool.false_eq_true, ↓reduceIte] at hrest
                 obtain ⟨set, hset, rearm⟩ := Library.bind_ok_inv hrest
                 rw [TcpLayerIdleOn.idle_on_eq, bind_ok, rearm_eq] at rearm
                 cases Library.ok_inj rearm
                 exact .armed helig hrto (by simp only [hecn, Bool.false_eq_true, ↓reduceIte]; exact hset)
             | false =>
               simp only [hocc, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
               subst h
               rw [with_st_fh_eq self _ _ hst hfh]
               exact .unchanged (by simp [armDeferredEligible, hocc]))
        · simp only [h3, ↓reduceIte, Result.ok.injEq] at h
          subst h
          rw [with_fh_eq self .None hfh]
          exact .unchanged (by simp [armDeferredEligible, h3])
    · simp only [h2, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .unchanged (by simp [armDeferredEligible, h2])
  · simp only [h1, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .unchanged (by simp [armDeferredEligible, h1])

theorem arm_deferred_first_of_run {self : conn.Conn B E} {plan : output.Plan} {now : U64}
    {out : conn.Conn B E}
    (run : ArmDeferredFirstRun iR iM eR eM self plan now out) :
    output.Conn.arm_deferred_first iR iM eR eM self plan now = ok out := by
  unfold output.Conn.arm_deferred_first
  match run with
  | .unchanged (not_elig := hne) =>
    by_cases h1 : self.incarnation.send.max = self.incarnation.send.una
    · simp only [h1, ↓reduceIte]
      by_cases h2 : self.incarnation.timers.retransmit = seq.FAR
      · simp only [h2, ↓reduceIte]
        cases hfh : self.incarnation.retrans.first_handoff with
        | Deferred =>
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          rw [with_fh_eq self .Deferred hfh]
        | None =>
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
          by_cases h3 : plan.seq = self.incarnation.send.una
          · simp only [h3, ↓reduceIte]
            cases hst : self.incarnation.state <;>
              simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
            all_goals
              (try (rw [with_st_fh_eq self _ _ hst hfh]; done))
            all_goals
              (simp only [lift, bind_ok]
               have hocc : ((plan.text != 0#u64) ||
                   ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
                 simpa [armDeferredEligible, armDeferredActiveState, h1, h2, hfh, h3, hst] using hne
               simp only [hocc, Bool.false_eq_true, ↓reduceIte]
               rw [with_st_fh_eq self _ _ hst hfh])
          · simp only [h3, ↓reduceIte]
            rw [with_fh_eq self .None hfh]
      · simp only [h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  | .armed (elig := he) (rto_ok := hrto) (set_ok := hset) =>
    simp only [armDeferredEligible, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hfh_ok⟩, h3⟩, hst_ok⟩, hocc⟩ := he
    simp only [h1, h2, ↓reduceIte]
    cases hfh : self.incarnation.retrans.first_handoff <;> simp [hfh] at hfh_ok
    simp only [bind_ok, uncurry_apply_pair, h3, ↓reduceIte]
    cases hst : self.incarnation.state <;> simp [armDeferredActiveState, hst] at hst_ok
    all_goals
      (simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, hocc]
       rw [probe_step_eq self now, bind_ok, TcpLayerTier1.seq_reached_eq, bind_ok,
         persist_step_eq self now, bind_ok, marked_with_st_eq self _ now hst h2, hrto, bind_ok]
       cases hecn : self.incarnation.ecn.timer_hold with
       | false =>
         simp only [Bool.false_eq_true, ↓reduceIte]
         simp only [hecn, Bool.false_eq_true, ↓reduceIte] at hset
         rw [hset, bind_ok, TcpLayerIdleOn.idle_on_eq, bind_ok]
         exact rearm_eq iR iM eR eM _
       | true =>
         simp only [↓reduceIte]
         simp only [hecn, ↓reduceIte] at hset
         rw [h2] at hset
         rw [hset, bind_ok, TcpLayerIdleOn.idle_on_eq, bind_ok]
         exact rearm_eq iR iM eR eM _)

/-- The effect lemma of `arm_deferred_first`, the only proof that unfolds it. -/
theorem arm_deferred_first_effect (self : conn.Conn B E) (plan : output.Plan)
    (now : U64) (out : conn.Conn B E) :
    output.Conn.arm_deferred_first iR iM eR eM self plan now = ok out ↔
      ArmDeferredFirstRun iR iM eR eM self plan now out :=
  ⟨arm_deferred_first_to_run iR iM eR eM, arm_deferred_first_of_run iR iM eR eM⟩

end TcpEffect
