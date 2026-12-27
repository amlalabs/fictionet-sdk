import FictionetLayerTcp.Groups.output_Conn_refused_after_sent
import Library

/-! # `Conn::refused_after_sent`, the one place proofs read it

`refused_after_sent` runs when a segment emitted during timeout recovery was
refused by IP: when the plan carried sequence space (`text > 0` or SYN/FIN)
under timeout recovery, it advances `send.next` to `send.max` and (if `next =
una ≠ max` and `persist ≠ FAR`) clears `persist` to `FAR` and settles timers;
otherwise it leaves `self` unchanged.

`refused_after_sent_effect` states all three outcomes as `RefusedAfterSentRun`.
This is the only file that unfolds `output.Conn.refused_after_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `refused_after_sent` takes the timeout-recovery advance path. -/
def refusedAdvances (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  (decide (plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) &&
    (match self.incarnation.congestion.recovery with | .Timeout => true | _ => false)

/-- Whether `refused_after_sent` also clears and settles the persist timer. -/
def refusedClearsPersist (self : conn.Conn B E) : Bool :=
  decide (self.incarnation.send.next = self.incarnation.send.una) &&
    (self.incarnation.send.next != self.incarnation.send.max) &&
    (self.incarnation.timers.persist != seq.FAR)

/-- Row with `send.next := send.max` and timers replaced by `t`. -/
abbrev refusedNextTimers (self : conn.Conn B E) (t : conn.Timers) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      timers := t,
      send := { self.incarnation.send with next := self.incarnation.send.max } } }

/-- Row with `send.next := send.max`. -/
abbrev refusedNextOnly (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      send := { self.incarnation.send with next := self.incarnation.send.max } } }

/-- What a run of `refused_after_sent` answers. -/
inductive RefusedAfterSentRun (self : conn.Conn B E) (plan : output.Plan) : conn.Conn B E → Prop
  | unchanged
      (not_adv : refusedAdvances self plan = false) :
      RefusedAfterSentRun self plan self
  | advance_only
      (adv : refusedAdvances self plan = true)
      (no_clear : refusedClearsPersist self = false) :
      RefusedAfterSentRun self plan (refusedNextOnly self)
  | advance_clear_persist {settled : conn.Timers}
      (adv : refusedAdvances self plan = true)
      (clear : refusedClearsPersist self = true)
      (settle_ok : conn.Timers.settle { self.incarnation.timers with persist := seq.FAR } =
        ok settled) :
      RefusedAfterSentRun self plan (refusedNextTimers self settled)

/-- `RefusedAfterSentRun` is deterministic. -/
theorem RefusedAfterSentRun.det {self : conn.Conn B E} {plan : output.Plan}
    {r1 r2 : conn.Conn B E}
    (h1 : RefusedAfterSentRun self plan r1) (h2 : RefusedAfterSentRun self plan r2) : r1 = r2 := by
  match h1, h2 with
  | .unchanged .., .unchanged .. => rfl
  | .unchanged (not_adv := hn), .advance_only (adv := ha) ..
  | .unchanged (not_adv := hn), .advance_clear_persist (adv := ha) ..
  | .advance_only (adv := ha) .., .unchanged (not_adv := hn)
  | .advance_clear_persist (adv := ha) .., .unchanged (not_adv := hn) =>
    rw [ha] at hn; cases hn
  | .advance_only .., .advance_only .. => rfl
  | .advance_only (no_clear := hn) .., .advance_clear_persist (clear := hc) ..
  | .advance_clear_persist (clear := hc) .., .advance_only (no_clear := hn) .. =>
    rw [hc] at hn; cases hn
  | .advance_clear_persist (settle_ok := hs1) ..,
    .advance_clear_persist (settle_ok := hs2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2; rfl

private theorem with_rec_eq (c : conn.Conn B E) (r : congestion.Recovery)
    (hr : c.incarnation.congestion.recovery = r) :
    { c with incarnation := { c.incarnation with
      congestion := { c.incarnation.congestion with recovery := r } } } = c := by
  rw [← hr]

private theorem with_next_rec_eq (c : conn.Conn B E) (r : congestion.Recovery)
    (hr : c.incarnation.congestion.recovery = r) :
    { c with incarnation := { c.incarnation with
      send := { c.incarnation.send with next := c.incarnation.send.max },
      congestion := { c.incarnation.congestion with recovery := r } } } =
    refusedNextOnly c := by
  rw [← hr]

private theorem with_timers_next_rec_eq (c : conn.Conn B E) (t : conn.Timers)
    (r : congestion.Recovery) (hr : c.incarnation.congestion.recovery = r) :
    { c with incarnation := { c.incarnation with
      timers := t,
      send := { c.incarnation.send with next := c.incarnation.send.max },
      congestion := { c.incarnation.congestion with recovery := r } } } =
    refusedNextTimers c t := by
  rw [← hr]

theorem refused_after_sent_to_run {self : conn.Conn B E} {plan : output.Plan}
    {out : conn.Conn B E}
    (h : output.Conn.refused_after_sent iR iM eR eM self plan = ok out) :
    RefusedAfterSentRun self plan out := by
  unfold output.Conn.refused_after_sent at h
  simp only [lift, bind_ok] at h
  cases hrec : self.incarnation.congestion.recovery with
  | None | Fast =>
    rw [hrec] at h
    simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Result.ok.injEq] at h
    subst h
    rw [with_rec_eq self _ hrec]
    exact .unchanged (by simp only [refusedAdvances, hrec, Bool.and_false])
  | Timeout =>
    rw [hrec] at h
    simp only [bind_ok, uncurry_apply_pair, Bool.and_true] at h
    cases hocc : decide (plan.text > 0#u64) ||
        ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) with
    | false =>
      simp only [hocc, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      subst h
      rw [with_rec_eq self .Timeout hrec]
      exact .unchanged (by simp only [refusedAdvances, hrec, hocc, Bool.false_and])
    | true =>
      have hadv : refusedAdvances self plan = true := by
        simp only [refusedAdvances, hrec, hocc, Bool.and_true]
      simp only [hocc, ↓reduceIte] at h
      by_cases h1 : self.incarnation.send.next = self.incarnation.send.una
      · rw [ite_eq_left h1] at h
        cases h2 : self.incarnation.send.next != self.incarnation.send.max with
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
          subst h
          rw [with_next_rec_eq self .Timeout hrec]
          exact .advance_only hadv
            (by simp only [refusedClearsPersist, h2, Bool.and_false, Bool.false_and])
        | true =>
          simp only [h2, ↓reduceIte] at h
          cases h3 : self.incarnation.timers.persist != seq.FAR with
          | false =>
            simp only [h3, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
            subst h
            rw [with_next_rec_eq self .Timeout hrec]
            exact .advance_only hadv (by simp only [refusedClearsPersist, h3, Bool.and_false])
          | true =>
            simp only [h3, ↓reduceIte] at h
            obtain ⟨t, ht, hret⟩ := Library.bind_ok_inv h
            have hout := Library.ok_inj hret
            subst hout
            rw [with_timers_next_rec_eq self t .Timeout hrec]
            exact .advance_clear_persist hadv
              (by simp only [refusedClearsPersist, decide_eq_true h1, h2, h3, Bool.true_and]) ht
      · rw [ite_eq_right h1, Result.ok.injEq] at h
        subst h
        rw [with_next_rec_eq self .Timeout hrec]
        exact .advance_only hadv
          (by simp only [refusedClearsPersist, decide_eq_false h1, Bool.false_and])

theorem refused_after_sent_of_run {self : conn.Conn B E} {plan : output.Plan}
    {out : conn.Conn B E}
    (run : RefusedAfterSentRun self plan out) :
    output.Conn.refused_after_sent iR iM eR eM self plan = ok out := by
  unfold output.Conn.refused_after_sent
  simp only [lift, bind_ok]
  match run with
  | .unchanged (not_adv := hna) =>
    cases hrec : self.incarnation.congestion.recovery with
    | None | Fast =>
      simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [with_rec_eq self _ hrec]
    | Timeout =>
      have hocc : (decide (plan.text > 0#u64) ||
          ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
        simpa only [refusedAdvances, hrec, Bool.and_true] using hna
      simp only [bind_ok, uncurry_apply_pair, Bool.and_true, hocc, Bool.false_eq_true, ↓reduceIte]
      rw [with_rec_eq self .Timeout hrec]
  | .advance_only (adv := hadv) (no_clear := hnc) =>
    cases hrec : self.incarnation.congestion.recovery with
    | None | Fast =>
      simp only [refusedAdvances, hrec, Bool.and_false] at hadv
      cases hadv
    | Timeout =>
      have hocc : (decide (plan.text > 0#u64) ||
          ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true := by
        simpa only [refusedAdvances, hrec, Bool.and_true] using hadv
      simp only [bind_ok, uncurry_apply_pair, Bool.and_true, hocc, ↓reduceIte]
      by_cases h1 : self.incarnation.send.next = self.incarnation.send.una
      · rw [ite_eq_left h1]
        cases h2 : self.incarnation.send.next != self.incarnation.send.max with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [with_next_rec_eq self .Timeout hrec]
        | true =>
          simp only [↓reduceIte]
          have h3 : (self.incarnation.timers.persist != seq.FAR) = false := by
            simpa only [refusedClearsPersist, decide_eq_true h1, h2, Bool.true_and] using hnc
          simp only [h3, Bool.false_eq_true, ↓reduceIte]
          rw [with_next_rec_eq self .Timeout hrec]
      · rw [ite_eq_right h1]
        rw [with_next_rec_eq self .Timeout hrec]
  | .advance_clear_persist (settled := t) (adv := hadv) (clear := hc) (settle_ok := ht) =>
    cases hrec : self.incarnation.congestion.recovery with
    | None | Fast =>
      simp only [refusedAdvances, hrec, Bool.and_false] at hadv
      cases hadv
    | Timeout =>
      have hocc : (decide (plan.text > 0#u64) ||
          ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true := by
        simpa only [refusedAdvances, hrec, Bool.and_true] using hadv
      simp only [refusedClearsPersist, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      simp only [bind_ok, uncurry_apply_pair, Bool.and_true, hocc, ↓reduceIte]
      rw [ite_eq_left h1]
      simp only [h2, h3, ↓reduceIte]
      rw [ht, bind_ok, with_timers_next_rec_eq self t .Timeout hrec]

/-- The effect lemma of `refused_after_sent`, the only proof that unfolds it. -/
theorem refused_after_sent_effect (self : conn.Conn B E) (plan : output.Plan)
    (out : conn.Conn B E) :
    output.Conn.refused_after_sent iR iM eR eM self plan = ok out ↔
      RefusedAfterSentRun self plan out :=
  ⟨refused_after_sent_to_run iR iM eR eM, refused_after_sent_of_run iR iM eR eM⟩

end TcpEffect
