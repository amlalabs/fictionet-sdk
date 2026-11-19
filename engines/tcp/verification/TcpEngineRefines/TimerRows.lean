import TcpEngineRefines.Trunk
import TcpEngineRefines.Timers.Later
import TcpEngineRefines.TimerReads

/-! # The timer rows of `finalize`

Step 5 of the TCP completion plan, the deadlines `timers` stores (RFC 6298
section 5, RFC 9293 sections 3.8.3, 3.8.4 and 3.8.6). Each lemma here is
one row's value, read from an engine whose connection state is the spec
TCB after `finishEffects` (`Body W s t`), as the spec computes it in
`finalizeRest`, stored the way the timer table stores it (`min · far`).

The RTO enters as the getter's value: `tc.rto` is `min t.rtt.rto far`
(fork D's `rto_spec`, Timers/Rto.lean). It is a premise here only until
that file is in this branch; every caller discharges it with `rto_spec`.

- `retransmit_at_spec`: RFC 6298 section 5, the retransmission deadline of
  a live connection: restarted at now plus the RTO, or kept, and never
  before the head entry's last transmission plus the RTO
  (`TcpSpec.timerFloor`).
- `user_deadline_at_spec`: RFC 9293 section 3.8.3, the R2 deadline of a
  live connection: refreshed, restarted from the head entry's first
  transmission, or kept.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `min · far` commutes with `max`. -/
theorem max_min_far (a b : Nat) : max (min a far) (min b far) = min (max a b) far := by
  omega

/-- `later(at, rto)` with the RTO getter's value is `at + rtt.rto` as stored. -/
theorem later_rto (at' x : U64) (rto : Nat) (hx : x.val = min rto far) :
    ∃ d, control.later at' x = ok d ∧ d.val = min (at'.val + rto) far := by
  obtain ⟨d, hd, hdv⟩ := later_spec at' x
  refine ⟨d, hd, ?_⟩
  rw [hdv, hx]
  have f63 : far = 2 ^ 63 := rfl
  omega

/-- Two reads, then the later of them. -/
theorem bind_two {A F : Result U64} {a f : U64} (hA : A = ok a) (hF : F = ok f) :
    (do let r ← A; let fl ← F; control.max64 fl r) = control.max64 f a := by
  rw [hA, bind_ok, hF, bind_ok]

/-- RFC 6298 section 5: `retransmit_at` is `finalizeRest`'s retransmission
deadline of a live connection (the engine's choice sets no deadline of its
own), as stored. -/
theorem retransmit_at_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (restart : Bool) (x : U64) (hrto : control.Tcb.rto s.tcb = ok x)
    (hx : x.val = min t.rtt.rto far) :
    ∃ r, rules.Tcp.retransmit_at W.asRef W.asMut W.clone W.services s restart = ok r ∧
      r.val = min (max (TcpSpec.timerFloor t)
        (if restart || t.retransmitAt.isNone then t.now + t.rtt.rto
          else t.retransmitAt.getD (t.now + t.rtt.rto))) far := by
  have r := body.tcb
  obtain ⟨base, text, -, view, -⟩ := body.send
  have hnow : s.tcb.now.val = t.now := r.now
  obtain ⟨cur, hcur, hcurv⟩ := deadline_spec s.tcb control.RETRANSMIT
  have hrow := r.retransmit
  unfold storedRow at hrow
  rw [← hcurv] at hrow
  obtain ⟨ln, hln, hlnv⟩ := later_rto s.tcb.now x t.rtt.rto hx
  rw [hnow] at hlnv
  -- The recommended deadline, as stored.
  obtain ⟨rec, hrec, hrecv⟩ : ∃ rec,
      (if restart || core.option.Option.is_none cur then control.later s.tcb.now x
        else match cur with
          | none => control.later s.tcb.now x
          | some at' => ok at') = ok rec ∧
      rec.val = min (if restart || t.retransmitAt.isNone then t.now + t.rtt.rto
          else t.retransmitAt.getD (t.now + t.rtt.rto)) far := by
    cases cur with
    | none =>
      have hn : t.retransmitAt = none := by
        cases h : t.retransmitAt with
        | none => rfl
        | some _ => rw [h] at hrow; cases hrow
      simp only [core.option.Option.is_none, Option.isNone_none, Bool.or_true, ↓reduceIte, hn]
      exact ⟨ln, hln, hlnv⟩
    | some c =>
      obtain ⟨d, hd⟩ : ∃ d, t.retransmitAt = some d := by
        cases h : t.retransmitAt with
        | none => rw [h] at hrow; cases hrow
        | some d => exact ⟨d, rfl⟩
      rw [hd] at hrow
      simp only [Option.map_some, Option.some.injEq] at hrow
      cases restart
      · simp only [core.option.Option.is_none, Option.isNone_some, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hd,
          Option.getD_some]
        exact ⟨c, rfl, hrow⟩
      · simp only [Bool.true_or, ↓reduceIte]
        exact ⟨ln, hln, hlnv⟩
  -- The floor: the head entry's last transmission, or now, plus the RTO.
  obtain ⟨fl, hfl, hflv⟩ : ∃ fl,
      (match (ringEntries s.sent).head? with
        | none => control.later s.tcb.now x
        | some e => control.later e.sent_at x) = ok fl ∧
      fl.val = min (TcpSpec.timerFloor t) far := by
    have entries := view.entries
    unfold TcpSpec.timerFloor
    generalize t.outstanding = out at entries ⊢
    cases he : ringEntries s.sent with
    | nil =>
      rw [he] at entries
      cases entries
      exact ⟨ln, hln, hlnv⟩
    | cons e es =>
      rw [he] at entries
      cases entries with
      | cons hrel _ =>
        obtain ⟨f, hf, hfv⟩ := later_rto e.sent_at x t.rtt.rto hx
        refine ⟨f, hf, ?_⟩
        rw [hfv, hrel.sentAt]
        rfl
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec fl rec)
  refine ⟨m, ?_, ?_⟩
  · unfold rules.Tcp.retransmit_at
    simp only [hrto, bind_ok, hcur]
    simp only [front_spec s.sent view.head, bind_ok]
    exact Eq.trans (bind_two hrec hfl) hm
  · rw [hmv, hflv, hrecv, max_min_far]

/-- RFC 9293 section 3.8.3: the R2 deadline of a live connection,
`finalizeRest`'s `userDeadline` with `running` set, as stored. On a refresh
it is R2 after the later of now and the retransmission deadline the engine
just stored (`retransmit`, the spec's `rspec`); after an advance, or with
none set, R2 after the head entry's first transmission; else the deadline
before the event (`b`, the spec's `bt`). -/
theorem user_deadline_at_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (b : rules.Before) (bt : TcpSpec.Tcb)
    (bud : stored b.user_deadline bt.userDeadline) (refresh advanced : Bool)
    (retransmit : Option U64) (rspec : Option TcpSpec.Tick) (hr : stored retransmit rspec) :
    ∃ o, rules.Tcp.user_deadline_at W.asRef W.asMut W.clone W.services s b refresh advanced
        retransmit = ok o ∧
      stored o (if refresh then
          (TcpSpec.r2For t).map (fun d => max t.now (rspec.getD t.now) + d)
        else if advanced || bt.userDeadline.isNone then
          (TcpSpec.r2For t).map (fun d =>
            (t.outstanding.head?.map (fun e => e.firstSentAt)).getD t.now + d)
        else bt.userDeadline) := by
  have r := body.tcb
  obtain ⟨base, text, -, view, -⟩ := body.send
  have hnow : s.tcb.now.val = t.now := r.now
  have f63 : far = 2 ^ 63 := rfl
  obtain ⟨o, ho, hov⟩ := r2_for_spec W s t body
  have hnone : b.user_deadline.isNone = bt.userDeadline.isNone := by
    unfold stored at bud
    cases h1 : b.user_deadline <;> cases h2 : bt.userDeadline <;> rw [h1, h2] at bud <;>
      first | rfl | cases bud
  unfold rules.Tcp.user_deadline_at
  simp only [ho, bind_ok]
  cases refresh
  · -- No refresh.
    have hb : core.option.Option.is_none b.user_deadline = b.user_deadline.isNone := by
      cases b.user_deadline <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hb, hnone]
    cases hadv : (advanced || bt.userDeadline.isNone)
    · exact ⟨b.user_deadline, by simp, bud⟩
    · simp only [↓reduceIte]
      cases o with
      | none =>
        have hn : TcpSpec.r2For t = none := by rw [← hov]; rfl
        exact ⟨none, rfl, by rw [hn]; rfl⟩
      | some d =>
        have hd : TcpSpec.r2For t = some d.val := by rw [← hov]; rfl
        rw [hd]
        simp only [front_spec s.sent view.head, bind_ok]
        have entries := view.entries
        generalize t.outstanding = out at entries ⊢
        cases he : ringEntries s.sent with
        | nil =>
          rw [he] at entries
          cases entries
          obtain ⟨i, hi, hiv⟩ := later_spec s.tcb.now d
          refine ⟨some i, by simp [hi], ?_⟩
          simp [stored, hiv, hnow]
        | cons e es =>
          rw [he] at entries
          cases entries with
          | cons hrel _ =>
            obtain ⟨i, hi, hiv⟩ := later_spec e.first_sent_at d
            refine ⟨some i, by simp [hi], ?_⟩
            simp [stored, hiv, hrel.firstSentAt]
  · -- A refresh.
    simp only [↓reduceIte]
    cases o with
    | none =>
      have hn : TcpSpec.r2For t = none := by rw [← hov]; rfl
      exact ⟨none, rfl, by rw [hn]; rfl⟩
    | some d =>
      have hd : TcpSpec.r2For t = some d.val := by rw [← hov]; rfl
      rw [hd]
      cases retransmit with
      | none =>
        have hn : rspec = none := by
          unfold stored at hr
          cases h : rspec
          · rfl
          · rw [h] at hr; cases hr
        obtain ⟨i, hi, hiv⟩ := later_spec s.tcb.now d
        refine ⟨some i, by simp [hi], ?_⟩
        simp [stored, hiv, hnow, hn]
      | some a =>
        obtain ⟨x, hx⟩ : ∃ x, rspec = some x := by
          unfold stored at hr
          cases h : rspec with
          | none => rw [h] at hr; cases hr
          | some x => exact ⟨x, rfl⟩
        have hav : a.val = min x far := by
          unfold stored at hr
          rw [hx] at hr
          simpa using hr
        obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.now a)
        obtain ⟨i, hi, hiv⟩ := later_spec m d
        refine ⟨some i, by simp [hm, hi], ?_⟩
        simp only [stored, Option.map_some, hx, Option.getD_some, Option.some.injEq]
        rw [hiv, hmv, hav, hnow]
        omega

#print axioms retransmit_at_spec
#print axioms user_deadline_at_spec

end TcpEngineRefines
