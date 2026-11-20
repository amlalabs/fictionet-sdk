import TcpEngineRefines.TimerRows
import TcpEngineRefines.Timers.Rto
import TcpEngineRefines.ReportCount
import TcpEngineRefines.Events.TimeWait

/-! # The timers of `finalize` (`TcpConnection::timers`)

Step 5 of the TCP completion plan: `timers_spec`, the last part of
`finalize`. From the relation in the middle of an event, at the TCB that
`finishEffects` returned, the translated `timers` stores every timer
`finalizeRest` computes, each as stored (`min · far`), and changes nothing
but the TCB:

- the retransmission and R2 deadlines (`retransmit_at_spec`,
  `user_deadline_at_spec` in TimerRows.lean; RFC 6298 section 5, RFC 9293
  section 3.8.3), set only while sequence space is outstanding;
- the persist deadline (`persist_deadline_spec`) and the persist interval
  (RFC 9293 section 3.8.6.1). The interval is the RTO stopped at `far`, as
  `Tcb::rto` stops it, and `TcbRel.probeInterval` relates it in that form
  (audit D8);
- the keep-alive deadline (`keep_deadline_spec`; section 3.8.4);
- the override deadline (`override_deadline_spec`; section 3.8.6.2.1);
- the delayed ACK and its counters, settled when an ACK of RCV.NXT went
  out (section 3.8.6.3).

The engine's choice record sets no retransmission deadline of its own
(`choice` leaves `retransmitDeadline` none), so the spec's recommended
deadline is the one stored.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Rows -/

/-- After `set_deadline` of row `k`, every other row is as it was. -/
theorem row_other {tc : control.Tcb} {tt : timers.TimerTable 8#usize 8#usize} {k : Usize}
    {d : Option U64}
    (h : ∀ r, TimersProofs.specDeadline tt r =
      if r = k.val then d.map (·.val) else TimersProofs.specDeadline tc.timers r)
    {n : Nat} (ne : n ≠ k.val) {D : Option TcpSpec.Tick} (old : storedRow (row tc n) D) :
    storedRow (row { tc with timers := tt } n) D := by
  unfold storedRow row at *
  simp only [h, ne, ↓reduceIte]
  exact old

/-- After `set_deadline` of row `k` to `d`, row `k` stores `d`. -/
theorem row_same {tc : control.Tcb} {tt : timers.TimerTable 8#usize 8#usize} {k : Usize}
    {d : Option U64}
    (h : ∀ r, TimersProofs.specDeadline tt r =
      if r = k.val then d.map (·.val) else TimersProofs.specDeadline tc.timers r)
    {D : Option TcpSpec.Tick} (new : stored d D) :
    storedRow (row { tc with timers := tt } k.val) D := by
  unfold storedRow row
  simp only [h, ↓reduceIte]
  exact new

/-- The eight rows are different rows. -/
macro "rows_ne" : tactic =>
  `(tactic| (simp only [pending_val, application_val, time_wait_val, retransmit_val,
    ack_due_val, probe_val, override_val, keep_val] <;> decide))

/-! ## The spec's rows

`finalizeRest` sets every row in one record update. `overrideRow` is its
override deadline and `otherRest` its persist, keep-alive, override and
delayed-ACK part, each read from the TCB `t` that `finishEffects`
returned, with `before` the TCB before the event. -/

/-- RFC 9293 section 3.8.6.2.1: `finalizeRest`'s override deadline. -/
def overrideRow (before t : TcpSpec.Tcb) : Option TcpSpec.Tick :=
  if t.unsent.isEmpty || !TcpSpec.sending t || TcpSpec.payloadLimit t = 0 ||
      decide (t.sndUna +
        (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat) ≤
          t.sndNext) then none
  else if t.overrideAt.isNone || decide (before.sndNext < t.sndNext) then
    some (t.now + t.overrideTimeout)
  else t.overrideAt

/-- The persist, keep-alive, override and delayed-ACK rows of
`finalizeRest` (RFC 9293 sections 3.8.6.1, 3.8.4, 3.8.6.2.1, 3.8.6.3). -/
def otherRest (before t : TcpSpec.Tcb) (acked : Bool) : TcpSpec.Tcb :=
  { t with
    probeAt := if TcpSpec.persisting t then t.probeAt.or (some (t.now + t.rtt.rto)) else none,
    probeInterval := if before.probeAt.isNone then t.rtt.rto else t.probeInterval,
    keepAt := if TcpSpec.keepAliveEligible t then
      t.keepAt.or (some (t.lastReceived + t.keepIdle)) else none,
    overrideAt := overrideRow before t,
    ackDue := if acked then none else t.ackDue,
    unackedBytes := if acked then 0 else t.unackedBytes,
    unackedSegments := if acked then 0 else t.unackedSegments }

/-- RFC 6298 section 5: `finalizeRest`'s retransmission deadline. -/
def retransmitRow (before t : TcpSpec.Tcb) (c : TcpSpec.Choice) : Option TcpSpec.Tick :=
  let advanced := !TcpSpec.holdsSequence before.state || decide (before.sndUna < t.sndUna)
  let recommended := if advanced || TcpSpec.resent before t || t.retransmitAt.isNone then
      t.now + t.rtt.rto
    else t.retransmitAt.getD (t.now + t.rtt.rto)
  let recommended := max (TcpSpec.timerFloor t) recommended
  if !TcpSpec.live t then none
  else match c.retransmitDeadline with
    | some d => some (max recommended d)
    | none => some recommended

/-- RFC 9293 section 3.8.3: `finalizeRest`'s R2 deadline. -/
def userRow (before t : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool) :
    Option TcpSpec.Tick :=
  let advanced := !TcpSpec.holdsSequence before.state || decide (before.sndUna < t.sndUna)
  if !TcpSpec.live t then none
  else if refresh then
    (TcpSpec.r2For t).map (fun duration =>
      max t.now ((retransmitRow before t c).getD t.now) + duration)
  else if advanced || before.userDeadline.isNone then
    (TcpSpec.r2For t).map (fun duration =>
      (t.outstanding.head?.map (fun s => s.firstSentAt)).getD t.now + duration)
  else before.userDeadline

/-- The retransmission and R2 rows of `finalizeRest`. -/
def ruRows (before : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool) (t : TcpSpec.Tcb) :
    TcpSpec.Tcb :=
  { t with retransmitAt := retransmitRow before t c, userDeadline := userRow before t c refresh }

/-- `finalizeRest` is the retransmission and R2 rows, then the others. -/
theorem finalizeRest_rows (before : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool)
    (d : TcpSpec.Tcb × List TcpSpec.Effect) :
    (finalizeRest before c refresh d).1 =
      otherRest before (ruRows before c refresh d.1) (d.2.any (TcpSpec.carriesAck d.1.rcvNext)) :=
  rfl

/-- The persist row and interval, as `other_timers` stores them first. -/
def probeStep (before t : TcpSpec.Tcb) : TcpSpec.Tcb :=
  { t with
    probeAt := if TcpSpec.persisting t then t.probeAt.or (some (t.now + t.rtt.rto)) else none,
    probeInterval := if before.probeAt.isNone then t.rtt.rto else t.probeInterval }

/-- The keep-alive row. -/
def keepStep (t : TcpSpec.Tcb) : TcpSpec.Tcb :=
  { t with keepAt := if TcpSpec.keepAliveEligible t then
      t.keepAt.or (some (t.lastReceived + t.keepIdle)) else none }

/-- The override row. -/
def overrideStep (before t : TcpSpec.Tcb) : TcpSpec.Tcb :=
  { t with overrideAt := overrideRow before t }

/-- The delayed ACK and its counters. -/
def ackStep (acked : Bool) (t : TcpSpec.Tcb) : TcpSpec.Tcb :=
  { t with
    ackDue := if acked then none else t.ackDue,
    unackedBytes := if acked then 0 else t.unackedBytes,
    unackedSegments := if acked then 0 else t.unackedSegments }

/-- `otherRest` in the engine's order: each row reads only fields the
earlier rows keep. -/
theorem otherRest_steps (before t : TcpSpec.Tcb) (acked : Bool) :
    otherRest before t acked =
      ackStep acked (overrideStep before (keepStep (probeStep before t))) :=
  rfl

/-! ## The values -/

/-- RFC 9293 section 3.8.6.1: the persist deadline `finalizeRest` keeps or
starts, as stored, with the RTO getter's value `x`. -/
theorem persist_deadline_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (x : U64) (hx : x.val = min t.rtt.rto far) :
    ∃ p, rules.TcpConnection.persist_deadline W.asRef W.asMut W.clone W.services s x = ok p ∧
      stored p (if TcpSpec.persisting t then t.probeAt.or (some (t.now + t.rtt.rto))
        else none) := by
  have r := body.tcb
  have f63 : far = 2 ^ 63 := rfl
  have hnow : s.tcb.now.val = t.now := r.now
  unfold rules.TcpConnection.persist_deadline
  rw [persisting_spec W s t body, bind_ok]
  cases hp : TcpSpec.persisting t
  · exact ⟨none, by simp, rfl⟩
  · obtain ⟨cur, hcur, hcurv⟩ := deadline_spec s.tcb control.PROBE
    have hrow := r.probe
    unfold storedRow at hrow
    rw [← hcurv] at hrow
    simp only [↓reduceIte, hcur, bind_ok]
    cases cur with
    | none =>
      have hn : t.probeAt = none := by
        cases h : t.probeAt with
        | none => rfl
        | some _ => rw [h] at hrow; cases hrow
      obtain ⟨l, hl, hlv⟩ := later_spec s.tcb.now x
      refine ⟨some l, by simp [hl], ?_⟩
      simp only [stored, hn, Option.none_or, Option.map_some, Option.some.injEq]
      rw [hlv, hnow, hx]
      omega
    | some at' =>
      obtain ⟨p, hpv⟩ : ∃ p, t.probeAt = some p := by
        cases h : t.probeAt with
        | none => rw [h] at hrow; cases hrow
        | some p => exact ⟨p, rfl⟩
      refine ⟨some at', rfl, ?_⟩
      rw [hpv] at hrow ⊢
      simpa [stored] using hrow

/-- RFC 9293 section 3.8.4: the keep-alive deadline `finalizeRest` keeps
or starts, as stored. -/
theorem keep_deadline_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) :
    ∃ k, rules.TcpConnection.keep_deadline W.asRef W.asMut W.clone W.services s = ok k ∧
      stored k (if TcpSpec.keepAliveEligible t then
        t.keepAt.or (some (t.lastReceived + t.keepIdle)) else none) := by
  have r := body.tcb
  unfold rules.TcpConnection.keep_deadline
  rw [keep_alive_eligible_spec W s t body, bind_ok]
  cases hk : TcpSpec.keepAliveEligible t
  · exact ⟨none, by simp, rfl⟩
  · obtain ⟨cur, hcur, hcurv⟩ := deadline_spec s.tcb control.KEEP
    have hrow := r.keep
    unfold storedRow at hrow
    rw [← hcurv] at hrow
    simp only [↓reduceIte, hcur, bind_ok]
    cases cur with
    | none =>
      have hn : t.keepAt = none := by
        cases h : t.keepAt with
        | none => rfl
        | some _ => rw [h] at hrow; cases hrow
      obtain ⟨l, hl, hlv⟩ := later_spec s.tcb.last_received s.tcb.keep_idle
      refine ⟨some l, by simp [hl], ?_⟩
      simp only [stored, hn, Option.none_or, Option.map_some, Option.some.injEq]
      rw [hlv, r.lastReceived, r.keepIdle]
    | some at' =>
      obtain ⟨p, hpv⟩ : ∃ p, t.keepAt = some p := by
        cases h : t.keepAt with
        | none => rw [h] at hrow; cases hrow
        | some p => exact ⟨p, rfl⟩
      refine ⟨some at', rfl, ?_⟩
      rw [hpv] at hrow ⊢
      simpa [stored] using hrow

/-- The send buffer is empty exactly when the engine's count is zero. -/
theorem unsent_zero {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) : decide (s.unsent = 0#u64) = t.unsent.isEmpty := by
  obtain ⟨-, -, -, -, hlen, -⟩ := body.send
  cases h : t.unsent with
  | nil =>
    have : s.unsent.val = 0 := by rw [hlen, h]; rfl
    simp only [List.isEmpty_nil, decide_eq_true_eq]
    exact UScalar.eq_of_val_eq this
  | cons _ _ =>
    simp only [List.isEmpty_cons, decide_eq_false_iff_not]
    intro h0
    have : s.unsent.val = 0 := by rw [h0]; rfl
    rw [hlen, h] at this; simp at this

/-- RFC 9293 section 3.8.6.2.1: the override deadline `finalizeRest`
arms, restarts or keeps, as stored. `t0` is the TCB before the event. The
premises are those of the reads: the held text lies above RCV.NXT
(`payload_limit_spec`) and SND.UNA plus SND.WND fits a word
(`Positions.sendWindow`). -/
theorem override_deadline_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t t0 : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) {base : Int} {text : List UInt8}
    {b : rules.Before} (before : BeforeRel base text b t0)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    ∃ o, rules.TcpConnection.override_deadline W.asRef W.asMut W.clone W.services s b = ok o ∧
      stored o (overrideRow t0 t) := by
  have r := body.tcb
  have f63 : far = 2 ^ 63 := rfl
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have bnxt : (b.snd_next.val : Int) = t0.sndNext := before.sndNext
  obtain ⟨i, hi, hiv⟩ := payload_limit_spec W body serves above
  obtain ⟨u, hu, huv⟩ := usable_right_spec r fits
  have hz : decide (i = 0#u64) = decide (TcpSpec.payloadLimit t = 0) := by
    apply decide_eq_decide.mpr
    rw [← hiv]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  have hle : decide (u ≤ s.tcb.snd_next) = decide (t.sndUna +
      (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat) ≤
        t.sndNext) := by
    apply decide_eq_decide.mpr
    rw [← huv, ← nxt]
    show u.val ≤ s.tcb.snd_next.val ↔ _
    omega
  have hlt : decide (b.snd_next < s.tcb.snd_next) = decide (t0.sndNext < t.sndNext) := by
    apply decide_eq_decide.mpr
    rw [← bnxt, ← nxt]
    show b.snd_next.val < s.tcb.snd_next.val ↔ _
    omega
  unfold rules.TcpConnection.override_deadline overrideRow
  by_cases hz0 : s.unsent = 0#u64
  · have he : t.unsent.isEmpty = true := by rw [← unsent_zero body]; simp [hz0]
    simp only [hz0, ↓reduceIte]
    simp only [he, Bool.true_or, ↓reduceIte]
    exact ⟨none, rfl, rfl⟩
  have he : t.unsent.isEmpty = false := by rw [← unsent_zero body]; simp [hz0]
  simp only [hz0, ↓reduceIte]
  simp only [sending_spec r, hi, hu, bind_ok, hz, hle, decide_not, Bool.decide_eq_true, he,
    Bool.false_or]
  cases hst : (!TcpSpec.sending t || decide (TcpSpec.payloadLimit t = 0) ||
      decide (t.sndUna +
        (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat) ≤
          t.sndNext))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cur, hcur, hcurv⟩ := deadline_spec s.tcb control.OVERRIDE
    have hrow := r.override
    unfold storedRow at hrow
    rw [← hcurv] at hrow
    have hnone : cur.isNone = t.overrideAt.isNone := by
      cases h1 : cur <;> cases h2 : t.overrideAt <;> rw [h1, h2] at hrow <;>
        first | rfl | cases hrow
    have hcn : core.option.Option.is_none cur = cur.isNone := by cases cur <;> rfl
    simp only [hcur, bind_ok, hcn, hnone, hlt]
    cases hre : (t.overrideAt.isNone || decide (t0.sndNext < t.sndNext))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨cur, rfl, by unfold stored; rw [hrow]⟩
    · simp only [↓reduceIte]
      obtain ⟨l, hl, hlv⟩ := later_spec s.tcb.now s.tcb.override_timeout
      refine ⟨some l, by simp [hl], ?_⟩
      simp only [stored, Option.map_some, Option.some.injEq]
      rw [hlv, r.now, r.overrideTimeout]
  · simp only [↓reduceIte]
    exact ⟨none, rfl, rfl⟩

/-! ## The connection state across a TCB edit -/

/-- `Body` moves to a new engine TCB `tc` related to a spec TCB `t'` that
keeps what the rest of `Body` reads (`Keeps`), given that the send side's
shape keeps: `mid_tcb` without the queues. -/
theorem body_tcb {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    {t t' : TcpSpec.Tcb} {tc : control.Tcb} (b : Body W s t) (r : TcbRel tc t') (k : Keeps t t')
    (cur : ∀ base text, SendShape base text t → SendShape base text t') :
    Body W { s with tcb := tc } t' := by
  have hl : liveStamps t' = liveStamps t := by
    unfold liveStamps; rw [k.tsHistory, k.sndUna]
  have hb : TcpSpec.currentBoard t' = TcpSpec.currentBoard t := by
    unfold TcpSpec.currentBoard; rw [k.peerSacks, k.sndUna, k.sndNext]
  have w := b.window
  have bd := b.board
  refine ⟨r, ⟨w.shape, w.runs, by rw [k.rcvNext, k.peerFin]; exact w.next,
      by rw [k.ready]; exact w.ready, by rw [k.held]; exact w.held⟩, ?_,
    by rw [k.sendCapacity]; exact b.gather,
    ⟨bd.words, by rw [k.sndNext, k.sndUna]; exact bd.span, by rw [k.sndUna]; exact bd.una,
      by rw [k.sndUna, k.sndNext, hb]; exact bd.marked,
      by rw [k.sndUna, k.sndNext]; exact bd.clear, bd.count⟩,
    b.deferredLen, b.deferredFull, by rw [k.deferredSegments]; exact b.deferred,
    b.deferredExact,
    by rw [k.retainedSyn]; exact b.retained, b.retainedExact, b.retainedFormed,
    by rw [k.ipOptionOctets]; exact b.options,
    by rw [k.sentCapacity]; exact b.sentCapacity, by rw [k.now]; exact b.clock,
    by rw [k.receiveCapacity]; exact b.recvFits, by rw [k.sendCapacity]; exact b.sackFits⟩
  obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
  rw [hl, k.outstanding, k.unsent]
  exact ⟨base, text, rv, sv, hu, hu2, htext, cur base text c⟩

/-- A step that changes only the engine's TCB keeps `Mid` against the
same machine state: the queues, the staged effects, the deferred slots and
the frame are as they were. -/
theorem mid_of_body {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t' : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {tc : control.Tcb}
    (mid : Mid W s a t rel fx) (b : Body W { s with tcb := tc } t') :
    Mid W { s with tcb := tc } a t' rel fx :=
  { body := b
    outlets := ⟨mid.outlets.ip, mid.outlets.user⟩
    frame := ⟨mid.frame.pair, mid.frame.ipCapacity, mid.frame.userCapacity,
      mid.frame.batchReserve, mid.frame.choice, mid.frame.serves, mid.frame.recv,
      mid.frame.deferFits⟩
    staged := mid.staged
    releasing := mid.releasing
    released := mid.released
    owed := mid.owed }

/-! ## `other_timers` and `timers` -/

/-- RFC 9293 sections 3.8.6.1, 3.8.4, 3.8.6.2.1 and 3.8.6.3: the persist,
keep-alive, override and delayed-ACK rows, as `finalizeRest` sets them,
each stored; only the TCB changes. -/
theorem other_timers_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    {t t0 : TcpSpec.Tcb} (body : Body W s t) (serves : W.Serves s.services)
    {base : Int} {text : List UInt8} {b : rules.Before} (before : BeforeRel base text b t0)
    (acked : Bool) (above : ∀ e ∈ t.held, t.rcvNext < e.1)
    (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    ∃ tc, rules.TcpConnection.other_timers W.asRef W.asMut W.clone W.services s b acked =
        ok { s with tcb := tc } ∧
      Body W { s with tcb := tc } (otherRest t0 t acked) := by
  have r := body.tcb
  -- The persist row and the interval.
  obtain ⟨x, hx, hxv⟩ := rto_spec r
  obtain ⟨p, hp, hpv⟩ := persist_deadline_spec W body x hxv
  obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec s.tcb r.table control.PROBE
    (by rw [probe_val]; omega) p
  have hn : core.option.Option.is_none b.probe_at = t0.probeAt.isNone := by
    have h := before.probeAt
    unfold stored at h
    cases h1' : b.probe_at <;> cases h2' : t0.probeAt <;> rw [h1', h2'] at h <;>
      first | rfl | cases h
  obtain ⟨iv, hivr, hiv⟩ : ∃ iv,
      rules.TcpConnection.persist_interval W.asRef W.asMut W.clone W.services s b x = ok iv ∧
      iv.val = min (if t0.probeAt.isNone then t.rtt.rto else t.probeInterval) far := by
    unfold rules.TcpConnection.persist_interval
    rw [hn]
    cases t0.probeAt.isNone
    · exact ⟨_, rfl, r.probeInterval⟩
    · exact ⟨_, rfl, hxv⟩
  have rel1 : TcbRel { s.tcb with timers := tt1, probe_interval := iv }
      (probeStep t0 t) :=
    { r with
      table := i1
      probe := row_same r1 hpv
      probeInterval := hiv
      pending := row_other r1 (by rows_ne) r.pending
      application := row_other r1 (by rows_ne) r.application
      timeWait := row_other r1 (by rows_ne) r.timeWait
      retransmit := row_other r1 (by rows_ne) r.retransmit
      ackDue := row_other r1 (by rows_ne) r.ackDue
      override := row_other r1 (by rows_ne) r.override
      keep := row_other r1 (by rows_ne) r.keep }
  have k1 : Keeps t (probeStep t0 t) := by constructor <;> rfl
  have body1 := body_tcb body rel1 k1 (SendShape.keep k1 rfl)
  -- The keep-alive row.
  obtain ⟨kp, hk, hkv⟩ := keep_deadline_spec W body1
  obtain ⟨tt2, h2, i2, r2⟩ := set_deadline_spec { s.tcb with timers := tt1, probe_interval := iv }
    rel1.table control.KEEP
    (by rw [keep_val]; omega) kp
  have rel2 : TcbRel { s.tcb with timers := tt2, probe_interval := iv }
      (keepStep (probeStep t0 t)) :=
    { rel1 with
      table := i2
      keep := row_same r2 hkv
      pending := row_other r2 (by rows_ne) rel1.pending
      application := row_other r2 (by rows_ne) rel1.application
      timeWait := row_other r2 (by rows_ne) rel1.timeWait
      retransmit := row_other r2 (by rows_ne) rel1.retransmit
      ackDue := row_other r2 (by rows_ne) rel1.ackDue
      probe := row_other r2 (by rows_ne) rel1.probe
      override := row_other r2 (by rows_ne) rel1.override }
  have k2 : Keeps (probeStep t0 t) (keepStep (probeStep t0 t)) := by constructor <;> rfl
  have body2 := body_tcb body1 rel2 k2 (SendShape.keep k2 rfl)
  -- The override row.
  obtain ⟨ov, ho, hov⟩ := override_deadline_spec W body2 serves before above fits
  obtain ⟨tt3, h3, i3, r3⟩ := set_deadline_spec { s.tcb with timers := tt2, probe_interval := iv }
    rel2.table control.OVERRIDE
    (by rw [override_val]; omega) ov
  have rel3 : TcbRel { s.tcb with timers := tt3, probe_interval := iv }
      (overrideStep t0 (keepStep (probeStep t0 t))) :=
    { rel2 with
      table := i3
      override := row_same r3 hov
      pending := row_other r3 (by rows_ne) rel2.pending
      application := row_other r3 (by rows_ne) rel2.application
      timeWait := row_other r3 (by rows_ne) rel2.timeWait
      retransmit := row_other r3 (by rows_ne) rel2.retransmit
      ackDue := row_other r3 (by rows_ne) rel2.ackDue
      probe := row_other r3 (by rows_ne) rel2.probe
      keep := row_other r3 (by rows_ne) rel2.keep }
  have k3 : Keeps (keepStep (probeStep t0 t)) (overrideStep t0 (keepStep (probeStep t0 t))) := by
    constructor <;> rfl
  have body3 := body_tcb body2 rel3 k3 (SendShape.keep k3 rfl)
  rw [otherRest_steps]
  cases acked
  · -- No ACK of RCV.NXT went out: the delayed ACK stays.
    refine ⟨_, ?_, body3⟩
    unfold rules.TcpConnection.other_timers
    simp only [hx, hp, hivr, h1, bind_ok]
    simp only [hk, h2, ho, h3, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · -- RFC 9293 section 3.8.6.3: an ACK of RCV.NXT settles the delayed ACK.
    obtain ⟨tt4, h4, i4, r4⟩ := set_deadline_spec { s.tcb with timers := tt3, probe_interval := iv }
      rel3.table control.ACK_DUE
      (by rw [ack_due_val]; omega) none
    have rel4 : TcbRel { s.tcb with timers := tt4, probe_interval := iv, unacked_bytes := 0#u64, unacked_segments := 0#u64 }
        (ackStep true (overrideStep t0 (keepStep (probeStep t0 t)))) :=
      { rel3 with
        table := i4
        ackDue := row_same r4 rfl
        unackedBytes := rfl
        unackedSegments := rfl
        pending := row_other r4 (by rows_ne) rel3.pending
        application := row_other r4 (by rows_ne) rel3.application
        timeWait := row_other r4 (by rows_ne) rel3.timeWait
        retransmit := row_other r4 (by rows_ne) rel3.retransmit
        probe := row_other r4 (by rows_ne) rel3.probe
        override := row_other r4 (by rows_ne) rel3.override
        keep := row_other r4 (by rows_ne) rel3.keep }
    have k4 : Keeps (overrideStep t0 (keepStep (probeStep t0 t)))
        (ackStep true (overrideStep t0 (keepStep (probeStep t0 t)))) := by constructor <;> rfl
    have m4 := body_tcb body3 rel4 k4 (SendShape.keep k4 rfl)
    refine ⟨_, ?_, m4⟩
    unfold rules.TcpConnection.other_timers
    simp only [hx, hp, hivr, h1, bind_ok]
    simp only [hk, h2, ho, h3, h4, bind_ok, ↓reduceIte]

/-- RFC 6298 section 5 and RFC 9293 sections 3.8.3, 3.8.4 and 3.8.6:
`timers` is `finalizeRest` on the TCB `t` that `finishEffects` returned
(with its effects `effects`), every deadline as stored, and changes
nothing but the TCB. `resent` and `acked` are the spec's (the caller's
`advise` and `finish_effects` give them). `serves` is `Frame.serves`;
`above` and `fits` are the reads' premises, `Tcb.HeldWf` and
`Positions.sendWindow` of `t` (`finalize` keeps both from the step's). -/
theorem timers_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t t0 : TcpSpec.Tcb}
    {base : Int} {text : List UInt8} {b : rules.Before} (c : TcpSpec.Choice)
    (hc : choice s.choice = c) (body : Body W s t) (serves : W.Serves s.services)
    (before : BeforeRel base text b t0) (refresh : Bool) (effects : List TcpSpec.Effect)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    ∃ tc, rules.TcpConnection.timers W.asRef W.asMut W.clone W.services s b refresh (TcpSpec.resent t0 t)
        (effects.any (TcpSpec.carriesAck t.rcvNext)) = ok { s with tcb := tc } ∧
      Body W { s with tcb := tc } (finalizeRest t0 c refresh (t, effects)).1 := by
  rw [finalizeRest_rows]
  dsimp only
  have r := body.tcb
  have hrd : c.retransmitDeadline = none := by rw [← hc]; rfl
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have buna : (b.snd_una.val : Int) = t0.sndUna := before.sndUna
  have hlt : (b.snd_una < s.tcb.snd_una) ↔ (t0.sndUna < t.sndUna) := by
    rw [← buna, ← una]
    show b.snd_una.val < s.tcb.snd_una.val ↔ _
    omega
  unfold rules.TcpConnection.timers
  simp only [live_spec r, holds_sequence_spec, before.state, bind_ok, hlt, decide_not,
    Bool.decide_eq_true]
  cases hrun : TcpSpec.live t
  · -- Nothing outstanding: no retransmission or R2 deadline.
    obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec s.tcb r.table control.RETRANSMIT
      (by rw [retransmit_val]; omega) none
    have hra : retransmitRow t0 t c = none := by simp [retransmitRow, hrun]
    have hud : userRow t0 t c refresh = none := by simp [userRow, hrun]
    have rel1 : TcbRel { s.tcb with timers := tt1, user_deadline := none }
        (ruRows t0 c refresh t) :=
      { r with
        table := i1
        userDeadline := by show stored none (userRow t0 t c refresh); rw [hud]; rfl
        retransmit := row_same r1 (by show stored none (retransmitRow t0 t c); rw [hra]; rfl)
        pending := row_other r1 (by rows_ne) r.pending
        application := row_other r1 (by rows_ne) r.application
        timeWait := row_other r1 (by rows_ne) r.timeWait
        ackDue := row_other r1 (by rows_ne) r.ackDue
        probe := row_other r1 (by rows_ne) r.probe
        override := row_other r1 (by rows_ne) r.override
        keep := row_other r1 (by rows_ne) r.keep }
    have k1 : Keeps t (ruRows t0 c refresh t) := by constructor <;> rfl
    obtain ⟨tc, htc, m⟩ := other_timers_spec W (body_tcb body rel1 k1 (SendShape.keep k1 rfl))
      serves before (effects.any (TcpSpec.carriesAck t.rcvNext)) above fits
    refine ⟨tc, ?_, m⟩
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, h1]
    exact htc
  · -- RFC 6298 section 5 and RFC 9293 section 3.8.3 while sequence space is outstanding.
    obtain ⟨R, hR, hRv⟩ := retransmit_at_spec W body
      ((!TcpSpec.holdsSequence t0.state || decide (t0.sndUna < t.sndUna)) || TcpSpec.resent t0 t)
    obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec s.tcb r.table control.RETRANSMIT
      (by rw [retransmit_val]; omega) (some R)
    have hra : stored (some R) (retransmitRow t0 t c) := by
      simp only [retransmitRow, hrun, hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [stored, Option.map_some, Option.some.injEq]
      exact hRv
    have rel1 : TcbRel { s.tcb with timers := tt1 } { t with retransmitAt := retransmitRow t0 t c } :=
      { r with
        table := i1
        retransmit := row_same r1 hra
        pending := row_other r1 (by rows_ne) r.pending
        application := row_other r1 (by rows_ne) r.application
        timeWait := row_other r1 (by rows_ne) r.timeWait
        ackDue := row_other r1 (by rows_ne) r.ackDue
        probe := row_other r1 (by rows_ne) r.probe
        override := row_other r1 (by rows_ne) r.override
        keep := row_other r1 (by rows_ne) r.keep }
    have k1 : Keeps t { t with retransmitAt := retransmitRow t0 t c } := by constructor <;> rfl
    have body1 := body_tcb body rel1 k1 (SendShape.keep k1 rfl)
    obtain ⟨o, ho, hov⟩ := user_deadline_at_spec W body1 b t0 before.userDeadline refresh
      (!TcpSpec.holdsSequence t0.state || decide (t0.sndUna < t.sndUna)) (some R)
      (retransmitRow t0 t c) hra
    have hud : stored o (userRow t0 t c refresh) := by
      simp only [userRow, hrun, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hov
    have rel2 : TcbRel { s.tcb with timers := tt1, user_deadline := o } (ruRows t0 c refresh t) :=
      { rel1 with userDeadline := hud }
    have k2 : Keeps { t with retransmitAt := retransmitRow t0 t c } (ruRows t0 c refresh t) := by
      constructor <;> rfl
    obtain ⟨tc, htc, m⟩ := other_timers_spec W (body_tcb body1 rel2 k2 (SendShape.keep k2 rfl))
      serves before (effects.any (TcpSpec.carriesAck t.rcvNext)) above fits
    refine ⟨tc, ?_, m⟩
    simp only [↓reduceIte, bind_ok, hR, h1, ho]
    exact htc

/-- `timers_spec` in the middle of an event: everything but the TCB is as
it was, so `Mid` against the same machine state holds after `timers`. -/
theorem timers_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t0 : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {base : Int} {text : List UInt8}
    {b : rules.Before} (c : TcpSpec.Choice) (hc : choice s.choice = c)
    (mid : Mid W s a t rel fx) (before : BeforeRel base text b t0) (refresh : Bool)
    (effects : List TcpSpec.Effect) (above : ∀ e ∈ t.held, t.rcvNext < e.1)
    (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    ∃ tc, rules.TcpConnection.timers W.asRef W.asMut W.clone W.services s b refresh (TcpSpec.resent t0 t)
        (effects.any (TcpSpec.carriesAck t.rcvNext)) = ok { s with tcb := tc } ∧
      Mid W { s with tcb := tc } a (finalizeRest t0 c refresh (t, effects)).1 rel fx := by
  obtain ⟨tc, h, bd⟩ := timers_spec W c hc mid.body mid.frame.serves before refresh effects
    above fits
  exact ⟨tc, h, mid_of_body mid bd⟩

#print axioms row_other
#print axioms row_same
#print axioms persist_deadline_spec
#print axioms keep_deadline_spec
#print axioms override_deadline_spec
#print axioms finalizeRest_rows
#print axioms other_timers_spec
#print axioms timers_spec
#print axioms timers_mid
#print axioms body_tcb
#print axioms mid_of_body

end TcpEngineRefines
