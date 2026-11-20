import TcpEngineRefines.Wake
import TcpEngineSpec.CoreRoom

/-! # The trunk: what every event shares

Step 5 of the TCP completion plan. Every translated event runs
`before`, its core, then `finalize` (lib.rs `command_event`,
`below_event`, `poll_event`, ...). The spec's `finalize` reads the TCB as
it was before the event (`TcpSpec.finalize before ..`, RFC 6298 section 5
and RFC 9293 sections 3.8.3 and 3.8.6): its state, SND.UNA, SND.NXT,
SND.WND, the user and persist deadlines, cwnd, the head of the
retransmission queue, and the timestamp state.

`BeforeRel base text b t` says the engine's snapshot `b` (`rules::Before`) holds those
fields of the spec TCB `t`, the head of the queue read against the send
buffer's text `text` from `base`; `before_spec` proves the translated
`before` takes it from any engine whose connection state is `t` (`Body`),
with the `base` and `text` of that engine's send buffer and queue
(`RangesView`, `SentView`), so the head's text is the engine's (Fable's
round-15 finding 2).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The fields of the spec TCB `finalize` reads from before the event. -/
structure BeforeRel (base : Int) (text : List UInt8) (b : rules.Before) (t : TcpSpec.Tcb) : Prop where
  state : state b.state = t.state
  sndUna : spos b.snd_una t.sndUna
  sndNext : spos b.snd_next t.sndNext
  sndWindow : b.snd_window.val = t.sndWindow
  userDeadline : stored b.user_deadline t.userDeadline
  probeAt : stored b.probe_at t.probeAt
  cwnd : b.cwnd.val = t.congestion.cwnd
  /-- RFC 6298 section 5: the head of the retransmission queue
  (`resent`, the R1 advice, `timerFloor`). -/
  head : List.Forall₂ (SentRel base text) b.head.toList t.outstanding.head?.toList
  timestampsActive : b.timestamps_active = t.timestampsActive
  tsRecent : b.ts_recent.map (fun x => (seq x.1, x.2.val)) = t.tsRecent

theorem forall₂_head {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ R l.head?.toList l'.head?.toList
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h _ => .cons h .nil

/-- `Tcb::deadline` of a row reads the timer table's row, as stored. -/
theorem deadline_spec (tc : control.Tcb) (k : Usize) :
    ∃ r, control.Tcb.deadline tc k = ok r ∧ r.map (·.val) = row tc k.val := by
  obtain ⟨r, hr, hv⟩ := TimersProofs.deadline_spec tc.timers k
  refine ⟨r, ?_, ?_⟩
  · unfold control.Tcb.deadline
    rw [hr, bind_ok]
    cases r <;> rfl
  · rw [hv]
    rfl

/-- The translated `before` takes the snapshot `finalize` reads. -/
theorem before_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    ∃ b, rules.TcpConnection.before W.asRef W.asMut W.clone W.services s = ok b ∧
      ∃ base text, RangesView W s.ranges base text ∧
        SentView s.sent base text t.outstanding (liveStamps t) ∧ BeforeRel base text b t := by
  have r := body.tcb
  obtain ⟨base, text, ranges, view, -⟩ := body.send
  obtain ⟨o, ho, hov⟩ := deadline_spec s.tcb control.PROBE
  have probe := r.probe
  unfold storedRow at probe
  unfold rules.TcpConnection.before
  rw [ho, bind_ok, front_spec s.sent view.head, bind_ok]
  refine ⟨_, rfl, base, text, ranges, view, ⟨r.state, r.sndUna, r.sndNext, r.sndWindow,
    r.userDeadline, ?_, ?_,
    forall₂_head view.entries, r.timestampsActive, r.tsRecent⟩⟩
  · unfold stored
    rw [hov, probe]
  · have hc := congrArg TcpSpec.Congestion.cwnd r.congestion
    simpa [cong] using hc

#print axioms before_spec

/-! ## `finalize`, in three parts

`TcpSpec.finalize before c refresh after effects` is, in order: the R1
advice and the CWR mark (`advised`, `adviceFx`), `finishEffects` of the
result, and the timers of the rest (`finalizeRest`). `finalize_split`
proves the spec function is exactly this composition. The Rust runs the
same three parts (`TcpConnection::advise`, `finish_effects`, `timers`). -/

/-- RFC 9293 section 3.8.3 (R1): `finalize` advises IP after a
retransmission of the head entry once it has been sent R1 times. -/
def adviceOf (before after : TcpSpec.Tcb) : Bool :=
  TcpSpec.resent before after &&
    decide (after.r1 ≤ (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0)

/-- The negative advice `finalize` adds. -/
def adviceIp (before after : TcpSpec.Tcb) : List TcpSpec.Effect :=
  if adviceOf before after then [.negativeAdvice] else []

/-- The delivery problem `finalize` reports, the first time R1 is reached. -/
def adviceUser (before after : TcpSpec.Tcb) : List TcpSpec.Effect :=
  if adviceOf before after &&
      decide ((before.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0 < after.r1) &&
      after.reportDelivery then [.deliveryProblem]
  else []

/-- The effects `finalize` adds after the event's own. -/
def adviceFx (before after : TcpSpec.Tcb) : List TcpSpec.Effect :=
  adviceIp before after ++ adviceUser before after

/-- RFC 3168 section 6.1.2: the TCB `finalize` hands `finishEffects`, with
CWR pending after a window reduction. -/
def advised (before after : TcpSpec.Tcb) : TcpSpec.Tcb :=
  let reduced := after.ecnActive && decide (after.congestion.cwnd < before.congestion.cwnd)
  { after with
    cwrPending := after.cwrPending || reduced,
    congestionEnd := if reduced then max after.sndNext after.congestionEnd else after.congestionEnd }

/-- The rest of `TcpSpec.finalize`, after `finishEffects` returned
`decorated`. Its `resent` reads the queue after `finishEffects`, which leaves the
queue as the event left it (`finishEffects_outstanding`). -/
def finalizeRest (before : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool)
    (decorated : TcpSpec.Tcb × List TcpSpec.Effect) : TcpSpec.Tcb × List TcpSpec.Effect :=
  let after := decorated.1
  let effects := decorated.2
  let running := TcpSpec.live after
  let advanced := !TcpSpec.holdsSequence before.state || decide (before.sndUna < after.sndUna)
  let acked := effects.any (TcpSpec.carriesAck after.rcvNext)
  let recommended := if advanced || TcpSpec.resent before after || after.retransmitAt.isNone then
      after.now + after.rtt.rto
    else after.retransmitAt.getD (after.now + after.rtt.rto)
  let recommended := max (TcpSpec.timerFloor after) recommended
  let retransmitAt := if !running then none
    else match c.retransmitDeadline with
      | some d => some (max recommended d)
      | none => some recommended
  ({ after with
     retransmitAt,
     userDeadline := if !running then none
       else if refresh then
         (TcpSpec.r2For after).map (fun duration =>
           max after.now (retransmitAt.getD after.now) + duration)
       else if advanced || before.userDeadline.isNone then
         (TcpSpec.r2For after).map (fun duration =>
           (after.outstanding.head?.map (fun s => s.firstSentAt)).getD after.now + duration)
       else before.userDeadline,
     probeAt := if TcpSpec.persisting after then after.probeAt.or (some (after.now + after.rtt.rto))
       else none,
     probeInterval := if before.probeAt.isNone then after.rtt.rto else after.probeInterval,
     keepAt := if TcpSpec.keepAliveEligible after then
       after.keepAt.or (some (after.lastReceived + after.keepIdle)) else none,
     overrideAt := if after.unsent.isEmpty || !TcpSpec.sending after ||
         TcpSpec.payloadLimit after = 0 ||
         decide (after.sndUna +
           (min after.sndWindow (after.congestion.cwnd + TcpSpec.limitedTransmit after.congestion) :
             Nat) ≤ after.sndNext) then none
       else if after.overrideAt.isNone || decide (before.sndNext < after.sndNext) then
         some (after.now + after.overrideTimeout)
       else after.overrideAt,
     ackDue := if acked then none else after.ackDue,
     unackedBytes := if acked then 0 else after.unackedBytes,
     unackedSegments := if acked then 0 else after.unackedSegments }, effects)

/-- `TcpSpec.finalize` is the advice, then `finishEffects`, then the rest. -/
theorem finalize_split (before : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool)
    (after : TcpSpec.Tcb) (effects : List TcpSpec.Effect) :
    TcpSpec.finalize before c refresh after effects =
      finalizeRest before c refresh
        (TcpSpec.finishEffects before (advised before after) (effects ++ adviceFx before after)) := by
  rw [adviceFx, ← List.append_assoc]
  rfl

theorem foldl_keeps {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_keeps P f hf l (f a b) (hf a b h)

/-- `finishEffects` leaves the retransmission queue as the event left it:
it decorates segments and records what they announce, nothing more. -/
theorem finishEffects_outstanding (before t : TcpSpec.Tcb) (effects : List TcpSpec.Effect) :
    (TcpSpec.finishEffects before t effects).1.outstanding = t.outstanding := by
  unfold TcpSpec.finishEffects
  refine foldl_keeps (fun acc : TcpSpec.Tcb × List TcpSpec.Effect => acc.1.outstanding = t.outstanding)
    _ ?_ _ (t, []) rfl
  intro acc e h
  cases e <;> exact h

/-! ## The start of an event -/

/-- Nothing is taken from an array's first zero places. -/
theorem taken_zero_len {α : Type} {N : Usize} (a : Array (Option α) N) {len : Usize}
    (h : len.val = 0) : taken a len = [] := by
  simp [taken, h]

/-- Every event starts from the relation in the middle of an event with the
spec TCB of the machine state, nothing released and nothing staged. The
second part (`releasing = 0`) is the `quiet` premise of `hold_release_mid`
and `finish_batch_core`. -/
theorem Rel.mid {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    (rel : Rel W s a) : Mid W s a a.engine.tcb [] [] ∧ s.releasing.val = 0 := by
  have o := rel.outlets
  have f := rel.frame
  have staged : s.fx_len.val ≤ 24 ∧ (∀ o ∈ s.fx.val.take s.fx_len.val, o.isSome) ∧
      ([] : List TcpSpec.Effect) = (taken s.fx s.fx_len).map (effect W.view) ∧
      ∀ p, rules.Fx.Segment p ∈ taken s.fx s.fx_len → Built W.view p := by
    refine ⟨by rw [rel.idle.1]; omega, fun o ho => ?_, ?_, ?_⟩
    · rw [rel.idle.1, List.take_zero] at ho
      cases ho
    · rw [taken_zero_len _ rel.idle.1]; rfl
    · simp [taken_zero_len _ rel.idle.1]
  have released : ([] : List TcpSpec.Effect) = releasedFx W s := by
    rw [releasedFx, taken_zero_len _ rel.idle.2]; rfl
  exact
    ⟨{ body := rel.body
       outlets := ⟨o.ip, o.user⟩
       frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
       staged := staged
       releasing := Or.inl rel.idle.2
       released := released
       owed := rel.owed },
     rel.idle.2⟩

#print axioms Rel.mid

/-! ## Staging an effect (`push_fx`) -/

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (lt : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [lt, ↓reduceIte]
  rw [List.take_append]
  have : (l.take i).length = i := by simp; omega
  rw [this, Nat.add_sub_cancel_left, List.take_of_length_le (by omega)]
  simp

/-- `push_fx` with room stages `x` after the effects staged so far. -/
theorem push_fx_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (x : rules.Fx B)
    (lt : s.fx_len.val < 24) :
    ∃ l : Usize, l.val = s.fx_len.val + 1 ∧
      rules.TcpConnection.push_fx W.asRef W.asMut W.clone W.services s x =
        ok { s with fx := s.fx.set s.fx_len (some x), fx_len := l } := by
  have len : s.fx.length = 24 := by simp [s.fx.property]
  have h : s.fx_len < rules.FX := by unfold rules.FX; scalar_tac
  have h24 : s.fx_len < 24#usize := by scalar_tac
  obtain ⟨l, hl, hlv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := s.fx_len) (y := 1#usize)
    (by scalar_tac))
  refine ⟨l, by rw [hlv]; rfl, ?_⟩
  unfold rules.TcpConnection.push_fx
  obtain ⟨⟨o, back⟩, hm, -, hb⟩ := TableProofs.ok_of_spec
    (Array.index_mut_usize_spec s.fx s.fx_len (by rw [len]; exact lt))
  obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
    (Array.update_spec (back o) s.fx_len (some x) (by rw [hb]; simp [len, lt]))
  have ea : a1 = s.fx.set s.fx_len (some x) := by
    rw [ha1v, hb, Array.eq_iff]
    simp only [Array.set_val_eq, List.set_set]
  simp only [h, ↓reduceIte, hm, bind_ok, hl]
  simp [massert, h24, ha1, ea]

/-- The staged effects after a push: the ones before, then `x`. -/
theorem taken_set {α : Type} {N : Usize} (a : Array (Option α) N) (len l : Usize) (x : α)
    (lt : len.val < N.val) (hl : l.val = len.val + 1) :
    taken (a.set len (some x)) l = taken a len ++ [x] ∧
      ((∀ o ∈ a.val.take len.val, o.isSome) →
        ∀ o ∈ (a.set len (some x)).val.take l.val, o.isSome) := by
  have hlen : len.val < a.val.length := by rw [a.property]; exact lt
  have e : (a.set len (some x)).val.take l.val = a.val.take len.val ++ [some x] := by
    rw [hl, Array.set_val_eq, take_set_succ _ _ _ hlen]
  refine ⟨?_, fun full o ho => ?_⟩
  · unfold taken
    rw [e, List.filterMap_append]
    simp
  · rw [e] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact full o ho
    · simp at ho; rw [ho]; rfl

/-- The relation in the middle of an event keeps across a push with room. -/
theorem push_fx_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (x : rules.Fx B)
    (room : fx.length < 24) (built : ∀ p, x = rules.Fx.Segment p → Built W.view p) :
    ∃ s', rules.TcpConnection.push_fx W.asRef W.asMut W.clone W.services s x = ok s' ∧
      s'.tcb = s.tcb ∧ Mid W s' a t rel (fx ++ [effect W.view x]) := by
  obtain ⟨le, full, hfx, exactFx⟩ := mid.staged
  have flen : fx.length = s.fx_len.val := by
    rw [hfx, List.length_map]; exact taken_length _ _ (by simpa using le) full
  obtain ⟨l, hl, hpush⟩ := push_fx_spec W s x (by omega)
  obtain ⟨ht, hfull⟩ := taken_set s.fx s.fx_len l x (by simp; omega) hl
  refine ⟨_, hpush, rfl, ?_⟩
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  exact
    { body := ⟨b.tcb, b.window, b.send, b.gather, b.board, b.deferredLen, b.deferredFull,
        b.deferred, b.deferredExact, b.retained, b.retainedExact, b.retainedFormed,
        b.options, b.sentCapacity, b.clock, b.recvFits, b.sackFits⟩
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := ⟨by simp only; omega, hfull full,
        by rw [ht, hfx, List.map_append]; rfl, fun p hp => by
          rw [ht, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | hp
          · exact exactFx p hp
          · exact built p hp.symm⟩
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }


/-! ## The advice (`TcpConnection::advise`) -/

theorem opt_forall₂ {α β : Type} {R : α → β → Prop} {o : Option α} {p : Option β}
    (h : List.Forall₂ R o.toList p.toList) :
    (o = none ∧ p = none) ∨ ∃ x y, o = some x ∧ p = some y ∧ R x y := by
  cases o <;> cases p <;> simp_all

/-- How many times the head entry has been retransmitted (`finalize`'s
`count` and `oldCount`). -/
def countOf (t : TcpSpec.Tcb) : Nat :=
  (t.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0

/-- RFC 6298 section 5: the translated `head_counts` is `TcpSpec.resent`
and the head's retransmission counts after and before the event. -/
theorem head_counts_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t0 : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {base : Int} {text : List UInt8}
    {b : rules.Before} (mid : Mid W s a t rel fx) (before : BeforeRel base text b t0) :
    ∃ c oc : U64, rules.TcpConnection.head_counts W.asRef W.asMut W.clone W.services s b =
        ok ⟨TcpSpec.resent t0 t, c, oc⟩ ∧ c.val = countOf t ∧ oc.val = countOf t0 := by
  obtain ⟨base1, text1, -, view, -⟩ := mid.body.send
  have hf := front_spec s.sent view.head
  unfold rules.TcpConnection.head_counts
  rw [hf, bind_ok]
  rcases opt_forall₂ (forall₂_head view.entries) with ⟨he, ht⟩ | ⟨e, x, he, ht, rx⟩ <;>
    rcases opt_forall₂ before.head with ⟨hb, ht0⟩ | ⟨e0, x0, hb, ht0, rx0⟩
  · refine ⟨0#u64, 0#u64, ?_, ?_, ?_⟩
    · simp [he, hb, TcpSpec.resent, ht, ht0]
    · simp [countOf, ht]
    · simp [countOf, ht0]
  · obtain ⟨oc, hoc, hocv⟩ := TableProofs.ok_of_spec (sub0_spec e0.transmissions 1#u64)
    refine ⟨0#u64, oc, ?_, ?_, ?_⟩
    · simp [he, hb, hoc, TcpSpec.resent, ht, ht0]
    · simp [countOf, ht]
    · simp [countOf, ht0, hocv, rx0.transmissions]
  · obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (sub0_spec e.transmissions 1#u64)
    refine ⟨c, 0#u64, ?_, ?_, ?_⟩
    · simp [he, hb, hc, TcpSpec.resent, ht, ht0]
    · simp [countOf, ht, hcv, rx.transmissions]
    · simp [countOf, ht0]
  · obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (sub0_spec e.transmissions 1#u64)
    obtain ⟨oc, hoc, hocv⟩ := TableProofs.ok_of_spec (sub0_spec e0.transmissions 1#u64)
    refine ⟨c, oc, ?_, ?_, ?_⟩
    · have st : (e0.start = e.start) ↔ x0.start = x.start := by
        have h1 := rx0.start
        have h2 := rx.start
        unfold spos at h1 h2
        constructor
        · intro h; rw [← h1, ← h2, h]
        · intro h; apply UScalar.eq_of_val_eq; omega
      simp only [he, hb, hc, hoc, bind_ok, TcpSpec.resent, ht, ht0]
      simp [st, rx0.transmissions, rx.transmissions]
    · simp [countOf, ht, hcv, rx.transmissions]
    · simp [countOf, ht0, hocv, rx0.transmissions]


/-- The staged advice: with room for two effects, the translated R1 advice
is `adviceFx`, and the TCB is unchanged. -/
theorem advice_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t0 : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (c oc : U64)
    (hc : c.val = countOf t) (hoc : oc.val = countOf t0) (room : fx.length + 2 ≤ 24) :
    ∃ s1, (if TcpSpec.resent t0 t && decide (s.tcb.r1 ≤ c) then
        do
        let s2 ← rules.TcpConnection.push_fx W.asRef W.asMut W.clone W.services s rules.Fx.NegativeAdvice
        if decide (oc < s2.tcb.r1) && s2.tcb.report_delivery then
          rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s2 types.Notice.DeliveryProblem
        else ok s2
      else ok s) = ok s1 ∧ s1.tcb = s.tcb ∧ Mid W s1 a t rel (fx ++ adviceFx t0 t) := by
  have r1 := mid.body.tcb.r1
  have rd := mid.body.tcb.reportDelivery
  have advice : (TcpSpec.resent t0 t && decide (s.tcb.r1 ≤ c)) = adviceOf t0 t := by
    have hle : decide (s.tcb.r1 ≤ c) = decide (t.r1 ≤ countOf t) := by
      rw [decide_eq_decide, ← hc, ← r1]
      constructor <;> intro h <;> scalar_tac
    rw [hle]
    rfl
  rw [advice]
  by_cases ha : adviceOf t0 t = true
  · simp only [ha, ↓reduceIte]
    obtain ⟨s2, h2, t2, m2⟩ := push_fx_mid W mid rules.Fx.NegativeAdvice (by omega)
      (by intro p h; cases h)
    rw [h2, bind_ok]
    have user : (decide (oc < s2.tcb.r1) && s2.tcb.report_delivery) =
        (decide (countOf t0 < t.r1) && t.reportDelivery) := by
      rw [t2, ← hoc, ← r1, ← rd]
      rfl
    rw [user]
    by_cases hu : (decide (countOf t0 < t.r1) && t.reportDelivery) = true
    · simp only [hu, ↓reduceIte]
      obtain ⟨s3, h3, t3, m3⟩ := push_fx_mid W m2 (rules.Fx.Notice types.Notice.DeliveryProblem)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by intro p h; cases h)
      refine ⟨s3, by unfold rules.TcpConnection.tell; exact h3, by rw [t3, t2], ?_⟩
      have e : adviceFx t0 t = [.negativeAdvice, .deliveryProblem] := by
        unfold adviceFx adviceIp adviceUser
        simp only [ha, ↓reduceIte, Bool.true_and]
        unfold countOf at hu
        simp only [hu, ↓reduceIte]
        rfl
      rw [e]
      simpa [effect, notice] using m3
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s2, rfl, t2, ?_⟩
      have e : adviceFx t0 t = [.negativeAdvice] := by
        unfold adviceFx adviceIp adviceUser
        simp only [ha, ↓reduceIte, Bool.true_and]
        unfold countOf at hu
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [e]
      simpa [effect] using m2
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s, rfl, rfl, ?_⟩
    have e : adviceFx t0 t = [] := by
      unfold adviceFx adviceIp adviceUser
      simp [ha]
    rw [e, List.append_nil]
    exact mid

/-- RFC 9293 section 3.8.3 and RFC 3168 section 6.1.2: the translated
`advise` is the first part of `TcpSpec.finalize` (`finalize_split`): it
stages `adviceFx` after the event's effects, marks CWR after a window
reduction (`advised`), and answers `TcpSpec.resent`. The released
deferred segments `rel` stay where they are, ahead of the staged effects.
The room premise is over the staged effects only (`fx` is the `fx` array,
24 places, besides the released segments): the core's own effects
number at most 14 (`TcpSpec.core_room`), so two more always fit. It is
not `effects_bound`, which counts the deferred segments in. -/
theorem advise_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t0 : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {base : Int} {text : List UInt8}
    {b : rules.Before} (mid : Mid W s a t rel fx) (before : BeforeRel base text b t0)
    (room : fx.length + 2 ≤ 24) :
    ∃ s', rules.TcpConnection.advise W.asRef W.asMut W.clone W.services s b =
        ok (TcpSpec.resent t0 t, s') ∧ Mid W s' a (advised t0 t) rel (fx ++ adviceFx t0 t) := by
  obtain ⟨c, oc, hh, hc, hoc⟩ := head_counts_spec W mid before
  obtain ⟨s1, h1, t1, m1⟩ := advice_mid W mid c oc hc hoc room
  have b1 := m1.body
  have ecn := b1.tcb.ecnActive
  have cw := congrArg TcpSpec.Congestion.cwnd b1.tcb.congestion
  simp only [cong] at cw
  have reduced : (s1.tcb.ecn_active && decide (s1.tcb.congestion.cwnd < b.cwnd)) =
      (t.ecnActive && decide (t.congestion.cwnd < t0.congestion.cwnd)) := by
    rw [ecn, decide_eq_decide.mpr (show s1.tcb.congestion.cwnd < b.cwnd ↔
      t.congestion.cwnd < t0.congestion.cwnd by rw [← cw, ← before.cwnd]; exact Iff.rfl)]
  -- The translated `advise`, up to its last test.
  have run : ∀ (k : Bool × TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
      (if (s1.tcb.ecn_active && decide (s1.tcb.congestion.cwnd < b.cwnd)) = true then
        do
        let i ← control.max64 s1.tcb.snd_next s1.tcb.congestion_end
        ok (TcpSpec.resent t0 t,
          { s1 with tcb := { s1.tcb with cwr_pending := true, congestion_end := i } })
      else ok (TcpSpec.resent t0 t, s1)) = ok k →
      rules.TcpConnection.advise W.asRef W.asMut W.clone W.services s b = ok k := by
    intro k hk
    unfold rules.TcpConnection.advise
    simp only [hh, bind_ok]
    rw [h1, bind_ok]
    exact hk
  by_cases hr : (t.ecnActive && decide (t.congestion.cwnd < t0.congestion.cwnd)) = true
  · obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (max64_spec s1.tcb.snd_next s1.tcb.congestion_end)
    refine ⟨_, run _ (by rw [reduced]; simp only [hr, ↓reduceIte, hi, bind_ok]; rfl), ?_⟩
    have w := b1.window
    have q := b1.board
    have nx := b1.tcb.sndNext
    have ce := b1.tcb.congestionEnd
    unfold spos at nx ce
    exact
      { body :=
          { tcb := { b1.tcb with
                     cwrPending := by simp only [advised, hr, Bool.or_true]
                     congestionEnd := by
                       unfold spos
                       simp only [advised, hr, ↓reduceIte]
                       rw [hiv, ← nx, ← ce]
                       omega }
            window := ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
            send := by
              obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b1.send
              exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
            gather := b1.gather
            board := ⟨q.words, q.span, q.una, q.marked, q.clear, q.count⟩
            deferredLen := b1.deferredLen
            deferredFull := b1.deferredFull
            deferred := b1.deferred
            deferredExact := b1.deferredExact
            retained := b1.retained
            retainedExact := b1.retainedExact
            retainedFormed := b1.retainedFormed
            options := b1.options
            sentCapacity := b1.sentCapacity
            recvFits := b1.recvFits
            sackFits := b1.sackFits
            clock := b1.clock }
        outlets := ⟨m1.outlets.ip, m1.outlets.user⟩
        frame := ⟨m1.frame.pair, m1.frame.ipCapacity, m1.frame.userCapacity, m1.frame.batchReserve,
          m1.frame.choice, m1.frame.serves, m1.frame.recv, m1.frame.deferFits⟩
        staged := m1.staged
        releasing := m1.releasing
        released := m1.released
        owed := m1.owed }
  · refine ⟨s1, run _ (by rw [reduced]; simp only [hr, Bool.false_eq_true, ↓reduceIte]), ?_⟩
    have e : advised t0 t = t := by
      unfold advised
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    rw [e]
    exact m1

#print axioms advise_spec

end TcpEngineRefines
