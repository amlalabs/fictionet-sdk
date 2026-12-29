import TcpLayer.Effect.Arrive.DeferralMark
import TcpLayer.Effect.Arrive.FrameKeeps
import TcpLayer.Effect.Arrive.HoldForRto
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.RowDefs.R2Blocked
import TcpLayer.Lemmas.Timers.Waited

/-! # What an arriving segment does to the retransmission timer (`TimerStep`)

An arriving segment sends nothing: SND.MAX, the row's clock and the millisecond whose octets are counted for
Timestamps stay, and SND.UNA never goes back. The retransmission timer keeps its time and its RTO, or runs for one RTO
from now at least. An acknowledgment of everything may leave the end of an ECN-Echo's hold on it, which may have
passed; then SND.UNA moved and nothing is in flight. The persist timer runs only with nothing in flight and for what
waits, or for one more millisecond (`TimerView.Settled`).

SND.NXT stays back at SND.UNA after a timeout, and the octet that goes into a closed window stays owed, until SND.UNA
moves (`TimerView.Rewound`). Three steps in the middle of the receive path do not keep that by themselves: the new
window, the probe's answer, and the window of our SYN's acknowledgment. For these there is `TimerRuns`.

Behind a closed window, and for a window too small, a wait counts from `una_since` or from `retry_since` (RFC 9293
3.8.6.1, 3.8.6.2.1). A step that takes no window (`TimerKept`) moves neither while SND.UNA stays; the processing of an
acknowledgment (`TimerAcked`) may, and after it the row owes what waits (`TimerStep`).

The files `AckTimerStep`, `TextTimerStep` and `OpenTimerStep` follow this through the receive path, as the files on
`Keeps` do. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What `TimerStep` reads of a row: `due` is one RTO after its clock, `count` the timeouts since the last ACK,
`unaSince` and `retrySince` the origins of its two waits, `probe` the time between two probes of a closed window, `owed` whether one is owed, `live` that no end has closed it,
`opens` that it is in SYN-SENT, `waits` that text or a FIN is still to go, `stopped` that R2 stops the probe that is due
at a time. -/
structure TimerView where
  now : U64
  stamps : U64
  max : U64
  una : U64
  handoff : conn.FirstHandoff
  timer : U64
  due : U64
  iss : U64
  sndNxt : U64
  window : U64
  count : U8
  resend : conn.Resend
  len : Usize
  rxt : U64
  unaSince : U64
  retrySince : U64
  persist : U64
  probe : U64
  owed : conn.Probe
  rto : U64
  hold : Bool
  owes : Bool
  mark : Nat
  live : Prop
  opens : Prop
  waits : Prop
  stopped : U64 → Prop

/-- The row is past LISTEN and has neither closed nor come to TIME-WAIT. -/
def Live (state : conn.State) : Prop := state ≠ .Closed ∧ state ≠ .Listen ∧ state ≠ .TimeWait

abbrev timerView (row : conn.Conn B E) : TimerView where
  now := row.now
  stamps := row.send_cold.ts_bytes_at
  max := row.send.max
  una := row.send.una
  handoff := row.retrans.first_handoff
  timer := row.timers.retransmit
  due := rtoFromNow row
  iss := row.send.iss
  sndNxt := row.send.next
  window := row.send.window
  count := row.retrans.retransmissions
  resend := row.resend
  len := row.send_buffer.len
  rxt := row.send_cold.rxt
  unaSince := row.retrans.una_since
  retrySince := row.retrans.retry_since
  persist := row.timers.persist
  probe := row.retrans.probe_ms
  owed := row.retrans.probe_owed
  rto := rtoMs row
  hold := row.ecn.timer_hold
  owes := row.owes
  mark := deferralMark row.cold_mask
  live := Live row.state
  opens := row.state = .SynSent
  waits := waitsWith row (unsentOf row) = true
  stopped := TcpLayerTopInv.ProbeStopped row

/-- SND.NXT is back at SND.UNA with octets outstanding, no octet past SND.UNA counts as retransmitted, and the octet that
goes into a closed window is owed (`TcpLayerTopInv.ProbeOwed`). -/
def TimerView.Rewound (row : TimerView) : Prop :=
  row.sndNxt = row.una ∧ row.una.val < row.max.val ∧ row.rxt.val ≤ row.una.val ∧
    (row.una ≠ row.iss → row.window = 0#u64 ∨ row.count = 0#u8 → row.resend = .First ∨ row.len = 0#usize)

/-- The persist timer runs with nothing in flight, for what waits, or runs out within a millisecond
(`TcpLayerTopInv.PersistWake`). -/
def TimerView.Settled (row : TimerView) : Prop :=
  row.persist ≠ seq.FAR → (row.max = row.una ∧ row.waits) ∨ row.persist.val ≤ row.now.val + 1

theorem TimerView.Settled.of_same {next row : TimerView} (settled : row.Settled) (persist : next.persist = row.persist)
    (now : next.now = row.now) (max : next.max = row.max) (una : next.una = row.una)
    (waits : next.waits = row.waits) : next.Settled := by
  unfold Settled
  rw [persist, now, max, una, waits]
  exact settled

/-- What a step of the receive path leaves of the send side: see the head of the file. In SYN-SENT no step
starts the persist timer. -/
structure TimerView.Runs (next row : TimerView) : Prop where
  now : next.now = row.now
  stamps : next.stamps = row.stamps
  max : next.max = row.max
  iss : next.iss = row.iss
  una : row.una.val ≤ next.una.val
  handoff : next.handoff = .Deferred → row.handoff = .Deferred
  timer : next.una.val < next.max.val ∨ next.una = row.una →
    next.due.val ≤ next.timer.val ∨ (next.timer = row.timer ∧ next.due = row.due)
  since : next.unaSince = row.unaSince ∨ next.unaSince = row.now
  settled : row.Settled → next.Settled
  opens : next.una = row.una → row.una = row.iss → next.opens →
    row.opens ∧ (next.persist = row.persist ∨ next.persist = seq.FAR)

/-- What waits keeps waiting: a first segment stays put off, the row owes no less and is marked as before, and the hold
of an ECN-Echo ends no earlier. An empty send buffer stays empty. Less may wait only with something in flight: SND.NXT
passes text that the peer reported (RFC 2018 section 5). -/
structure TimerView.WaitKept (next row : TimerView) : Prop where
  live : row.live
  waits : next.waits → row.waits
  owes : row.owes = true → next.owes = true
  hold : row.hold = true → next.hold = true ∧ row.timer.val ≤ next.timer.val
  rto : next.rto = row.rto
  handoff : next.handoff = row.handoff
  mark : next.mark = row.mark
  drained : row.len = 0#usize → next.len = 0#usize
  rests : row.max = row.una → row.waits → next.waits

/-- The step leaves a row that a timeout took back as it is, and what waits, unless SND.UNA moves; then the time of
SND.UNA is now. The origin of a retry moves to now only. -/
structure TimerView.Core (next row : TimerView) : Prop extends next.Runs row where
  back : next.una = row.una → row.Rewound → next.Rewound
  moved : row.una.val < next.una.val → next.unaSince = row.now
  kept : next.una = row.una → row.iss.val < row.una.val → next.live → next.WaitKept row
  retry : next.una = row.una → row.iss.val < row.una.val →
    next.retrySince = row.retrySince ∨ next.retrySince = row.now

/-- With SND.UNA where it was, the window and the origins of the waits are the old ones. -/
def TimerView.Still (next row : TimerView) : Prop :=
  next.window = row.window ∧ next.unaSince = row.unaSince ∧ next.retrySince = row.retrySince

/-- At `at_` one RTO from now is over, for the first probe of what waits. -/
def TimerView.Starts (row : TimerView) (at_ : U64) : Prop :=
  row.waits ∧ row.probe = 0#u64 ∧ at_ = core.num.U64.saturating_add row.now row.rto

/-- The probes of a closed window go on as they were. The persist timer runs out no later, and moves behind a closed
window only as the wait for the first probe starts. -/
structure TimerView.Persists (next row : TimerView) : Prop where
  probe : next.probe = row.probe
  owed : next.owed = row.owed
  le : next.persist.val ≤ row.persist.val
  starts : row.iss.val < row.una.val → next.window = 0#u64 → next.persist = row.persist ∨ row.Starts next.persist

/-- With nothing in flight the window has closed: the time of SND.UNA is now, and no timer of an earlier wait runs. -/
structure TimerView.Closes (next row : TimerView) : Prop where
  since : next.unaSince = row.now
  probe : next.probe = row.probe
  owed : next.owed = row.owed
  starts : next.persist = seq.FAR ∨ next.Starts next.persist

/-- A step that acknowledges nothing new and takes no window. -/
structure TimerView.Kept (next row : TimerView) : Prop extends next.Core row where
  stay : next.una = row.una
  still : next.Still row
  lives : next.live → row.live
  persists : next.live → next.Persists row
  stopped : next.live → ∀ clock, row.stopped clock → next.stopped clock := by exact fun _ _ => id

/-- A step that may take a window: with nothing in flight the time of SND.UNA moves as the window closes, and the origin
of a retry only while the window is or was closed. The persist timer runs on while the window neither opens nor
closes. A flight that ends at a closed window, and a window that closes, start a new wait (`closes`). -/
structure TimerView.Acked (next row : TimerView) : Prop extends next.Core row where
  origins : next.una = row.una → row.iss.val < row.una.val → row.una = row.max →
    ((next.window = 0#u64 ↔ row.window = 0#u64) → next.unaSince = row.unaSince) ∧
      (row.window ≠ 0#u64 → next.window ≠ 0#u64 → next.retrySince = row.retrySince)
  persists : next.una = row.una → row.iss.val < row.una.val → next.live → (next.window = 0#u64 ↔ row.window = 0#u64) →
    next.Persists row
  closes : next.live → next.iss.val < next.una.val → next.max = next.una → next.window = 0#u64 →
    row.una.val < next.una.val ∨ row.window ≠ 0#u64 → (row.una = row.iss → row.opens → row.persist = seq.FAR) → next.Closes row

/-- An arrival: when it took a window, the row owes what waits. Else a probe that R2 stops stays stopped. -/
structure TimerView.Step (next row : TimerView) : Prop extends next.Acked row where
  owed : next.una = row.una → row.iss.val < row.una.val → next.live →
    (next.Still row ∧ ∀ clock, row.stopped clock → next.stopped clock) ∨ (next.waits → next.owes = true)

/-- The step from `row` to `next` is one inside the receive path. -/
abbrev TimerRuns (next row : conn.Conn B E) : Prop := (timerView next).Runs (timerView row)

/-- The step from `row` to `next` is one inside the receive path that takes no window. -/
abbrev TimerKept (next row : conn.Conn B E) : Prop := (timerView next).Kept (timerView row)

/-- The step from `row` to `next` is the processing of an acknowledgment. -/
abbrev TimerAcked (next row : conn.Conn B E) : Prop := (timerView next).Acked (timerView row)

/-- The step from `row` to `next` is an arrival. -/
abbrev TimerStep (next row : conn.Conn B E) : Prop := (timerView next).Step (timerView row)

namespace TimerView

variable {last next row : TimerView}

theorem Runs.trans (second : last.Runs next) (first : next.Runs row) : last.Runs row where
  now := second.now.trans first.now
  stamps := second.stamps.trans first.stamps
  max := second.max.trans first.max
  iss := second.iss.trans first.iss
  una := first.una.trans second.una
  handoff := first.handoff ∘ second.handoff
  since := second.since.elim (fun same => first.since.imp same.trans same.trans) fun now => .inr (now.trans first.now)
  settled := second.settled ∘ first.settled
  opens whole syn opens := by
    have older := first.una
    have newer := second.una
    have whole := congrArg UScalar.val whole
    have early : next.una = row.una := UScalar.eq_of_val_eq (by omega)
    obtain ⟨before, persist⟩ := second.opens (UScalar.eq_of_val_eq (by omega)) (early.trans (syn.trans first.iss.symm)) opens
    exact (first.opens early syn before).imp_right fun old => persist.elim (fun same => old.imp same.trans same.trans) .inr
  timer runs := by
    have older := first.una
    have newer := second.una
    have max := congrArg UScalar.val second.max
    have here : last.una.val < last.max.val ∨ last.una = next.una :=
      runs.imp_right fun same => UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
    have before : next.una.val < next.max.val ∨ next.una = row.una :=
      runs.imp (fun flight => by omega) fun same =>
        UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
    refine (second.timer here).elim .inl fun ⟨timer, due⟩ => ?_
    exact (first.timer before).imp (fun later => by rwa [timer, due]) fun same =>
      ⟨timer.trans same.1, due.trans same.2⟩

theorem WaitKept.of_same (live : row.live) (waits : next.waits ↔ row.waits) (owes : row.owes = true → next.owes = true)
    (hold : row.hold = true → next.hold = true ∧ row.timer.val ≤ next.timer.val) (rto : next.rto = row.rto)
    (handoff : next.handoff = row.handoff) (mark : next.mark = row.mark) (drained : row.len = 0#usize → next.len = 0#usize) :
    next.WaitKept row :=
  ⟨live, waits.mp, owes, hold, rto, handoff, mark, drained, fun _ => waits.mpr⟩

theorem WaitKept.trans (second : last.WaitKept next) (first : next.WaitKept row)
    (idle : row.max = row.una → next.max = next.una) : last.WaitKept row where
  live := first.live
  waits := first.waits ∘ second.waits
  owes := second.owes ∘ first.owes
  hold on := ⟨(second.hold (first.hold on).1).1, (first.hold on).2.trans (second.hold (first.hold on).1).2⟩
  rto := second.rto.trans first.rto
  handoff := second.handoff.trans first.handoff
  mark := second.mark.trans first.mark
  drained := second.drained ∘ first.drained
  rests rest := second.rests (idle rest) ∘ first.rests rest

theorem Still.trans (second : last.Still next) (first : next.Still row) : last.Still row :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

/-- SND.UNA stays over two steps when it stays over each. -/
private theorem same (second : last.Runs next) (first : next.Runs row) (whole : last.una = row.una) :
    last.una = next.una ∧ next.una = row.una := by
  have older := first.una
  have newer := second.una
  have whole := congrArg UScalar.val whole
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

private theorem past (first : next.Runs row) (still : next.una = row.una) (past : row.iss.val < row.una.val) :
    next.iss.val < next.una.val := by
  rwa [first.iss, still]

theorem Core.trans (second : last.Core next) (first : next.Core row) : last.Core row where
  toRuns := second.toRuns.trans first.toRuns
  back whole rewound := by
    obtain ⟨later, early⟩ := same second.toRuns first.toRuns whole
    exact second.back later (first.back early rewound)
  moved moved := by
    by_cases later : next.una.val < last.una.val
    · exact (second.moved later).trans first.now
    · exact second.since.elim (fun kept => kept.trans (first.moved (by have := second.una; omega)))
        fun now => now.trans first.now
  kept whole acked live := by
    obtain ⟨later, early⟩ := same second.toRuns first.toRuns whole
    have kept := second.kept later (past first.toRuns early acked) live
    exact kept.trans (first.kept early acked kept.live) fun idle => first.max.trans (idle.trans early.symm)
  retry whole acked := by
    obtain ⟨later, early⟩ := same second.toRuns first.toRuns whole
    exact (second.retry later (past first.toRuns early acked)).elim (fun same => (first.retry early acked).imp same.trans same.trans)
      fun now => .inr (now.trans first.now)

/-- A wait that starts at the end of a step starts before it, when something waits there too. -/
theorem Starts.back {at_ : U64} (starts : next.Starts at_) (now : next.now = row.now) (probe : next.probe = row.probe)
    (waits : next.waits → row.waits) (rto : next.rto = row.rto) : row.Starts at_ :=
  ⟨waits starts.1, probe.symm.trans starts.2.1, by rw [← now, ← rto]; exact starts.2.2⟩

theorem Persists.of_eq (probe : next.probe = row.probe := by rfl) (owed : next.owed = row.owed := by rfl)
    (persist : next.persist = row.persist := by rfl) : next.Persists row :=
  ⟨probe, owed, (congrArg UScalar.val persist).le, fun _ _ => .inl persist⟩

theorem Persists.trans (second : last.Persists next) (first : next.Persists row) (core : next.Core row)
    (stay : next.una = row.una) (live : next.live) (shut : last.window = 0#u64 → next.window = 0#u64) :
    last.Persists row where
  probe := second.probe.trans first.probe
  owed := second.owed.trans first.owed
  le := second.le.trans first.le
  starts acked zero :=
    have kept := core.kept stay acked live
    (second.starts (past core.toRuns stay acked) zero).elim (fun same => same ▸ first.starts acked (shut zero))
      fun begins => .inr (begins.back core.now first.probe kept.waits kept.rto)

theorem Kept.trans (second : last.Kept next) (first : next.Kept row) : last.Kept row where
  toCore := second.toCore.trans first.toCore
  stay := second.stay.trans first.stay
  still := second.still.trans first.still
  lives := first.lives ∘ second.lives
  persists live := (second.persists live).trans (first.persists (second.lives live)) first.toCore first.stay
    (second.lives live) second.still.1.symm.trans
  stopped live clock := second.stopped live clock ∘ first.stopped (second.lives live) clock

theorem Kept.toAcked (kept : next.Kept row) : next.Acked row where
  toCore := kept.toCore
  origins _ _ _ := ⟨fun _ => kept.still.2.1, fun _ _ => kept.still.2.2⟩
  persists _ _ live _ := kept.persists live
  closes _ _ _ zero new _ := absurd new (not_or.mpr
    ⟨(congrArg UScalar.val kept.stay).le.not_gt, not_not.mpr (kept.still.1.symm.trans zero)⟩)

theorem Kept.toStep (kept : next.Kept row) : next.Step row := ⟨kept.toAcked, fun _ _ live => .inl ⟨kept.still, kept.stopped live⟩⟩

/-- A step that takes no window, after one that may. -/
theorem Kept.acked (second : last.Kept next) (first : next.Acked row) : last.Acked row where
  toCore := second.toCore.trans first.toCore
  origins whole acked idle := by
    obtain ⟨window, unaSince, retrySince⟩ := second.still
    rw [window, unaSince, retrySince]
    exact first.origins (second.stay.symm.trans whole) acked idle
  persists whole acked live window := by
    have early := second.stay.symm.trans whole
    rw [second.still.1] at window
    exact (second.persists live).trans (first.persists early acked (second.lives live) window) first.toCore early
      (second.lives live) second.still.1.symm.trans
  closes live acked idle zero new syn := by
    have kept := second.persists live
    have acked : next.iss.val < next.una.val := by rwa [second.iss, second.stay] at acked
    have old := first.closes (second.lives live) acked (second.max.symm.trans (idle.trans second.stay))
      (second.still.1.symm.trans zero) (by rwa [second.stay] at new) syn
    refine ⟨second.still.2.1.trans old.since, kept.probe.trans old.probe, kept.owed.trans old.owed, ?_⟩
    have same := second.kept second.stay acked live
    have starts : last.persist = seq.FAR ∨ next.Starts last.persist :=
      (kept.starts acked zero).elim (fun same => same ▸ old.starts) .inr
    exact starts.imp_right (·.back second.now.symm kept.probe.symm
      (same.rests (second.max.symm.trans (idle.trans second.stay))) same.rto.symm)

/-- A step that takes no window, before one that may take it and acknowledges nothing new. -/
theorem Acked.after (second : last.Acked next) (first : next.Kept row) (stay : last.una = next.una) : last.Acked row where
  toCore := second.toCore.trans first.toCore
  origins _ acked idle := by
    obtain ⟨window, unaSince, retrySince⟩ := first.still
    rw [← window, ← unaSince, ← retrySince]
    exact second.origins stay (past first.toRuns first.stay acked) (first.stay.trans (idle.trans first.max.symm))
  persists _ acked live window := by
    have acked' := past first.toRuns first.stay acked
    have before := (second.kept stay acked' live).live
    rw [← first.still.1] at window
    exact (second.persists stay acked' live window).trans (first.persists before) first.toCore first.stay before window.mp
  closes live acked idle zero new _ := by
    have acked' : next.iss.val < next.una.val := by rwa [second.iss, stay] at acked
    have kept := first.persists (second.kept stay acked' live).live
    have new := new.resolve_left (congrArg UScalar.val (stay.trans first.stay)).le.not_gt
    have closes := second.closes live acked idle zero (.inr (first.still.1.trans_ne new)) fun syn =>
      absurd (congrArg UScalar.val syn) acked'.ne'
    exact ⟨closes.since.trans first.now, closes.probe.trans kept.probe, closes.owed.trans kept.owed, closes.starts⟩

/-- A step that takes no window, after an arrival. -/
theorem Kept.step (second : last.Kept next) (first : next.Step row) : last.Step row where
  toAcked := second.acked first.toAcked
  owed whole acked live := by
    have early := second.stay.symm.trans whole
    have kept := second.kept second.stay (past first.toRuns early acked) live
    exact (first.owed early acked (second.lives live)).imp
      (fun ⟨same, stops⟩ => ⟨second.still.trans same, fun clock => second.stopped live clock ∘ stops clock⟩) fun owed => kept.owes ∘ owed ∘ kept.waits

/-- SND.UNA moved. -/
theorem Step.of_moved (runs : next.Runs row) (moved : row.una.val < next.una.val) (since : next.unaSince = row.now)
    (closes : next.live → next.iss.val < next.una.val → next.max = next.una → next.window = 0#u64 →
      (row.una = row.iss → row.opens → row.persist = seq.FAR) →
      next.Closes row) : next.Step row :=
  have not_ {P : Prop} (same : next.una = row.una) : P := absurd (congrArg UScalar.val same).symm moved.ne
  ⟨⟨⟨runs, not_, fun _ => since, fun same => not_ same, fun same => not_ same⟩, fun same => not_ same,
    fun same => not_ same, fun live acked idle zero _ => closes live acked idle zero⟩, fun same => not_ same⟩

end TimerView

theorem TimerRuns.trans {last next row : conn.Conn B E} (second : TimerRuns last next) (first : TimerRuns next row) :
    TimerRuns last row :=
  TimerView.Runs.trans second first

theorem TimerKept.trans {last next row : conn.Conn B E} (second : TimerKept last next) (first : TimerKept next row) :
    TimerKept last row :=
  TimerView.Kept.trans second first

theorem settled_iff {row : conn.Conn B E} : (timerView row).Settled ↔ TcpLayerTopInv.PersistWake row.now row :=
  imp_congr_right fun _ => or_congr_left (and_congr_right fun _ =>
    TcpLayerTopTimersWaits.waitsWith_iff (unsent_val row))

/-- **A segment keeps the clause of the persist timer** (`NotBeforeInv.persist_at_una`). -/
theorem TimerStep.persistWake {next row : conn.Conn B E} {clock : U64} (step : TimerStep next { row with now := next.now })
    (wake : TcpLayerTopInv.PersistWake clock row) (later : clock.val ≤ next.now.val) :
    TcpLayerTopInv.PersistWake next.now next :=
  settled_iff.mp (step.settled (settled_iff.mpr (wake.clock_mono later)))

/-- The row has closed, or went back to LISTEN, or to TIME-WAIT: its timers are stopped. -/
theorem TimerKept.of_ended {next row : conn.Conn B E} (stopped : next.timers.retransmit = seq.FAR ∧ next.timers.persist = seq.FAR)
    (ended : ¬ Live next.state) (handoff : next.retrans.first_handoff = .Deferred → row.retrans.first_handoff = .Deferred)
    (back : (timerView row).Rewound → (timerView next).Rewound := by exact id)
    (now : next.now = row.now := by rfl) (stamps : next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rfl)
    (max : next.send.max = row.send.max := by rfl) (iss : next.send.iss = row.send.iss := by rfl)
    (una : next.send.una = row.send.una := by rfl) (window : next.send.window = row.send.window := by rfl)
    (una_since : next.retrans.una_since = row.retrans.una_since := by rfl)
    (retry_since : next.retrans.retry_since = row.retrans.retry_since := by rfl) : TimerKept next row :=
  ⟨⟨⟨now, stamps, max, iss, (congrArg UScalar.val una).ge, handoff,
      fun _ => .inl (stopped.1.symm ▸ TcpLayerTopInv.le_far _ : _ ≤ next.timers.retransmit.val), .inl una_since,
      fun _ finite => absurd stopped.2 finite,
      fun _ _ (opens : next.state = .SynSent) => absurd (opens ▸ ⟨nofun, nofun, nofun⟩) ended⟩,
    fun _ => back, fun moved => absurd (congrArg UScalar.val una).symm moved.ne, fun _ _ live => absurd live ended,
    fun _ _ => .inl retry_since⟩,
    una, ⟨window, una_since, retry_since⟩, fun live => absurd live ended, fun live => absurd live ended,
    fun live => absurd live ended⟩

/-- While our SYN is not acknowledged no text waits. -/
theorem TimerStep.of_syn {next row : conn.Conn B E} (runs : TimerRuns next row) (syn : row.send.una = row.send.iss)
    (una : next.send.una = row.send.una) (back : (timerView row).Rewound → (timerView next).Rewound) :
    TimerStep next row :=
  have not_ {P : Prop} (past : row.send.iss.val < row.send.una.val) : P :=
    absurd (congrArg UScalar.val syn).symm past.ne
  ⟨⟨⟨runs, fun _ => back, fun moved => absurd (congrArg UScalar.val una).symm moved.ne, fun _ past => not_ past,
    fun _ past => not_ past⟩, fun _ past => not_ past, fun _ past => not_ past,
    fun _ past => absurd (congrArg UScalar.val ((una.trans syn).trans runs.iss.symm)) past.ne'⟩, fun _ past => not_ past⟩

/-- A step that writes nothing `TimerRuns` reads. -/
macro "timer_runs" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl, id,
    fun _ _ opens => ⟨opens, .inl rfl⟩⟩)

/-- The step from the row whose clock is set to the arrival's. -/
theorem TimerStep.at_now {next row : conn.Conn B E} (step : TimerStep next row) :
    TimerStep next { row with now := next.now } := by
  rw [show next.now = row.now from step.now]
  exact step

/-- What waits is as it was, over a step that writes none of it, or makes the row owe a segment. -/
macro "wait_kept" : tactic => `(tactic|
  exact fun _ _ live => .of_same live .rfl (by first | exact id | exact fun _ => rfl) (fun on => ⟨on, Nat.le_refl _⟩) rfl rfl rfl id)

/-- A step that writes nothing `TimerKept` reads, or owes the first segment again. -/
macro "timer_row" : tactic => `(tactic| exact ⟨⟨by timer_runs, fun _ => by
  first
    | exact id
    | exact fun old => ⟨old.1, old.2.1, old.2.2.1, fun _ _ => .inl rfl⟩
    | exact fun old => ⟨old.1, old.2.1, Nat.le_refl _, fun _ _ => .inl rfl⟩,
  fun moved => absurd moved (Nat.lt_irrefl _), by wait_kept, fun _ _ => .inl rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, id,
    fun _ => .of_eq, fun _ _ => id⟩)

/-- The row may owe a segment now. -/
theorem owes_timer (row : conn.Conn B E) (owes : Bool) (more : row.owes = true → owes = true := by exact fun _ => rfl) :
    TimerKept { row with owes := owes } row :=
  ⟨⟨by timer_runs, fun _ => id, fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live =>
    .of_same live .rfl more (fun on => ⟨on, Nat.le_refl _⟩) rfl rfl rfl id, fun _ _ => .inl rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, id,
    fun _ => .of_eq, fun _ _ => id⟩

/-- The ECN state may change but for its hold. -/
theorem ecn_timer (row : conn.Conn B E) (ecn : conn.EcnState) (hold : ecn.timer_hold = row.ecn.timer_hold) :
    TimerKept { row with incarnation.ecn := ecn } row :=
  ⟨⟨by timer_runs, fun _ => id, fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live =>
    .of_same live .rfl id (fun on => ⟨hold.trans on, Nat.le_refl _⟩) rfl rfl rfl id, fun _ _ => .inl rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, id,
    fun _ => .of_eq, fun _ _ => id⟩

/-- The step starts with a new state. -/
theorem TimerKept.of_state {next row : conn.Conn B E} {state : conn.State} (live : Live state → Live row.state)
    (kept : TimerKept next { row with incarnation.state := state }) (opens : state ≠ .SynSent := by nofun) :
    TimerKept next row :=
  kept.trans ⟨⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl, id, fun _ _ is => absurd is opens⟩, fun _ => id, fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ at_ =>
    .of_same (live at_) .rfl id (fun on => ⟨on, Nat.le_refl _⟩) rfl rfl rfl id, fun _ _ => .inl rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, live,
    fun _ => .of_eq, fun _ _ => id⟩

/-- Behind a closed window `start_wait` starts the persist timer one RTO from now, or leaves it. -/
theorem waitTimers_starts {row : conn.Conn B E} (shut : row.send.window = 0#u64) :
    (waitTimers row).persist = row.timers.persist ∨ (timerView row).Starts (waitTimers row).persist := by
  unfold waitTimers
  split
  · refine (waitTimersFrom_cases row row.now).imp (congrArg conn.Timers.persist) fun ⟨_, unprobed, _, _, waits, _, moved⟩ =>
      ⟨waits, unprobed, ?_⟩
    have shut : row.incarnation.send.window = 0#u64 := shut
    rw [moved]
    simp [persistFrom, persistMsOf, shut]
  · exact .inl rfl

/-- `start_wait` moves the persist timer to an earlier time. -/
theorem waitedRow_timer (row : conn.Conn B E) : TimerKept (waitedRow row) row := by
  have waited := TcpLayerTopInv.TimersWaited.of_waited row
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨waited.retransmit, rfl⟩, .inl rfl,
      fun settled => settled_iff.mpr (settled_iff.mp settled).waited,
      fun _ syn opens => ⟨opens, .inl (waited.persist.of_syn syn)⟩⟩, fun _ => id,
    fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live =>
      .of_same live .rfl id (fun on => ⟨on, (congrArg UScalar.val waited.retransmit).ge⟩) rfl rfl rfl id,
    fun _ _ => .inl rfl⟩,
    rfl, ⟨rfl, rfl, rfl⟩, id, fun _ => ⟨rfl, rfl, waited.persist.le, fun _ shut => waitTimers_starts (row := row) shut⟩,
    fun _ _ => id⟩

/-- The cold mask may change but for the mark of a row that the layer below put off. -/
theorem cold_mask_timer (row : conn.Conn B E) (mask : U8) (mark : deferralMark mask = deferralMark row.cold_mask) :
    TimerKept { row with incarnation.cold_mask := mask } row :=
  ⟨⟨by timer_runs, fun _ => id, fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live =>
    .of_same live .rfl id (fun on => ⟨on, Nat.le_refl _⟩) rfl rfl mark id, fun _ _ => .inl rfl⟩,
    rfl, ⟨rfl, rfl, rfl⟩, id,
    fun _ => .of_eq, fun _ _ => id⟩

theorem refresh_cold_mask_timer {row next : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) : TimerKept next row := by
  have mark := refresh_mark run
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact cold_mask_timer row _ mark

theorem arm_idle_timer {row next : conn.Conn B E} (run : alive.Conn.arm_idle iR iM eR eM row = ok next) :
    TimerKept next row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  timer_row

theorem heard_timer {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : TimerKept next row := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | on _ arm =>
    have kept := arm_idle_timer arm
    exact kept
  | off => timer_row

theorem close_row_timer {row next : conn.Conn B E} (run : arrive.Conn.close_row iR iM eR eM row = ok next) :
    TimerKept next row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_ended (by unfold conn.Timers.NONE; exact ⟨rfl, rfl⟩) (fun live => live.1 rfl) nofun

theorem passive_back_to_listen_timer {row next : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok next) : TimerKept next row := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row next).mp run with
  | mk listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon listenAgainRow
    split <;> exact .of_ended (by unfold conn.Timers.NONE; exact ⟨rfl, rfl⟩) (fun live => live.2.1 rfl) nofun
      fun old => ⟨old.1, old.2.1, old.2.2.1, fun _ _ => .inr rfl⟩

theorem reset_timer {row next : conn.Conn B E} (run : arrive.Conn.reset iR iM eR eM row = ok next) :
    TimerKept next row := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    have kept := (refresh_cold_mask_timer refresh).trans (passive_back_to_listen_timer back)
    exact kept
  | close _ _ closed cleared _ _ refresh =>
    have kept := close_row_timer closed
    have masked := refresh_cold_mask_timer refresh
    rw [ring_clear_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    refine masked.trans (.trans ?_ kept)
    rw [close_row_eq] at closed
    obtain rfl := Library.ok_inj closed
    exact .of_ended (by unfold conn.Timers.NONE; exact ⟨rfl, rfl⟩) (fun live => live.1 rfl) id
      fun old => ⟨old.1, old.2.1, old.2.2.1, fun _ _ => .inr rfl⟩

theorem enter_time_wait_timer {row next : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM row now = ok next) : TimerKept next row := by
  rw [conn.Conn.enter_time_wait_eq] at run
  simp only [lift, bind_ok, settle_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact .of_ended (by unfold conn.Timers.NONE; exact ⟨rfl, rfl⟩) (fun live => live.2.2 rfl) id

end TcpEffect
