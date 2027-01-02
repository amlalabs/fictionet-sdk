import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.AcceptAckTail
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.Arrive.InitRecoveryBudget
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Lemmas.Sack.IngestMoved
import TcpLayer.Lemmas.Sack.SkipSacked

/-! # `TimerStep` through the processing of an acknowledgment -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive TcpLayerSackInv

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An acknowledgment of new data stops the timer, or starts it again for the octets still in flight (RFC 6298
section 5). -/
theorem advance_una_inner_timer {row next : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next)
    (new : row.send.una.val < ack.val) (inside : ack.val ≤ row.send.max.val) :
    TimerRuns next row ∧ next.send.una = ack ∧ next.retrans.una_since = row.now ∧ ackProbe next = ackProbe row := by
  have storage := advance_una_inner_ack_storage iR iM eR eM true row next ack stamps eceBlock run nofun
  have una : next.send.una = ack := (advance_una_inner_frame iR iM eR eM _ _ _ _ _ run).2.2
  have max : next.send.max = row.send.max := congrArg (·.2.2.2.2.2.2.1) storage
  have iss : next.send.iss = row.send.iss := (advance_una_inner_flight_post iR iM eR eM _ _ _ _ _ run).iss
  have since : next.retrans.una_since = row.now := advance_una_inner_una_since iR iM eR eM run
  have moved : row.send.una.val < next.send.una.val := una ▸ new
  have persist : next.timers.persist = row.timers.persist := advance_una_inner_persist iR iM eR eM run
  have now : next.now = row.now := congrArg (·.2.2.2.1.2.2.2.2.1) storage
  refine ⟨⟨now, congrArg (·.2.2.2.1.2.2.2.1) storage, max, iss, moved.le,
    (congrArg (·.2.2.2.1.1) storage).symm.trans, fun runs => .inl ?_, .inr since,
    fun settled finite => ?_, fun same => absurd (congrArg UScalar.val same).symm moved.ne⟩, una, since,
    congrArg (·.2.2.2.2.2.2.2.2) storage⟩
  swap
  · refine .inr ((settled fun far => finite (persist.trans far)).elim (fun rest => ?_) fun soon => ?_)
    · exact absurd (congrArg UScalar.val (rest.1 : row.send.max = row.send.una)) (new.trans_le inside).ne'
    · change next.timers.persist.val ≤ next.now.val + 1
      rw [persist, now]
      exact soon
  have flight : ack.val < next.send.max.val := by
    have flight : next.send.una.val < next.send.max.val :=
      runs.resolve_right fun same => absurd (congrArg UScalar.val same).symm moved.ne
    rwa [una] at flight
  cases advance_una_inner_to_run iR iM eR eM run with
  | all_acked _ _ _ _ _ _ _ _ reached timer =>
    obtain ⟨set⟩ := timer
    rw [conn.Conn.set_retransmit_eq] at set
    obtain rfl := Library.ok_inj set
    exact absurd flight (Nat.not_lt.mpr reached)
  | in_flight _ _ _ _ _ _ _ _ _ rto timer =>
    obtain ⟨set⟩ := timer
    rw [conn.Conn.set_retransmit_eq] at set
    rw [rto_ms_eq] at rto
    obtain rfl := Library.ok_inj set
    obtain rfl := Library.ok_inj rto
    exact le_inFlightDue _ _

theorem duplicate_timer {row next : conn.Conn B E} {seg : arrive.Seg} {eceBlock newSack : Bool}
    (run : arrive.Conn.duplicate iR iM eR eM row seg eceBlock newSack = ok next) : TimerKept next row := by
  have mark := duplicate_mark run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, rxt, hold, rfl⟩ := duplicate_writes iR iM eR eM run
  exact ⟨⟨by timer_runs, fun _ old => ⟨old.1, old.2.1,
      rxt.elim (fun kept => (congrArg UScalar.val kept).trans_le old.2.2.1) fun atUna => (congrArg UScalar.val atUna).le,
      fun past closed => (old.2.2.2 past closed).imp_left first⟩, fun moved => absurd moved (Nat.lt_irrefl _),
      fun _ _ live => .of_same live .rfl id (fun on => ⟨hold.trans on, Nat.le_refl _⟩) rfl rfl mark id,
      fun _ _ => .inl rfl⟩,
    rfl, ⟨rfl, rfl, rfl⟩, id, fun _ => .of_eq, fun _ _ => id⟩

/-- The acknowledgment of our SYN takes the window it offers. -/
theorem ack_of_syn_timer {row next : conn.Conn B E} {seq : U32} {offered : U64} {ack : U64}
    (run : arrive.Conn.ack_of_syn iR iM eR eM row seq offered ack = ok next) :
    TimerRuns next row ∧ next.send.iss = row.send.iss ∧ next.send.next = row.send.next ∧
      next.send.una = row.send.una ∧ next.send.max = row.send.max ∧ next.send_cold.rxt = row.send_cold.rxt ∧
      next.sacked = row.sacked ∧
      (row.state = .SynReceived → next.state ≠ .TimeWait) ∧ (next.state = .SynSent → row.state = .SynSent) ∧
      next.timers = row.timers ∧ next.retrans = row.retrans := by
  have masked {shown : conn.Conn B E} (refresh : conn.Conn.refresh_cold_mask iR iM eR eM shown = ok next) :
      ∃ mask, next = { shown with incarnation.cold_mask := mask } := by
    obtain ⟨mask, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM shown
    exact ⟨mask, Library.ok_inj (refresh.symm.trans shaped)⟩
  cases (ack_of_syn_effect iR iM eR eM row seq offered ack next).mp run with
  | established _ _ _ refresh | finWait1 _ _ _ refresh =>
    obtain ⟨_, rfl⟩ := masked refresh
    exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl, id, fun _ _ => nofun⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ => nofun, nofun, rfl, rfl⟩
  | other other _ refresh =>
    obtain ⟨_, rfl⟩ := masked refresh
    exact ⟨by timer_runs, rfl, rfl, rfl, rfl, rfl, rfl, fun received => absurd received other, id, rfl, rfl⟩

/-- The steps between the entry into recovery and `after_ack` leave the timer. -/
private theorem tail_runs {row later : conn.Conn B E} (tail : TailStep row later)
    (since : later.retrans.una_since = row.retrans.una_since ∨ later.retrans.una_since = row.now)
    (settled : (timerView row).Settled → (timerView later).Settled)
    (persist : row.send.una = row.send.iss →
      later.timers.persist = row.timers.persist ∨ later.timers.persist = seq.FAR) : TimerRuns later row := by
  obtain ⟨writes, timer⟩ := tail
  have same := congrArg timerView writes
  exact ⟨(congrArg TimerView.now same :), (congrArg TimerView.stamps same :), (congrArg TimerView.max same :),
    (congrArg TimerView.iss same :), (congrArg (·.una.val) same :).ge, (congrArg TimerView.handoff same :).symm.trans,
    fun _ => .inr ⟨timer, (congrArg TimerView.due same :)⟩, since, settled,
    fun _ syn opens => ⟨(congrArg TimerView.opens same).mp opens, persist syn⟩⟩

/-- What the steps from the window to the idle timer do to the waits: with nothing in flight the time of SND.UNA moves
only as the window closes, and the origin of a retry, to now, only while the window is or was closed. The persist timer
runs on while the window neither opens nor closes. Both are said of a segment that acknowledges nothing new
(`nothing`). A flight that ends at a closed window, and a window that closes, start a new wait. -/
private structure TailWaits (nothing : Prop) (entered later : conn.Conn B E) : Prop where
  since : later.retrans.una_since = entered.retrans.una_since ∨ later.retrans.una_since = entered.now
  owes : entered.owes = true → later.owes = true
  persists : nothing → (later.send.window = 0#u64 ↔ entered.send.window = 0#u64) → (timerView later).Persists (timerView entered)
  una_since : nothing → entered.send.una = entered.send.max → later.retrans.una_since = entered.retrans.una_since ∨
    (entered.send.window ≠ 0#u64 ∧ later.send.window = 0#u64)
  retry_since : later.retrans.retry_since = entered.retrans.retry_since ∨
    (later.retrans.retry_since = entered.now ∧ (entered.send.window = 0#u64 ∨ later.send.window = 0#u64))
  settled : (timerView entered).Settled → (timerView later).Settled
  closes : later.send.max = later.send.una → later.send.window = 0#u64 → entered.send.window ≠ 0#u64 ∨ ¬ nothing →
    (timerView later).Closes (timerView entered)
  syn : entered.send.una = entered.send.iss → later.timers.persist = entered.timers.persist ∨ later.timers.persist = seq.FAR
  mark : MarkKept later entered

/-- What the answer of a window probe writes: the timers and the probes stay while the window is closed. -/
private structure ZwpWrites (next row : conn.Conn B E) : Prop where
  owes : next.owes = row.owes
  send : next.send = row.send
  now : next.now = row.now
  una_since : next.retrans.una_since = row.retrans.una_since ∨
    (next.retrans.una_since = row.now ∧ row.send.max ≠ row.send.una)
  retry_since : next.retrans.retry_since = row.retrans.retry_since ∨ next.retrans.retry_since = row.now
  rto : rtoMs next = rtoMs row
  waits : (timerView next).waits ↔ (timerView row).waits
  shut : row.send.window = 0#u64 → next.timers = row.timers ∧ next.retrans.probe_ms = row.retrans.probe_ms ∧
    next.retrans.probe_owed = row.retrans.probe_owed
  syn : row.send.una = row.send.iss → next.timers = row.timers
  settled : (timerView row).Settled → (timerView next).Settled

private theorem zwp_acked_writes {row next : conn.Conn B E} (run : alive.Conn.zwp_acked iR iM eR eM row = ok next) :
    ZwpWrites next row := by
  cases (zwp_acked_effect iR iM eR eM row next).mp run with
  | beforeSyn _ refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨rfl, rfl, rfl, .inl rfl, .inl rfl, rfl, .rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, id⟩
  | afterSyn acked refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    refine ⟨rfl, rfl, rfl, ?_, .inr rfl, rfl, .rfl, fun shut => ?_,
      fun syn => absurd (congrArg UScalar.val syn) (Nat.ne_of_gt acked), fun settled => ?_⟩
    · by_cases flight : (row.incarnation.send.max != row.incarnation.send.una) = true
      · exact .inr ⟨ite_eq_left flight, bne_iff_ne.mp flight⟩
      · exact .inl (ite_eq_right flight)
    · have shut : ¬ row.incarnation.send.window > 0#u64 := by
        rw [show row.incarnation.send.window = 0#u64 from shut]
        exact Nat.lt_irrefl _
      exact ⟨ite_eq_right shut, ite_eq_right shut, ite_eq_right shut⟩
    · by_cases opened : row.incarnation.send.window > 0#u64
      · have persist : (zwpAckedAfterSyn row).incarnation.timers.persist = persistOpened row :=
          congrArg conn.Timers.persist (ite_eq_left opened)
        have at_ : persistOpened row = row.now ∨ persistOpened row = seq.FAR ∨
            persistOpened row = row.incarnation.timers.persist := by
          unfold persistOpened
          split
          · exact .inl rfl
          · exact .inl rfl
          · split
            · exact .inr (.inl rfl)
            · exact .inr (.inr rfl)
        rcases at_ with now | off | same
        · exact fun _ => .inr ((congrArg UScalar.val (persist.trans now)).trans_le (Nat.le_succ _))
        · exact fun runs => absurd (persist.trans off) runs
        · exact settled.of_same (persist.trans same) rfl rfl rfl rfl
      · exact settled.of_same (congrArg conn.Timers.persist (ite_eq_right opened)) rfl rfl rfl rfl

private theorem window_tail {before entered windowed : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed) :
    TailWaits (ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) entered windowed := by
  have early := congrArg timerView (TailStep.of_window window).1
  cases window with
  | keep past =>
    exact ⟨.inl rfl, id, fun _ _ => .of_eq, fun _ _ => .inl rfl, .inl rfl, id, fun _ shut new =>
      absurd (past.imp Nat.le_of_lt id) (new.resolve_left (absurd shut)), fun _ => .inl rfl, rfl⟩
  | take newest inside _ take =>
    obtain @⟨taken, window, rfl⟩ := (take_window_effect iR iM eR eM _ _ _ _ _ _).mp take
    have recorded {next : conn.Conn B E} {position : U64}
        (run : arrive.Conn.record_window iR iM eR eM (acceptAckRxWindow entered seg.window) position ack offered =
          ok next) : (entered.owes = true → next.owes = true) ∧ next.timers = entered.timers ∧
        next.retrans = entered.retrans ∧ next.now = entered.now ∧ next.send.una = entered.send.una ∧
        next.send.max = entered.send.max ∧ MarkKept next entered := by
      rw [record_window_eq] at run
      obtain rfl := Library.ok_inj run
      unfold recordWindow
      split
      · exact ⟨fun owes => by dsimp only; split_ifs <;> first | rfl | exact owes, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨id, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨owes, timers, probe, owed, now, idle, since, retry, mark⟩ : (entered.owes = true → taken.owes = true) ∧
        taken.timers = entered.timers ∧ taken.retrans.probe_ms = entered.retrans.probe_ms ∧
        taken.retrans.probe_owed = entered.retrans.probe_owed ∧ taken.now = entered.now ∧
        (taken.send.max = taken.send.una ↔ entered.send.max = entered.send.una) ∧
        (taken.retrans.una_since = entered.retrans.una_since ∨
          (taken.retrans.una_since = entered.now ∧ entered.send.max ≠ entered.send.una)) ∧
        (taken.retrans.retry_since = entered.retrans.retry_since ∨
          (taken.retrans.retry_since = entered.now ∧ taken.send.window = 0#u64)) ∧ MarkKept taken entered := by
      cases window with
      | matched record | shrunk_nonzero record =>
        obtain ⟨owes, timers, retrans, now, una, max, mark⟩ := recorded record
        exact ⟨owes, timers, congrArg (·.probe_ms) retrans, congrArg (·.probe_owed) retrans, now, by rw [una, max],
          .inl (congrArg (·.una_since) retrans), .inl (congrArg (·.retry_since) retrans), mark⟩
      | @shrunk_zero middle _ _ record _ _ _ zwp =>
        obtain ⟨owes, timers, retrans, now, una, max, mark⟩ := recorded record
        obtain ⟨owes', send', now', since, retry, -, -, shut, -⟩ := zwp_acked_writes zwp
        obtain ⟨timers', probe', owed'⟩ := shut rfl
        change _ ∨ (_ = middle.now ∧ middle.send.max ≠ middle.send.una) at since
        change _ ∨ _ = middle.now at retry
        rw [una, max, now] at since
        rw [now] at retry
        refine ⟨fun on => owes'.trans (owes on), timers'.trans timers, probe'.trans (congrArg (·.probe_ms) retrans),
          owed'.trans (congrArg (·.probe_owed) retrans), now'.trans now, ?_,
          since.imp_left (·.trans (congrArg (·.una_since) retrans)),
          retry.imp (·.trans (congrArg (·.retry_since) retrans)) (⟨·, congrArg (·.window) send'⟩),
          (zwp_acked_mark zwp).trans mark⟩
        rw [send']
        change middle.send.max = middle.send.una ↔ _
        rw [una, max]
    have waited := (TcpLayerTopInv.TimersWaited.of_waited (closedSince before.send.una ack (acceptAckRxWindow entered seg.window) taken))
    have moves : (waitedRow (closedSince before.send.una ack (acceptAckRxWindow entered seg.window) taken)).retrans.una_since =
          taken.retrans.una_since ∨
        ((waitedRow (closedSince before.send.una ack (acceptAckRxWindow entered seg.window) taken)).retrans.una_since = taken.now ∧
          (entered.send.window ≠ 0#u64 ∨ ack ≠ before.send.una) ∧ taken.send.window = 0#u64) := by
      by_cases closed : WindowClosed before.send.una ack (acceptAckRxWindow entered seg.window) taken
      · exact .inr ⟨ite_eq_left closed, closed.1, closed.2.1⟩
      · exact .inl (ite_eq_right closed)
    have same (nothing : ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) : ack = before.send.una :=
      UScalar.eq_of_val_eq (Nat.le_antisymm (nothing.resolve_right (Nat.not_lt.mpr inside)) newest)
    refine ⟨?_, owes, fun nothing still => ?_, fun nothing rest => ?_, retry.imp_right (.imp_right .inr), fun settled => ?_,
      fun rest shut new => ?_, fun syn => ?_, mark⟩
    · exact moves.elim (fun same => since.imp same.trans fun moved => same.trans moved.1) fun moved => .inr (moved.1.trans now)
    · have still : ¬ WindowClosed before.send.una ack (acceptAckRxWindow entered seg.window) taken := fun closed =>
        closed.1.elim (· (still.mp closed.2.1)) (· (same nothing))
      rw [closedSince_of_not still] at waited ⊢
      have persist : taken.timers.persist = entered.timers.persist := congrArg (·.persist) timers
      refine ⟨probe, owed, waited.persist.le.trans_eq (congrArg UScalar.val persist), fun _ shut => ?_⟩
      exact (waitTimers_starts (row := taken) shut).imp (·.trans persist)
        (·.back now probe (congrArg TimerView.waits early).mp (congrArg TimerView.rto early :))
    · exact moves.imp (·.trans (since.resolve_right fun flight => flight.2 rest.symm)) fun moved =>
        ⟨moved.2.1.resolve_right (· (same nothing)), moved.2.2⟩
    · have before : (timerView (closedSince before.send.una ack (acceptAckRxWindow entered seg.window) taken)).Settled := by
        by_cases closed : WindowClosed before.send.una ack (acceptAckRxWindow entered seg.window) taken
        · exact fun runs => absurd (congrArg conn.Timers.persist (ite_eq_left closed) :) runs
        · rw [closedSince_of_not closed]
          exact settled.of_same (congrArg (·.persist) timers) (congrArg TimerView.now early :)
            (congrArg TimerView.max early :) (congrArg TimerView.una early :) (congrArg TimerView.waits early :)
      exact settled_iff.mpr (settled_iff.mp before).waited
    · have closed : WindowClosed before.send.una ack (acceptAckRxWindow entered seg.window) taken :=
        ⟨new.imp_right fun new same => new (.inl (congrArg UScalar.val same).le), shut, rest⟩
      refine ⟨(ite_eq_left closed).trans now, probe, owed, (waitTimers_starts (row := closedSince _ _ _ taken) shut).imp_left fun same => same.trans ?_⟩
      exact congrArg conn.Timers.persist (ite_eq_left closed)
    · have still := waited.persist.of_syn ((congrArg TimerView.una early :).trans (syn.trans (congrArg TimerView.iss early :).symm))
      by_cases closed : WindowClosed before.send.una ack (acceptAckRxWindow entered seg.window) taken
      · exact .inr (still.trans (congrArg conn.Timers.persist (ite_eq_left closed)))
      · rw [closedSince_of_not closed] at still ⊢
        exact .inl (still.trans (congrArg (·.persist) timers))

private theorem tail_waits {before entered windowed probed last : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (probe : AcceptAckZwp iR iM eR eM entered (resendIntoClosed windowed) probed)
    (idle : AcceptAckIdle iR iM eR eM probed last) :
    TailWaits (ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) entered last := by
  have early := (TailStep.of_window window).1
  have now : windowed.now = entered.now := congrArg (·.now) early
  have una : windowed.send.una = entered.send.una := congrArg (·.send.una) early
  have max : windowed.send.max = entered.send.max := congrArg (·.send.max) early
  have iss : windowed.send.iss = entered.send.iss := congrArg (·.send.iss) early
  have first := window_tail window
  have early := congrArg timerView early
  have second : TailWaits (ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) entered probed := by
    cases probe with
    | keep opened =>
      exact ⟨first.since, first.owes, fun nothing still =>
          let old := first.persists nothing still; ⟨old.probe, old.owed, old.le, old.starts⟩, first.una_since, first.retry_since, first.settled,
        fun _ shut => absurd shut opened.2, first.syn, first.mark⟩
    | acked zero zwp =>
      obtain ⟨owes, send, clock, since, retry, rto, waits, shut, timers, settles⟩ := zwp_acked_writes zwp
      change probed.send = windowed.send at send
      change probed.retrans.una_since = windowed.retrans.una_since ∨
        (probed.retrans.una_since = windowed.now ∧ windowed.send.max ≠ windowed.send.una) at since
      change _ ∨ probed.retrans.retry_since = windowed.now at retry
      rw [now, una, max] at since
      rw [now] at retry
      refine ⟨since.elim (fun same => first.since.imp same.trans same.trans) (.inr ·.1), owes.trans ∘ first.owes,
        fun nothing still => ?_, fun nothing rest => ?_, ?_, settles ∘ first.settled, fun rest closed new => ?_, fun syn => ?_,
        (zwp_acked_mark zwp).trans first.mark⟩
      · rw [send] at still
        obtain ⟨timers, probe, owed⟩ := shut (zero.elim still.mpr id)
        have before := first.persists nothing still
        have persist : probed.timers.persist = windowed.timers.persist := congrArg (·.persist) timers
        refine ⟨probe.trans before.probe, owed.trans before.owed, (congrArg UScalar.val persist).trans_le before.le,
          fun acked closed => ?_⟩
        rw [show (timerView probed).persist = windowed.timers.persist from persist]
        exact before.starts acked ((congrArg (·.window) send).symm.trans closed)
      · rw [since.resolve_right fun flight => flight.2 rest.symm, send]
        exact first.una_since nothing rest
      · rw [send]
        exact retry.elim (fun same => first.retry_since.imp same.trans (.imp_left same.trans)) fun at_ => .inr ⟨at_, zero⟩
      · rw [send] at rest closed
        obtain ⟨timers, probe, owed⟩ := shut closed
        have before := first.closes rest closed new
        have persist : probed.timers.persist = windowed.timers.persist := congrArg (·.persist) timers
        refine ⟨(since.resolve_right fun flight => flight.2 (max.symm.trans (rest.trans una))).trans before.since,
          probe.trans before.probe, owed.trans before.owed, ?_⟩
        change probed.timers.persist = seq.FAR ∨ TimerView.Starts _ probed.timers.persist
        rw [persist]
        exact before.starts.imp_right (·.back clock.symm probe.symm waits.mpr rto.symm)
      · exact (first.syn syn).imp (congrArg (·.persist) (timers (una.trans (syn.trans iss.symm)))).trans
          (congrArg (·.persist) (timers (una.trans (syn.trans iss.symm)))).trans
  cases idle with
  | off => exact second
  | on _ arm =>
    rw [arm_idle_eq] at arm
    obtain rfl := Library.ok_inj arm
    exact ⟨second.since, second.owes, second.persists, second.una_since, second.retry_since, second.settled, second.closes,
      second.syn, second.mark⟩

/-- With nothing new acknowledged, the window step leaves the resend, and starts the count of timeouts anew only when
the window was closed. -/
private theorem window_step_kept {before entered windowed : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (still : ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) :
    windowed.resend = entered.resend ∧
      (windowed.retrans.retransmissions = entered.retrans.retransmissions ∨ entered.send.window = 0#u64) := by
  cases window with
  | keep => exact ⟨rfl, .inl rfl⟩
  | take newest inside _ take =>
    have recorded {next : conn.Conn B E} {position : U64}
        (run : arrive.Conn.record_window iR iM eR eM (acceptAckRxWindow entered seg.window) position ack offered =
          ok next) : next.resend = entered.resend ∧
        next.retrans.retransmissions = entered.retrans.retransmissions := by
      rw [record_window_eq] at run
      obtain rfl := Library.ok_inj run
      rw [recordWindow_frame]
      exact ⟨rfl, rfl⟩
    obtain ⟨taken, rfl⟩ := (take_window_effect iR iM eR eM _ _ _ _ _ _).mp take
    cases taken with
    | matched advance => exact (recorded advance).imp_right .inl
    | shrunk_nonzero advance => exact (recorded advance).imp_right .inl
    | @shrunk_zero _ passed _ advance _ gap left zwp =>
      refine ⟨?_, .inr ?_⟩
      · refine .trans ?_ (recorded advance).1
        cases (zwp_acked_effect iR iM eR eM _ _).mp zwp with
        | beforeSyn _ refresh | afterSyn _ refresh =>
          obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
          obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
          rfl
      · obtain ⟨_, _, -⟩ := UScalar.sub_equiv ack before.send.una |> fun spec => by
          rw [gap] at spec
          exact spec
        obtain ⟨rest, run, value⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.sub0_spec entered.send.window passed)
        obtain rfl := Library.ok_inj (run.symm.trans left)
        refine UScalar.eq_of_val_eq ?_
        have : (0#u64 : U64).val = 0 := rfl
        have newest : before.send.una.val ≤ ack.val := newest
        have inside : ack.val ≤ entered.send.max.val := inside
        omega

/-- A row that a timeout took back stays so through the window step and the answer of a window probe, when the segment
acknowledges nothing new. -/
private theorem rewound_tail {before entered windowed probed last : conn.Conn B E} {seg : arrive.Seg}
    {ack offered : U64} (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (probe : AcceptAckZwp iR iM eR eM entered (resendIntoClosed windowed) probed)
    (idle : AcceptAckIdle iR iM eR eM probed last)
    (still : ack.val ≤ before.send.una.val ∨ entered.send.max.val < ack.val) (old : (timerView entered).Rewound) :
    (timerView last).Rewound := by
  obtain ⟨resend, counted⟩ := window_step_kept window still
  have early := congrArg timerView (TailStep.of_window window).1
  have whole := congrArg timerView (TailStep.of_steps window probe idle).1
  obtain ⟨back, out, rxt, owed⟩ := old
  have idleKept : last.send.window = probed.send.window ∧ last.resend = probed.resend ∧
      last.retrans.retransmissions = probed.retrans.retransmissions := by
    cases idle with
    | off => exact ⟨rfl, rfl, rfl⟩
    | on _ arm =>
      rw [arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      exact ⟨rfl, rfl, rfl⟩
  have probeKept : probed.send.window = windowed.send.window ∧ probed.resend = closedResend windowed ∧
      (probed.retrans.retransmissions = windowed.retrans.retransmissions ∨ entered.send.window = 0#u64 ∨
        windowed.send.window = 0#u64) := by
    cases probe with
    | keep => exact ⟨rfl, rfl, .inl rfl⟩
    | acked zero zwp =>
      cases (zwp_acked_effect iR iM eR eM _ _).mp zwp with
      | beforeSyn _ refresh | afterSyn _ refresh =>
        obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
        obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
        exact ⟨rfl, rfl, .inr zero⟩
  have sndNxt : last.send.next = entered.send.next := congrArg TimerView.sndNxt whole
  have una : last.send.una = entered.send.una := congrArg TimerView.una whole
  have max : last.send.max = entered.send.max := congrArg TimerView.max whole
  have iss : last.send.iss = entered.send.iss := congrArg TimerView.iss whole
  have len : last.send_buffer.len = entered.send_buffer.len := congrArg TimerView.len whole
  have rxtKept : last.send_cold.rxt = entered.send_cold.rxt := congrArg TimerView.rxt whole
  refine ⟨sndNxt.trans (back.trans una.symm), ?_, ?_, fun past closed => ?_⟩
  · change last.send.una.val < last.send.max.val
    rwa [una, max]
  · change last.send_cold.rxt.val ≤ last.send.una.val
    rwa [rxtKept, una]
  have past : entered.send.una ≠ entered.send.iss := una ▸ iss ▸ past
  change last.resend = .First ∨ last.send_buffer.len = 0#usize
  rw [idleKept.2.1, probeKept.2.1, len]
  by_cases before : entered.send.window = 0#u64 ∨ entered.retrans.retransmissions = 0#u8
  · exact (owed past before).imp_left fun first => (closedResend_cases windowed).elim
      (·.trans (resend.trans first)) (·.1)
  obtain ⟨opened, timeouts⟩ := not_or.mp before
  have counted := counted.resolve_right opened
  by_cases empty : entered.send_buffer.len = 0#usize
  · exact .inr empty
  refine .inl ?_
  have shut : windowed.send.window = 0#u64 := by
    by_contra open_
    refine closed.elim (fun shut => open_ (probeKept.1.symm.trans (idleKept.1.symm.trans shut))) fun none_ => ?_
    exact timeouts (counted.symm.trans ((probeKept.2.2.resolve_right (not_or.mpr ⟨opened, open_⟩)).symm.trans
      (idleKept.2.2.symm.trans none_)))
  unfold closedResend
  refine ite_eq_left ⟨shut, ?_, ?_, ?_, ?_⟩
  · rw [show windowed.incarnation.retrans.retransmissions = entered.retrans.retransmissions from counted]
    exact Nat.pos_of_ne_zero fun zero => timeouts (UScalar.eq_of_val_eq zero)
  · exact (congrArg TimerView.sndNxt early).trans (back.trans (congrArg TimerView.una early).symm)
  · have una : windowed.send.una = entered.send.una := congrArg TimerView.una early
    have max : windowed.send.max = entered.send.max := congrArg TimerView.max early
    change windowed.send.una.val < windowed.send.max.val
    rwa [una, max]
  · have len : windowed.send_buffer.len = entered.send_buffer.len := congrArg TimerView.len early
    rw [len]
    exact Nat.pos_of_ne_zero fun zero => empty (UScalar.eq_of_val_eq zero)

private theorem arm_fin_wait_2_timer {row next : conn.Conn B E}
    (run : alive.Conn.arm_fin_wait_2 iR iM eR eM row = ok next) : TimerKept next row := by
  rw [arm_fin_wait_2_eq] at run
  obtain rfl := Library.ok_inj run
  unfold armedFinWait2
  split <;> timer_row

/-- An acknowledgment that goes no further has closed the row. -/
theorem after_ack_timer {row next : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM row = ok (step, next)) :
    TimerKept next row ∧ (step = .Go ∨ next.state = .Closed) := by
  have open_ (state : row.state = .FinWait1) : Live .FinWait2 → Live row.state :=
    fun _ => state ▸ ⟨nofun, nofun, nofun⟩
  cases (after_ack_effect iR iM eR eM row _).mp run with
  | unchanged => exact ⟨by timer_row, .inl rfl⟩
  | fin_wait_1_idle_on _ state arm _ idle =>
    have kept := (arm_idle_timer idle).trans (arm_fin_wait_2_timer arm)
    exact ⟨.of_state (state := .FinWait2) (open_ state) kept, .inl rfl⟩
  | fin_wait_1_idle_off _ state arm _ =>
    have kept := arm_fin_wait_2_timer arm
    exact ⟨.of_state (state := .FinWait2) (open_ state) kept, .inl rfl⟩
  | closing _ _ enter => exact ⟨enter_time_wait_timer enter, .inl rfl⟩
  | last_ack _ _ close =>
    have kept := close_row_timer close
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    exact ⟨kept, .inr rfl⟩

/-- SND.NXT past the text the peer reported: less waits, and nothing changes with nothing in flight. -/
private theorem skip_timer {lw : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {at_ : U64}
    (first : FirstUnsacked lw row at_) (board : SackBoardInv lw row) :
    TimerKept { row with incarnation.send.next := at_ } row := by
  have fewer : TcpLayerTopTimersWaits.Waits { row with incarnation.send.next := at_ } →
      TcpLayerTopTimersWaits.Waits row := by
    refine Or.imp (fun text => ?_) fun fin => ?_
    · have := first.from_
      change 0 < row.send_buffer.len.val - (at_.val - row.incarnation.send.una.val) at text
      omega
    · unfold finUnsent at fin ⊢
      revert fin
      dsimp only
      cases row.incarnation.send.fin with
      | Sent => exact fun fin => decide_eq_true (first.from_.trans (of_decide_eq_true fin))
      | None | Queued => exact id
  have waits (shown : conn.Conn B E) := TcpLayerTopTimersWaits.waitsWith_iff (unsent_val shown)
  have rests (idle : row.send.max = row.send.una) (waited : (timerView row).waits) :
      (timerView { row with incarnation.send.next := at_ }).waits := by
    rw [first.idle board idle]
    exact waited
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl,
      fun settled finite => (settled finite).imp_left fun idle => ⟨idle.1, rests idle.1 idle.2⟩,
      fun _ _ opens => ⟨opens, .inl rfl⟩⟩,
    fun _ old => ⟨(first.stays board (congrArg UScalar.val old.1).le).trans old.1, old.2⟩,
    fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live => ⟨live, (waits _).mpr ∘ fewer ∘ (waits _).mp, id,
      fun on => ⟨on, Nat.le_refl _⟩, rfl, rfl, rfl, id, rests⟩, fun _ _ => .inl rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, id,
    fun _ => .of_eq, fun _ _ => id⟩

private theorem ingest_sack_timer {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {inspect learned : Bool} {newUna : U64}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack len inspect newUna = ok (learned, next))
    (board : SackBoardInv lw row) : TimerKept next row := by
  cases (ingest_sack_blocks_effect iR iM eR eM row sack len inspect newUna _).mp run with
  | @run _ blocks covered _ _ _ prune fold skip refresh =>
    have grown := (ingest_sack_board prune fold board).1
    obtain ⟨_, rfl, first⟩ := skip_sacked_rfc grown skip
    refine (refresh_cold_mask_timer refresh).trans ((skip_timer first grown).trans ?_)
    obtain ⟨_, -, shape⟩ := ingestSackRound_shape row blocks covered
    rw [shape]
    timer_row

private theorem handle_ece_timer {row next : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM row = ok next) : TimerKept next row := by
  cases (handle_ece_effect iR iM eR eM row next).mp run with
  | guarded => timer_row
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    refine kept.trans ?_
    cases timer with
    | keep =>
      exact ⟨⟨by timer_runs, fun _ => id, fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live =>
        .of_same live .rfl id (fun _ => ⟨rfl, Nat.le_refl _⟩) rfl rfl rfl id, fun _ _ => .inl rfl⟩,
          rfl, ⟨rfl, rfl, rfl⟩, id, fun _ => .of_eq, fun _ _ => id⟩
    | rearm due set =>
      rw [conn.Conn.set_retransmit_eq] at set
      obtain rfl := Library.ok_inj set
      exact ⟨⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inl (Nat.le_refl _), .inl rfl, id,
        fun _ _ opens => ⟨opens, .inl rfl⟩⟩, fun _ => id,
        fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live => .of_same live .rfl id (fun on => ⟨rfl, (due.resolve_left fun free => absurd (free.2.symm.trans on) nofun).le⟩) rfl rfl rfl id, fun _ _ => .inl rfl⟩,
        rfl, ⟨rfl, rfl, rfl⟩, id, fun _ => .of_eq, fun _ _ => id⟩
  | aboveMss _ _ _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    exact kept

private theorem sack_dups_timer {row next : conn.Conn B E} {newSack : Bool}
    (step : EnterSackDupStep iR iM eR eM row newSack next) : TimerKept next row := by
  cases step with
  | bump_inc _ _ _ _ _ _ refresh | bump_cap _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    exact kept
  | keep => timer_row

private theorem enter_sack_recovery_timer {row next : conn.Conn B E} {eceBlock advancing newSack : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row eceBlock advancing newSack = ok next) :
    TimerKept next row := by
  cases (enter_sack_recovery_effect iR iM eR eM row eceBlock advancing newSack next).mp run with
  | inRecovery | noFlight => timer_row
  | beforeRecover _ dup _ _ => exact sack_dups_timer dup
  | noLostEdge _ dup _ _ _ _ _ _ => exact sack_dups_timer dup
  | @entered _ _ _ _ _ _ _ row1 capped _ _ _ _ dup _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    obtain ⟨_, _, rfl⟩ := cap_successive_loss_writes iR iM eR eM cap
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    rw [init_recovery_budget_eq] at budget
    obtain rfl := Library.ok_inj budget
    refine (refresh_cold_mask_timer refresh).trans (.trans ?_ (sack_dups_timer dup))
    refine .trans (ecn_timer { enterSackPreRefresh _ _ with incarnation.ecn := _ } _ (enterSackEcnState_hold _ _)) ?_
    have una := (sack_dups_timer dup).una
    cases eceBlock <;>
      exact ⟨⟨by timer_runs, fun _ old => ⟨old.1, old.2.1, una, fun _ _ => .inl rfl⟩,
        fun moved => absurd moved (Nat.lt_irrefl _), fun _ _ live => .of_same live .rfl id
          (fun on => ⟨on, Nat.le_refl _⟩) rfl rfl (clear_limited_mark _) id, fun _ _ => .inl rfl⟩,
        rfl, ⟨rfl, rfl, rfl⟩, id, fun _ => .of_eq, fun _ _ => id⟩

/-- `accept_ack` takes SND.UNA to an acknowledgment of new data; one that goes no further has closed the row. -/
theorem accept_ack_timer {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next)) (board : SackBoardInv lw row) :
    TimerAcked next row ∧ (row.state ≠ .TimeWait → row.send.una.val < ack.val → ack.val ≤ row.send.max.val →
      row.send.una.val < next.send.una.val) ∧ (out = .Go ∨ next.state = .Closed) := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait _ waits =>
    exact ⟨TimerView.Kept.toAcked (show TimerKept _ row by timer_row), fun live => absurd waits live, .inl rfl⟩
  | @active _ _ eceBlock sackRow eceRow ackRow recoveryRow windowRow zwpRow idleRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep after =>
    have sackKept : TimerKept sackRow row := by
      cases sackStep with
      | ingest _ _ ingest =>
        have kept := ingest_sack_timer ingest board
        exact kept
      | skip => timer_row
    have eceKept : TimerKept eceRow sackRow := by
      cases eceStep with
      | ece _ _ mark => exact handle_ece_timer mark
      | plain => timer_row
    have recoveryKept : TimerKept recoveryRow ackRow := by
      cases recoveryStep with
      | enter _ _ _ _ enter => exact enter_sack_recovery_timer enter
      | keep => timer_row
    have waits := tail_waits windowStep zwpStep idleStep
    have steps := TailStep.of_steps windowStep zwpStep idleStep
    have tail : TimerRuns idleRow recoveryRow := tail_runs steps waits.since waits.settled waits.syn
    have first : TimerKept eceRow row := eceKept.trans sackKept
    obtain ⟨last, goes⟩ := after_ack_timer after
    have unaFirst := first.una
    have unaRest := ((last.toRuns.trans tail).trans recoveryKept.toRuns).una
    have max := congrArg UScalar.val first.max
    have still (kept : TimerKept ackRow eceRow)
        (still : ack.val ≤ eceRow.send.una.val ∨ eceRow.send.max.val < ack.val) :
        TimerAcked next row ∧ (row.state ≠ .TimeWait → row.send.una.val < ack.val → ack.val ≤ row.send.max.val →
          row.send.una.val < next.send.una.val) ∧ (out = .Go ∨ next.state = .Closed) := by
      have entered := recoveryKept.trans (kept.trans first)
      have rest := congrArg UScalar.val (recoveryKept.trans kept).max
      have same := congrArg timerView steps.1
      have nothing := still.imp_right rest.trans_lt
      have window : TimerAcked idleRow recoveryRow := by
        refine ⟨⟨tail, fun _ => rewound_tail windowStep zwpStep idleStep nothing,
          fun moved => absurd (congrArg (·.una.val) same) moved.ne', fun _ _ live => ?_,
          fun _ _ => waits.retry_since.imp_right (·.1)⟩, fun _ _ idle => ⟨fun shut =>
            (waits.una_since nothing idle).resolve_right fun closes => closes.1 (shut.mp closes.2), fun before after =>
            waits.retry_since.resolve_right fun moved => moved.2.elim before after⟩, fun _ _ _ => waits.persists nothing,
          fun _ _ rest shut new _ => waits.closes rest shut (.inl (new.resolve_left (congrArg (·.una.val) same).le.not_gt))⟩
        exact .of_same ((congrArg TimerView.live same).mp live) (iff_of_eq (congrArg TimerView.waits same :)) waits.owes
          (fun on => ⟨(congrArg TimerView.hold same).trans on, (congrArg UScalar.val steps.2).ge⟩)
          (congrArg TimerView.rto same :) (congrArg TimerView.handoff same :) waits.mark (congrArg TimerView.len same).trans
      refine ⟨last.acked (window.after entered (congrArg TimerView.una same :)), fun _ new inside => new.trans_le (.trans ?_
        ((last.toRuns.trans tail).trans (recoveryKept.trans kept).toRuns).una), goes⟩
      exact still.resolve_right fun past => absurd (max ▸ inside) past.not_ge
    cases ackStep with
    | @advance advanced new inside advance =>
      obtain ⟨kept, una, since, probes⟩ := advance_una_inner_timer advance new inside
      have held : TimerRuns (startEceHold sackRow.incarnation.ecn eceBlock advanced) advanced := by
        unfold startEceHold eceHoldTimers
        split
        · exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inl (le_holdEndFrom _ _), .inl rfl, id,
            fun _ _ opens => ⟨opens, .inl rfl⟩⟩
        · timer_runs
      have state : advanced.state = eceRow.state := (advance_una_inner_frame iR iM eR eM _ _ _ _ _ advance).2.1
      have una := congrArg UScalar.val una
      have new : eceRow.send.una.val < ack.val := new
      have rest := (tail.trans recoveryKept.toRuns).trans held
      have before := kept.trans first.toRuns
      have moved : row.send.una.val < idleRow.send.una.val := unaFirst.trans_lt (new.trans_le (una.symm.trans_le rest.una))
      have window : TimerStep idleRow row := by
        refine .of_moved (rest.trans before) moved
          (rest.since.elim (fun same => same.trans (since.trans first.now)) (·.trans before.now)) fun live _ idle shut _ => ?_
        have most : recoveryRow.send.max = eceRow.send.max := (recoveryKept.max.trans held.max).trans kept.max
        have closes := waits.closes idle shut (.inr (not_or.mpr ⟨new.not_ge, Nat.not_lt.mpr (most ▸ inside)⟩))
        have live : Live recoveryRow.state := (congrArg TimerView.live (congrArg timerView steps.1)).mp live
        have recovery := recoveryKept.persists live
        have entered : Live advanced.state := recoveryKept.lives live
        have acked := first.persists (state ▸ entered : Live eceRow.state)
        exact ⟨closes.since.trans (recoveryKept.now.trans (held.now.trans before.now)),
          closes.probe.trans (recovery.probe.trans ((congrArg (·.2.1) probes :).trans acked.probe)),
          closes.owed.trans (recovery.owed.trans ((congrArg (·.2.2.1) probes :).trans acked.owed)), closes.starts⟩
      exact ⟨last.acked window.toAcked, fun _ _ _ => moved.trans_eq (congrArg UScalar.val last.stay).symm, goes⟩
    | duplicate at_ _ _ _ duplicate => exact still (duplicate_timer duplicate) (.inl (congrArg UScalar.val at_).le)
    | keep not_ => exact still (by timer_row) not_

/-- The processing of an acknowledgment; one that goes no further takes no window, or has closed the row. -/
theorem arrive_ack_with_timer {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {out : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (out, next)) (board : SackBoardInv lw row) :
    TimerAcked next row ∧ (out = .Go ∨ TimerStep next row) := by
  have dropped {next : conn.Conn B E} (kept : TimerKept next row) :
      TimerAcked next row ∧ (out = .Go ∨ TimerStep next row) := ⟨kept.toAcked, .inr kept.toStep⟩
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop =>
    rw [dropBadAckRow_frame]
    exact dropped (by timer_row)
  | reset => exact dropped (by timer_row)
  | @accept _ opened _ _ inside _ opening accept =>
    have boarded : SackBoardInv lw opened := by
      cases opening with
      | kept => exact board
      | ackOfSyn _ _ syn =>
        obtain ⟨-, -, -, una, max, -, sacked, -⟩ := ack_of_syn_timer syn
        simpa only [SackBoardInv, una, max, sacked] using board
    obtain ⟨kept, moves, goes⟩ := accept_ack_timer accept boarded
    have stops (whole : TimerAcked next row) : TimerAcked next row ∧ (out = .Go ∨ TimerStep next row) :=
      ⟨whole, goes.imp_right fun closed => ⟨whole, fun _ _ live => absurd closed live.1⟩⟩
    cases opening with
    | kept => exact stops kept
    | ackOfSyn due _ syn =>
      obtain ⟨runs, iss, sndNxt, una, max, rxt, -, live, opens, timers, retrans⟩ := ack_of_syn_timer syn
      have closes (up : Live next.state) (acked : next.send.iss.val < next.send.una.val)
          (idle : next.send.max = next.send.una) (shut : next.send.window = 0#u64) (moved : opened.send.una.val < next.send.una.val)
          (off : row.send.una = row.send.iss → row.state = .SynSent → row.timers.persist = seq.FAR) :
          (timerView next).Closes (timerView row) :=
        have closes := kept.closes up acked idle shut (.inl moved) fun syn at_ =>
          (congrArg (·.persist) timers).trans (off (una.symm.trans (syn.trans iss)) (opens at_))
        ⟨closes.since.trans runs.now, closes.probe.trans (congrArg (·.probe_ms) retrans),
          closes.owed.trans (congrArg (·.probe_owed) retrans), closes.starts⟩
      obtain ⟨received | unacked, new⟩ := due
      · have moved := moves (live received) (una ▸ new) (max ▸ inside.high)
        exact stops (TimerView.Step.of_moved (kept.toRuns.trans runs) ((congrArg UScalar.val una).symm.trans_lt moved)
          ((kept.moved moved).trans runs.now) fun up acked idle shut => closes up acked idle shut moved).toAcked
      · have before : opened.send.una = opened.send.iss := una.trans (unacked.trans iss.symm)
        have back : (timerView row).Rewound → (timerView opened).Rewound := fun old =>
          ⟨sndNxt.trans (old.1.trans una.symm),
            (congrArg UScalar.val una).trans_lt (old.2.1.trans_eq (congrArg UScalar.val max).symm),
            (congrArg UScalar.val rxt).trans_le (old.2.2.1.trans_eq (congrArg UScalar.val una).symm),
            fun past => absurd before past⟩
        have not_ {P : Prop} (past : row.send.iss.val < row.send.una.val) : P :=
          absurd (congrArg UScalar.val unacked).symm past.ne
        exact stops ⟨⟨kept.toRuns.trans runs, fun same old => kept.back (same.trans una.symm) (back old),
          fun moved => (kept.moved ((congrArg UScalar.val una).trans_lt moved)).trans runs.now, fun _ past => not_ past,
          fun _ past => not_ past⟩, fun _ past => not_ past, fun _ past => not_ past, fun up acked idle shut _ =>
          closes up acked idle shut ((congrArg UScalar.val (before.trans (kept.iss :).symm)).trans_lt acked)⟩

end TcpEffect
