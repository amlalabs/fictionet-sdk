import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveTextNoDataSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.TakeGeneral.RowQuiet
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Effect.Output.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

/-! # TcpLayerTopCloseArriveTwClassify: TwLiveStep and the donor's receive on a live TIME-WAIT row -/

/-! ## Section 1: `TwLiveStep` and the row receive -/

/-- Strengthened preservation across `tick` + `heard` on a live `TimeWait` row. -/
structure TwLiveStep {B E : Type} (r0 r1 : conn.Conn B E) (now1 : U64) : Prop where
  pres : TwPreserved r0 r1 now1
  owes_mono : r0.owes = true → r1.owes = true
  ack_owed_mono : r0.ack_owed = true → r1.ack_owed = true
  /-- Only the delayed-ACK timer raises an ACK. -/
  ack_owed_origin : r1.ack_owed = true → r0.ack_owed = true ∨ r0.timers.ack ≠ seq.FAR
  retx_eq_or_far : r1.timers.retransmit = r0.timers.retransmit ∨ r1.timers.retransmit = seq.FAR
  ack_eq_or_owed : r1.timers.ack = r0.timers.ack ∨
    (r1.timers.ack = seq.FAR ∧ r1.ack_owed = true ∧ r1.owes = true)
  persist_eq_or_far : r1.timers.persist = r0.timers.persist ∨ r1.timers.persist = seq.FAR
  idle_eq_or_far :
    (r1.timers.idle = r0.timers.idle ∧ r1.keep_alive_at = r0.keep_alive_at ∧
     r1.user_timeout_at = r0.user_timeout_at ∧ r1.keep_alive_owed = r0.keep_alive_owed) ∨
    (r1.timers.idle = seq.FAR ∧ r1.keep_alive_at = seq.FAR ∧
     r1.user_timeout_at = seq.FAR ∧ r1.keep_alive_owed = conn.KeepAlive.No)
  wake_eq : r1.timers.wake.val =
    min r1.timers.retransmit.val
      (min r1.timers.ack.val
        (min r1.timers.time_wait.val
          (min r1.timers.persist.val r1.timers.idle.val)))
  timer_hold_imp : (r0.ecn.timer_hold = true → r0.timers.retransmit ≠ seq.FAR) →
    (r1.ecn.timer_hold = true → r1.timers.retransmit ≠ seq.FAR)
  timer_hold_mono : r1.ecn.timer_hold = true → r0.ecn.timer_hold = true
  cold_def_eq : (r1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (r0.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_sound : ColdMaskSound r0 → ColdMaskSound r1
  times_le : r0.keep_alive_from.val ≤ r0.now.val →
    r0.retrans.retry_since.val ≤ r0.now.val →
    r0.last_heard.val ≤ r0.now.val →
    r0.now.val ≤ now1.val →
    r1.keep_alive_from.val ≤ now1.val ∧
    r1.retrans.retry_since.val ≤ now1.val ∧
    r1.last_heard.val ≤ now1.val
  probes_le : r1.probes_unanswered.val ≤ r0.probes_unanswered.val
  /-- The tick before the arrival writes none of the keep-alive bookkeeping, the
  zero-window probe answer or the last ACK window. -/
  same : r1.probes_unanswered = r0.probes_unanswered ∧ r1.last_heard = r0.last_heard ∧
    r1.keep_alive_from = r0.keep_alive_from ∧ r1.keep_alive_owed = r0.keep_alive_owed ∧
    r1.probe_answered = r0.probe_answered ∧ r1.has_rx_ack_window = r0.has_rx_ack_window ∧
    r1.last_rx_ack_window = r0.last_rx_ack_window

theorem TwLiveStep.trans {B E : Type} {r0 r1 r2 : conn.Conn B E} {now1 : U64}
    (h1 : TwLiveStep r0 r1 now1) (h2 : TwLiveStep r1 r2 now1) :
    TwLiveStep r0 r2 now1 :=
  { pres := h1.pres.trans h2.pres
    owes_mono := fun h => h2.owes_mono (h1.owes_mono h)
    ack_owed_mono := fun h => h2.ack_owed_mono (h1.ack_owed_mono h)
    ack_owed_origin := fun h => (h2.ack_owed_origin h).elim h1.ack_owed_origin fun armed =>
      h1.ack_eq_or_owed.elim (fun same => Or.inr (same ▸ armed)) fun fired => absurd fired.1 armed
    retx_eq_or_far := h2.retx_eq_or_far.elim (fun h => h1.retx_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr
    ack_eq_or_owed := h2.ack_eq_or_owed.elim
      (fun h => h1.ack_eq_or_owed.imp (h.trans ·)
        (fun ⟨ha, ho, hw⟩ => ⟨h.trans ha, h2.ack_owed_mono ho, h2.owes_mono hw⟩)) Or.inr
    persist_eq_or_far := h2.persist_eq_or_far.elim (fun h => h1.persist_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr
    idle_eq_or_far := h2.idle_eq_or_far.elim
      (fun ⟨a, b, c, d⟩ => h1.idle_eq_or_far.imp
        (fun ⟨a0, b0, c0, d0⟩ => ⟨a.trans a0, b.trans b0, c.trans c0, d.trans d0⟩)
        (fun ⟨a0, b0, c0, d0⟩ => ⟨a.trans a0, b.trans b0, c.trans c0, d.trans d0⟩))
      Or.inr
    wake_eq := h2.wake_eq
    timer_hold_imp := fun h => h2.timer_hold_imp (h1.timer_hold_imp h)
    timer_hold_mono := fun h => h1.timer_hold_mono (h2.timer_hold_mono h)
    cold_def_eq := h2.cold_def_eq.trans h1.cold_def_eq
    cold_sound := fun h => h2.cold_sound (h1.cold_sound h)
    times_le := fun h1a h1b h1c hle => by
      obtain ⟨a, b, c⟩ := h1.times_le h1a h1b h1c hle
      exact h2.times_le (by rw [h1.pres.now]; exact a) (by rw [h1.pres.now]; exact b)
        (by rw [h1.pres.now]; exact c) (by rw [h1.pres.now])
    probes_le := Nat.le_trans h2.probes_le h1.probes_le
    same := ⟨h2.same.1.trans h1.same.1, h2.same.2.1.trans h1.same.2.1,
      h2.same.2.2.1.trans h1.same.2.2.1, h2.same.2.2.2.1.trans h1.same.2.2.2.1,
      h2.same.2.2.2.2.1.trans h1.same.2.2.2.2.1, h2.same.2.2.2.2.2.1.trans h1.same.2.2.2.2.2.1,
      h2.same.2.2.2.2.2.2.trans h1.same.2.2.2.2.2.2⟩ }


theorem tick_timeWait_live_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue c now1 = false)
    (hnot_idle : ¬ (c.incarnation.timers.idle.val < seq.FAR.val ∧ c.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : c.incarnation.timers.idle = c.incarnation.user_timeout_at)
    (farRto : c.incarnation.timers.retransmit = seq.FAR) (noProbe : TcpEffect.probing c = false)
    (hka_far : c.incarnation.keep_alive_at = seq.FAR)
    (hwake0 : c.incarnation.timers.wake.val =
      min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
        (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) :
    ∃ c1, output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok c1 ∧
      TwLiveStep c c1 now1 ∧
      c1.keep_alive_at = seq.FAR ∧
      c1.user_timeout_at = c.user_timeout_at ∧
      c1.timers.idle = c.incarnation.timers.idle ∧
      isTimeWaitDue c1 now1 = false ∧
      ¬ (c1.timers.idle.val < seq.FAR.val ∧ c1.timers.idle.val ≤ now1.val) := by
  have hclock : TcpEffect.tickClock { c with now := now1 } now1 = now1 := by
    unfold TcpEffect.tickClock
    have hngt : ¬ (now1 > now1) := by intro h; have : now1.val < now1.val := h; omega
    simp [hngt]
  have hclocked : TcpEffect.tickClocked { c with now := now1 } now1 = { c with now := now1 } := by
    simp [TcpEffect.tickClocked, hclock]
  have htw_due : conn.Conn.time_wait_due iR iM eR eM
      (TcpEffect.tickClocked { c with now := now1 } now1) now1 = ok false := by
    rw [hclocked, time_wait_due_spec]
    exact congrArg ok (by simpa [isTimeWaitDue, conn.Conn.state, conn.Conn.timers, conn.Conn.tw_at_far] using hnot_tw)
  have noOrphan : TcpEffect.isFinWait2Due { c with now := now1 } now1 = false := by
    apply Bool.eq_false_of_not_eq_true (TcpEffect.not_fin_wait_2_due_of_state ?_)
    change c.incarnation.state ≠ .FinWait2
    rw [htw]
    intro impossible
    cases impossible
  by_cases hwake : TcpEffect.tickWakeDue { c with now := now1 } now1 = true
  · let s2 : conn.Conn B E := { c with owes := true, now := now1 }
    have howed : TcpEffect.tickOwedRow { c with now := now1 } now1 = s2 := by
      simp [TcpEffect.tickOwedRow, hclock, s2]
    have hnot_ut : ¬ (c.incarnation.user_timeout_at.val < seq.FAR.val ∧ c.incarnation.user_timeout_at.val ≤ now1.val) := by
      rwa [← hidle_ut]
    have hidle_due : alive.Conn.idle_due iR iM eR eM (TcpEffect.tickOwedRow { c with now := now1 } now1) now1 =
        ok (false, s2) := by
      rw [howed]
      obtain ⟨gap, gapCall, -⟩ :=
        TcpLayerTopTimersTickRow.seq_sub0_spec now1 (TcpEffect.undeliveredSince c)
      exact TcpEffect.idle_due_quiet_eq iR iM eR eM _ now1 gap gapCall
        (by rw [TcpLayerTier1.reached_eq_set_first, decide_eq_false hnot_ut])
        (by rw [TcpLayerTier1.reached_eq_set_first, decide_eq_false hnot_idle])
        (fun far => by have active := far.active; simp [TcpEffect.inactive, s2, htw] at active)
    have hNotRto : seq.reached s2.incarnation.timers.retransmit now1 = ok false := by
      rw [TcpLayerTier1.reached_eq_set_first]
      exact congrArg ok (by
        show decide (s2.incarnation.timers.retransmit.val < seq.FAR.val ∧
          s2.incarnation.timers.retransmit.val ≤ now1.val) = false
        dsimp only [s2]
        rw [farRto]; simp)
    have htp2 : TwPreserved c s2 now1 := TwPreserved.with_clock now1 true htw
    set ackDue := decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val)
    have hack_due : seq.reached s2.incarnation.timers.ack now1 = ok ackDue := by
      rw [TcpLayerTier1.reached_eq_set_first]
    set persistDue := decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val)
    have hpersist_due : seq.reached s2.incarnation.timers.persist now1 = ok persistDue := by
      rw [TcpLayerTier1.reached_eq_set_first]
    have hunsent : ∃ u : U64, conn.Conn.unsent iR iM eR eM (TcpEffect.tickAcked s2 ackDue) = ok u :=
      ⟨_, conn.Conn.unsent_eq iR iM eR eM _⟩
    obtain ⟨u, hu⟩ := hunsent
    obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists
      { s2.incarnation.timers with
        persist := TcpEffect.tickPersistTimer s2 persistDue u,
        ack := TcpEffect.tickAckTimer s2 ackDue }
    have htick : output.Conn.tick iR iM eR eM { c with now := now1 } now1 =
        ok (TcpEffect.tickTailRow s2 ackDue
          { s2.incarnation.timers with
            persist := TcpEffect.tickPersistTimer s2 persistDue u,
            ack := TcpEffect.tickAckTimer s2 ackDue,
            wake := w }) :=
      (TcpEffect.tick_effect iR iM eR eM { c with now := now1 } now1 _).mpr
        (.timers htw_due hwake noOrphan hidle_due (.not_due hNotRto)
          (.of_no_probe hack_due hpersist_due
            (fun _ => (TcpEffect.probing_frame (row := c) rfl rfl).trans noProbe) hu hw))
    refine ⟨_, htick,
      { pres := htp2.trans (TwPreserved.tick_tail htw htp2.now rfl rfl
          (tickAck_inactive s2.incarnation.ack_owed s2.incarnation.timers.ack now1))
        owes_mono := fun _ => rfl
        ack_owed_mono := fun h => by
          show TcpEffect.tickAckOwed s2 ackDue = true
          dsimp only [TcpEffect.tickAckOwed]; split <;> [rfl; exact h]
        ack_owed_origin := fun h => by
          cases due : ackDue
          · refine Or.inl ?_
            have kept : TcpEffect.tickAckOwed s2 ackDue = c.ack_owed := by rw [due]; rfl
            exact kept.symm.trans h
          · refine Or.inr fun far => ?_
            have reached := of_decide_eq_true due
            rw [show c.incarnation.timers.ack = seq.FAR from far] at reached
            exact Nat.lt_irrefl _ reached.1
        retx_eq_or_far := Or.inl rfl
        ack_eq_or_owed := by
          dsimp only [TcpEffect.tickTailRow, TcpEffect.tickAckTimer, TcpEffect.tickAckOwed]
          split
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
        persist_eq_or_far := by
          dsimp only [TcpEffect.tickPersistTimer]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩
        wake_eq := hwv
        timer_hold_imp := id
        timer_hold_mono := id
        cold_def_eq := rfl
        cold_sound := fun h => coldMaskSound_of_fields_eq h rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [TcpEffect.tickTailRow]) rfl rfl
        times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩
        probes_le := le_refl _
        same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
      hka_far, rfl, rfl, ?_, hnot_idle⟩
    dsimp only [isTimeWaitDue, TcpEffect.tickTailRow, conn.Conn.state, conn.Conn.timers, conn.Conn.tw_at_far]
    simpa only [isTimeWaitDue, s2, conn.Conn.state, conn.Conn.timers, conn.Conn.tw_at_far] using hnot_tw
  · have hwake_not_due := Bool.eq_false_of_not_eq_true hwake
    have htick : output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok { c with now := now1 } := by
      conv_rhs => rw [← hclocked]
      exact (TcpEffect.tick_effect iR iM eR eM { c with now := now1 } now1 _).mpr
        (.quiet htw_due hwake_not_due)
    exact ⟨{ c with now := now1 }, htick,
      { pres := TwPreserved.with_clock now1 c.owes htw
        owes_mono := id
        ack_owed_mono := id
        ack_owed_origin := Or.inl
        retx_eq_or_far := Or.inl rfl
        ack_eq_or_owed := Or.inl rfl
        persist_eq_or_far := Or.inl rfl
        idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩
        wake_eq := hwake0
        timer_hold_imp := id
        timer_hold_mono := id
        cold_def_eq := rfl
        cold_sound := id
        times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩
        probes_le := le_refl _
        same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
      hka_far, rfl, rfl, hnot_tw, hnot_idle⟩

/-- `heard` on the ACK `Go` path of a live `TimeWait` row whose idle deadlines are FAR:
an `Idle.On` row is heard now (probes cleared, `last_heard` and `keep_alive_from` at `now1`)
and keeps its timers; an `Idle.Off` row only forgets the last keep-alive sent. -/
theorem heard_tw_go {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now1 : U64)
    (htw : c.state = conn.State.TimeWait) (_huna_max : c.send.una = c.send.max)
    (hidle : c.timers.idle = seq.FAR)
    (hwake0 : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.ack.val
        (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val)))) :
    ∃ c3, alive.Conn.heard iR iM eR eM c now1 = ok c3 ∧
      ((c.idle = conn.Idle.Off ∧ c3 = { c with incarnation.last_keep_alive := seq.FAR }) ∨ (c.idle = conn.Idle.On ∧
        c3 = { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No
          incarnation.probes_unanswered := 0#u8
          incarnation.last_heard := now1
          incarnation.idle_timeout_from := now1
          incarnation.keep_alive_from := now1
          incarnation.last_keep_alive := seq.FAR
          incarnation.keep_alive_at := seq.FAR
          incarnation.user_timeout_at := seq.FAR })) := by
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c now1
  by_cases hid : c.idle = conn.Idle.On
  · obtain ⟨tm, hc', h1, h2, h3, h4, h5, h6⟩ := hon hid
    have hka_v : keepAliveVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.idle_timeout_from := now1, incarnation.keep_alive_from := now1, incarnation.last_keep_alive := seq.FAR } : conn.Conn B E) = seq.FAR := by
      have hs : c.incarnation.state = .TimeWait := htw
      simp [keepAliveVal, TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.readyFlag, TcpEffect.eligibleFlag, hs]
    have hut_v : userTimeoutVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.idle_timeout_from := now1, incarnation.keep_alive_from := now1, incarnation.last_keep_alive := seq.FAR } : conn.Conn B E) = seq.FAR := by
      unfold userTimeoutVal TcpEffect.userTimeoutAt TcpEffect.inactive
      have hs : c.incarnation.state = .TimeWait := htw
      simp [hs, conn.Conn.state, conn.Conn.user_timeout_ms]
    have hidl : tm.idle = c.timers.idle :=
      UScalar.eq_of_val_eq (by rw [h5, hka_v, hut_v, hidle, Nat.min_self])
    have hwk : tm.wake = c.timers.wake :=
      UScalar.eq_of_val_eq (by rw [h6, hwake0, hidl])
    have htm : tm = c.timers := by
      obtain ⟨r, p, t, a, i, w⟩ := tm
      simp only at h1 h2 h3 h4 hidl hwk
      subst h1 h2 h3 h4 hidl hwk
      rfl
    refine ⟨c', h, Or.inr ⟨hid, ?_⟩⟩
    rw [hc', hka_v, hut_v, htm]
  · have hid' : c.idle = conn.Idle.Off := by
      cases h' : c.idle
      · rfl
      · exact absurd h' hid
    exact ⟨c', h, Or.inl ⟨hid', hoff hid'⟩⟩

variable {M Bf Rn Rw Ow : Type}

/-- The donor's own receive after the host tick: the row runs its wake check at the
same clock and then the open-row arrival with the offer the host read. A segment the
donor discards leaves the row unchanged. -/
theorem time_wait_donor_receive {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ce offers : Bool) (clock : U64)
    (htw : row.state = conn.State.TimeWait)
    (rowClock : row.now = clock)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna_lim : row.send.una.val < seq.LIMIT.val)
    (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnot_tw : isTimeWaitDue row clock = false)
    (hnot_idle : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ clock.val))
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (farRto : row.incarnation.timers.retransmit = seq.FAR) (noProbe : TcpEffect.probing row = false)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val)))) :
    ∃ live after,
      (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧
          row.incarnation.timers.wake.val ≤ clock.val)
        then output.Conn.tick iR iM eR eM { row with now := clock } clock
        else ok { row with now := clock }) = ok live ∧
      TwLiveStep row live clock ∧
      isTimeWaitDue live clock = false ∧
      arrive.Conn.arrive_open_with iR iM eR eM live decoded seg bytes ce offers =
        ok (arrive.Reply.None, after) ∧
      (TcpLayerTier1.timeWaitDonorDiscards live seg offers = true → after = live) := by
  have ticked : ∃ live,
      (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧
          row.incarnation.timers.wake.val ≤ clock.val)
        then output.Conn.tick iR iM eR eM { row with now := clock } clock
        else ok { row with now := clock }) = ok live ∧
      TwLiveStep row live clock ∧ isTimeWaitDue live clock = false := by
    by_cases hw : row.timers.wake.val < seq.FAR.val ∧ row.timers.wake.val ≤ clock.val
    · obtain ⟨live, run, step, -, -, -, future, -⟩ :=
        tick_timeWait_live_step iR iM eR eM row clock htw hnot_tw hnot_idle hidle_eq farRto noProbe
          hka_far hwake0
      exact ⟨live, by simpa [hw] using run, step, future⟩
    · have same : ({ row with now := clock } : conn.Conn B E) = row := by rw [← rowClock]
      refine ⟨row, by simp [hw, same], ?_, hnot_tw⟩
      exact
        { pres := same ▸ TwPreserved.with_clock clock row.owes htw
          owes_mono := id, ack_owed_mono := id, ack_owed_origin := Or.inl, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hwake0,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc _ => by rw [rowClock] at ha hb hc; exact ⟨ha, hb, hc⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  obtain ⟨live, run, step, future⟩ := ticked
  refine ⟨live, ?_⟩
  cases discard : TcpLayerTier1.timeWaitDonorDiscards live seg offers
  · have hp3 : live.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true :=
      Or.inl (by rw [step.pres.state]; intro h; cases h)
    have hns : live.state ≠ conn.State.SynReceived := by rw [step.pres.state]; intro h; cases h
    have hred := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec iR iM eR eM
      live decoded seg bytes ce offers discard hp3 hns
    dsimp only at hred
    have hB2 : 4294967296 ≤ live.recv.next.val := by rw [step.pres.recv]; exact hB
    have hrx2 : live.recv.next.val < seq.LIMIT.val := by rw [step.pres.recv]; exact hrx_lim
    have hW2 : live.recv.edge.val - live.recv.next.val ≤ 1073741824 := by rw [step.pres.recv]; exact hW
    have hack_all : ∀ (sk : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (skl : U8),
        ∃ stepped c2, arrive.Conn.arrive_ack_with iR iM eR eM live seg sk skl = ok (stepped, c2) ∧
          stepped ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
          (∀ r, stepped ≠ arrive.Step.Reset r) ∧
          (stepped = arrive.Step.Go →
            c2.recv.next.val < seq.LIMIT.val ∧
            ∀ c5 : conn.Conn B E,
              c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
              c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
              c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
              (ColdMaskSound c2 → ColdMaskSound c5) →
              ∃ c6, arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6) := by
      intro sk skl
      obtain ⟨ack, -, stepped, c2, hacw, hbad, hgood⟩ :=
        TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec iR iM eR eM
          live seg sk skl step.pres.state (by change live.send.iss.val ≤ live.send.una.val; rw [step.pres.send]; exact hiss)
          (by change live.send.una.val < seq.LIMIT.val; rw [step.pres.send]; exact huna_lim) hrx2
          (by change live.agreed.send_shift.val ≤ 14; rw [step.pres.agreed]; exact hsh)
      have hstep : stepped = arrive.Step.Drop ∨
          (stepped = arrive.Step.Go ∧ c2.state = live.state ∧ c2.recv = live.recv) := by
        by_cases hb : ¬ TcpEffect.AckInside live ack
        · exact Or.inl (hbad hb).1
        · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
          refine Or.inr ⟨hs, ?_⟩
          by_cases hcond : live.send.una = live.send.iss ∧ live.send.una.val < ack.val
          · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
            rw [hc]; exact ⟨rfl, rfl⟩
          · rw [hnt hcond]; exact ⟨rfl, rfl⟩
      refine ⟨stepped, c2, hacw, ?_, ?_, ?_⟩
      · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
      · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
      · intro hgo
        rcases hstep with h | ⟨-, hst, hrecv⟩
        · rw [h] at hgo; cases hgo
        · refine ⟨by rw [hrecv]; exact hrx2, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
          obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec iR iM eR eM
            c5 seg bytes (by change c5.state = .TimeWait; rw [h5st, hst]; exact step.pres.state)
            (by change c5.recv.fin = true; rw [h5recv, hrecv, step.pres.recv]; exact hrfin)
            (by change c5.recv.next.val < seq.LIMIT.val; rw [h5recv, hrecv]; exact hrx2)
          exact ⟨c6, hc6⟩
    obtain ⟨-, -, after, hgen, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      iR iM eR eM live seg bytes _ _ _ hns hB2 hrx2 hW2 htext (fun _ _ _ => hack_all _ _)
    exact ⟨after, run, step, future, hred.trans hgen, fun bad => by cases bad⟩
  · exact ⟨live, run, step, future,
      TcpLayerTier1.time_wait_donor_discard_silent iR iM eR eM live decoded seg bytes ce offers discard,
      fun _ => rfl⟩

#print axioms TcpLayerTopCloseArriveTwClassify.time_wait_donor_receive

end TcpLayerTopCloseArriveTwClassify
