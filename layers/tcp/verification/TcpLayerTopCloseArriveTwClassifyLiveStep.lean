import TcpLayerTopCloseArriveTwSpec
import TcpLayerStepClock
import TcpLayerTopCloseArriveTwRfcEndpointStay
import TcpLayerTopCloseArriveTwRfcEndpointReset
import TcpLayerTopCloseArriveTwRfcHostReads
import TcpLayerTopCloseArriveTwRfcAckFin
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpProtoSpec.Progress
import TcpLayerTopCloseArriveTwClassifyFacts

/-! # TcpLayerTopCloseArriveTwClassify: TwLiveStep and Tcp.take_general on a non-reopen TIME-WAIT row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

/-! ## Section 1: `TwLiveStep` and `Tcp.take_general` execution for non-reopen `TIME-WAIT` -/

/-- Strengthened preservation across `tick` + `heard` on a live `TimeWait` row. -/
structure TwLiveStep {B E : Type} (r0 r1 : conn.Conn B E) (now1 : U64) : Prop where
  pres : TwPreserved r0 r1 now1
  owes_mono : r0.owes = true → r1.owes = true
  ack_owed_mono : r0.ack_owed = true → r1.ack_owed = true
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
    r0.outstanding_since.val ≤ r0.now.val →
    r0.last_heard.val ≤ r0.now.val →
    r0.now.val ≤ now1.val →
    r1.keep_alive_from.val ≤ now1.val ∧
    r1.outstanding_since.val ≤ now1.val ∧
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

private theorem seq_reached_eq_tw (a now : U64) :
    seq.reached a now = ok (decide (a.val < seq.FAR.val ∧ a.val ≤ now.val)) := by
  unfold seq.reached
  by_cases h1 : a < seq.FAR <;> by_cases h2 : now ≥ a
  · have h1v : a.val < seq.FAR.val := h1; have h2v : a.val ≤ now.val := h2; simp [h1, h2, h1v, h2v]
  · have h2v : ¬ (a.val ≤ now.val) := h2; simp [h1, h2, h2v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]

private theorem tick_timeWait_live_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue c now1 = false)
    (hnot_idle : ¬ (c.incarnation.timers.idle.val < seq.FAR.val ∧ c.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : c.incarnation.timers.idle = c.incarnation.user_timeout_at)
    (farRto : c.incarnation.timers.retransmit = seq.FAR)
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
  unfold output.Conn.tick
  have hngt : ¬ (now1 > now1) := by intro h; have : now1.val < now1.val := h; omega
  simp only [hngt, ↓reduceIte, bind_ok]
  rw [time_wait_due_spec, bind_ok]
  have htw_f : isTimeWaitDue { c with now := now1 } now1 = false := hnot_tw
  simp only [htw_f, seq_reached_eq_tw, bind_ok]
  by_cases hwake : c.incarnation.timers.wake.val < seq.FAR.val ∧ c.incarnation.timers.wake.val ≤ now1.val
  · simp only [hwake, decide_true, ↓reduceIte, Bool.false_eq_true]
    have hnot_ut : ¬ (c.incarnation.user_timeout_at.val < seq.FAR.val ∧ c.incarnation.user_timeout_at.val ≤ now1.val) := by
      rwa [← hidle_ut]
    have hidle_due : alive.Conn.idle_due iR iM eR eM { c with owes := true, now := now1 } now1 =
        ok (false, { c with owes := true, now := now1 }) := by
      unfold alive.Conn.idle_due
      cases hpa : c.incarnation.probe_answered <;>
        simp [htw, seq.sub0, seq_reached_eq_tw, hnot_idle, hnot_ut, hka_far]
      all_goals rw [← htw, ← hka_far]
    rw [hidle_due, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, seq_reached_eq_tw, bind_ok]
    have hNotRto : ¬ (c.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c.incarnation.timers.retransmit.val ≤ now1.val) := by
      rw [farRto]
      simp
    simp only [hNotRto, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    let s2 : conn.Conn B E := { c with owes := true, now := now1 }
    have htp2 : TwPreserved c s2 now1 :=
      ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩
    set b4 := if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then true else c.incarnation.ack_owed
    set i1 := if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then seq.FAR else c.incarnation.timers.ack
    have hb4i1 : (if decide (c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val) = true then ok (true, seq.FAR)
        else ok (c.incarnation.ack_owed, c.incarnation.timers.ack)) = ok (b4, i1) := by
      by_cases h : c.incarnation.timers.ack.val < seq.FAR.val ∧ c.incarnation.timers.ack.val ≤ now1.val <;> simp [b4, i1, h]
    simp only [and_self, decide_true, ↓reduceIte, hb4i1, bind_ok, uncurry_apply_pair]
    have hunsent : ∃ u : U64, conn.Conn.unsent iR iM eR eM
        { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } } = ok u := by
      unfold conn.Conn.unsent seq.sub0; simp [lift]
    obtain ⟨u, hu⟩ := hunsent
    rw [hu, bind_ok]
    rw [htw]
    simp only [bind_ok, uncurry_apply_pair]
    set i3 := if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
      (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true then seq.FAR else s2.incarnation.timers.persist
    have hi3 : (if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true then ok seq.FAR else ok s2.incarnation.timers.persist) = ok i3 := by
      by_cases h : (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true
      · simp only [i3, h, ↓reduceIte]
      · simp only [i3, h, Bool.false_eq_true, ↓reduceIte]
    rw [hi3, bind_ok]
    obtain ⟨w, hw, hwv⟩ := timers_settle_spec { s2.incarnation.timers with persist := i3, ack := i1 }
    rw [hw, bind_ok]
    refine ⟨_, rfl,
      { pres := ⟨rfl, htp2.now, htp2.reports, htp2.generation, htp2.bound, htp2.ends, htp2.send, htp2.recv,
          htp2.ts_recent, htp2.recv_cold, htp2.agreed, htp2.tos, htp2.hop_limit, htp2.nagle,
          htp2.retrans, htp2.user_timeout_ms, htp2.keep_alive_ms, htp2.cc, htp2.opened, htp2.reopen,
          htp2.time_wait, htp2.sacked, htp2.idle, htp2.ack_delay_ms, htp2.challenge, htp2.rtt,
          htp2.rtt_config, htp2.congestion, htp2.karn, htp2.send_cold, htp2.last_ack_sent,
          htp2.tx_base_sum, htp2.tx_max_len, htp2.reset, htp2.ecn_enabled, htp2.ecn_ece,
          htp2.ecn_cwr, htp2.ecn_red, htp2.has_rx_ack_window, htp2.last_rx_ack_window,
          htp2.probe_answered, (tickAck_inactive s2.incarnation.ack_owed s2.incarnation.timers.ack now1).trans htp2.ack_inactive,
          htp2.settings, htp2.send_buffer, htp2.recv_buffer, htp2.early, htp2.tw_at_far, htp2.probes_le, htp2.outstanding_since, htp2.probe_clear, htp2.last_send, htp2.isn, htp2.resend, htp2.cold_limited⟩
        owes_mono := fun _ => rfl
        ack_owed_mono := fun h => by
          show b4 = true; dsimp only [b4]; split <;> [rfl; exact h]
        retx_eq_or_far := Or.inl rfl
        ack_eq_or_owed := by
          dsimp only [i1, b4]
          split
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
        persist_eq_or_far := by
          dsimp only [i3]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩
        wake_eq := hwv
        timer_hold_imp := id
        timer_hold_mono := id
        cold_def_eq := rfl
        cold_sound := fun h => coldMaskSound_of_fields_eq h rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htp2.state.symm rfl
        times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩
        probes_le := le_refl _
        same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
      hka_far, rfl, rfl, ?_, hnot_idle⟩
    change (decide (c.incarnation.timers.time_wait.val < seq.FAR.val) &&
          decide (c.incarnation.timers.time_wait.val ≤ now1.val) ||
        decide (now1 = seq.FAR) && c.incarnation.tw_at_far) = false
    simpa only [isTimeWaitDue, show c.state = .TimeWait from htw, Bool.true_and] using hnot_tw
  · simp only [hwake, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with now := now1 }, rfl,
      { pres := ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩
        owes_mono := id
        ack_owed_mono := id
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
and keeps its timers; an `Idle.Off` row is unchanged. -/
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
      ((c.idle = conn.Idle.Off ∧ c3 = c) ∨ (c.idle = conn.Idle.On ∧
        c3 = { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No
          incarnation.probes_unanswered := 0#u8
          incarnation.last_heard := now1
          incarnation.keep_alive_from := now1
          incarnation.keep_alive_at := seq.FAR
          incarnation.user_timeout_at := seq.FAR })) := by
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c now1
  by_cases hid : c.idle = conn.Idle.On
  · obtain ⟨tm, hc', h1, h2, h3, h4, h5, h6⟩ := hon hid
    have hka_v : keepAliveVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.keep_alive_from := now1 } : conn.Conn B E) = seq.FAR := by
      unfold keepAliveVal
      have hs : c.incarnation.state = .TimeWait := htw
      simp [hs, conn.Conn.state, conn.Conn.keep_alive_owed, conn.Conn.keep_alive_ms]
    have hut_v : userTimeoutVal ({ c with
        incarnation.keep_alive_owed := conn.KeepAlive.No, incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1, incarnation.keep_alive_from := now1 } : conn.Conn B E) = seq.FAR := by
      unfold userTimeoutVal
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

private theorem tick_row_for_take_timeWait_live_step {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (htw : row.incarnation.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_idle : ¬ (row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : row.incarnation.timers.idle = row.user_timeout_at)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hwake0 : row.incarnation.timers.wake.val =
      min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.incarnation.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ row1 rows1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (false, { s with rows := rows1 }) ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows1 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 at_ = ok (some row1) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  obtain ⟨o, back, ho, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at ho; obtain rfl := Result.ok_injective ho
  have hupd := laws.rows.2.1 s.rows at_ row back hrm
  have htw_far_f := timeWaitFarGuard_false htw hnot_tw
  have hrow1 : ∃ row1,
      (do
        let b ← seq.reached row.incarnation.timers.wake now1
        if b then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else if (now1 = seq.FAR) && row.incarnation.tw_at_far then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else ok { row with now := now1 }) = ok row1 ∧
      TwLiveStep row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) := by
    rw [seq_reached_eq_tw, bind_ok]
    by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
    · simp only [hw, decide_true, ↓reduceIte]
      exact tick_timeWait_live_step
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 htw hnot_tw hnot_idle hidle_ut farRto hka_far hwake0
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f]
      exact ⟨{ row with now := now1 }, rfl,
        { pres := ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩
          owes_mono := id, ack_owed_mono := id, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hwake0,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc hle => ⟨ha.trans hle, hb.trans hle, hc.trans hle⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
        hka_far, rfl, rfl, hnot_tw, hnot_idle⟩
  obtain ⟨row1, hrun1, hst1, hka1, hut1, hid1, hntw1, hnidl1⟩ := hrow1
  obtain ⟨hcnt1, hrow_upd1⟩ := hupd row1
  refine ⟨row1, back (some row1), ?_, hst1, hka1, hut1, hid1, hntw1, hnidl1,
    hcnt1, by simpa using hrow_upd1 at_, fun j hj => by simpa [hj] using hrow_upd1 j⟩
  unfold Tcp.tick_row_for_take
  rw [hrm, bind_ok]
  simp only [htw, bind_ok, uncurry_apply_pair]
  have hrow_tw : ({ row with now := now1 } : conn.Conn Bf Rn) =
      { row with incarnation.state := conn.State.TimeWait, now := now1 } := by
    rw [← htw]
  have hi_res : (if now1 > row.now then ok now1 else ok row.now) = ok now1 := by
    by_cases hgt : now1 > row.now
    · simp [hgt]
    · have hle : now1.val ≤ row.now.val := by have : ¬ row.now.val < now1.val := hgt; omega
      simp only [hgt, ↓reduceIte]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  simp only [uncurry_apply_pair, hi_res, bind_ok]
  have hrep_eq : row1.reports.pending = row.reports.pending := by rw [hst1.pres.reports]
  have hadv_eq : row1.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed :=
    congrArg conn.RetransLimits.negative_advice_owed hst1.pres.retrans
  rw [hrow_tw] at hrun1
  have hState : row1.incarnation.state = .TimeWait := hst1.pres.state
  have heta : ({ row1 with incarnation.state := conn.State.TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hState]
  rw [seq_reached_eq_tw, bind_ok] at hrun1 ⊢
  by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
  · simp only [hw, decide_true, ↓reduceIte] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]
  · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]

private theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.tos &&& 252#u8) := by
  unfold conn.Conn.tx_tos
  cases c.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      unfold arrive.SYN arrive.RST; decide
    simp [bind_ok, lift, hbit]

theorem take_general_tw_no_reopen_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (huna_lim : row.send.una.val < seq.LIMIT.val) (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (route : reopenTwScope row seg = false ∨
      (reopenTwScope row seg = true ∧ TcpLayerTier1.timeWaitSynFresh row seg = false)) :
    ∃ row2 c' rows_final,
      TwLiveStep row row2 now1 ∧
      (reopenTwScope row seg = true → c' = row2) ∧
      arrive.Conn.arrive_open_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Row i,
          { s with
            clock := now1,
            rows := rows_final,
            reports_owed := if c'.reports.pending then true else s.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c') ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  let s1 : Tcp M Bf Rn Rw Ow Ls := { s with clock := now1, rows := rows' }
  have hsc1 : Tcp.step_clock mem s1 now1 = ok (now1, s1) := by
    rw [TcpLayerStepClock.step_clock_ite]
    have hnot : ¬ (now1 > now1) := fun h => Nat.lt_irrefl _ h
    simp [s1, hnot]
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem (s2 := s) hsame net _ _ hfind
  have hrow1_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows i = ok (some row) := by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' i = ok (some row)
    rw [hsame.2 i]; exact hrow
  have hnot_idl : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ now1.val) := by
    rw [hidle_eq]; exact hnot_ut
  obtain ⟨row1, rows1, htick, hst1, hka1, hut1, hid1, hntw1, hnidl1, hcnt1, hget1_i, hget1_ne⟩ :=
    tick_row_for_take_timeWait_live_step mem laws s1 i row now1 hrow1_get htw hnow hnot_tw
      hnot_idl hidle_eq farRto hka_far hwake0 hrep_sound hadv_sound
  obtain ⟨o1, back1, ho1, hrm1⟩ := laws.rows.1 rows1 i
  rw [hget1_i] at ho1; obtain rfl := Result.ok_injective ho1
  have farRto1 : row1.incarnation.timers.retransmit = seq.FAR :=
    hst1.retx_eq_or_far.elim (·.trans farRto) id
  have hrow1_step : ∃ row1b,
      (if decide (row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val) = true
       then output.Conn.tick
         mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
         mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
         { row1 with now := now1 } now1
       else ok { row1 with now := now1 }) = ok row1b ∧
      TwLiveStep row1 row1b now1 ∧
      isTimeWaitDue row1b now1 = false := by
    by_cases hw : row1.timers.wake.val < seq.FAR.val ∧ row1.timers.wake.val ≤ now1.val
    · simp only [hw, decide_true, ↓reduceIte]
      obtain ⟨r1b, hr1b, hst1b, -, -, -, hntw1b, -⟩ :=
        tick_timeWait_live_step
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 now1 hst1.pres.state hntw1 hnidl1 (by change row1.timers.idle = row1.user_timeout_at; rw [hid1, hut1]; exact hidle_eq) farRto1 hka1
          hst1.wake_eq
      exact ⟨r1b, hr1b, hst1b, hntw1b⟩
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ row1 with now := now1 }, rfl,
        { pres := ⟨hst1.pres.state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩
          owes_mono := id, ack_owed_mono := id, retx_eq_or_far := Or.inl rfl,
          ack_eq_or_owed := Or.inl rfl, persist_eq_or_far := Or.inl rfl,
          idle_eq_or_far := Or.inl ⟨rfl, rfl, rfl, rfl⟩, wake_eq := hst1.wake_eq,
          timer_hold_imp := id, timer_hold_mono := id, cold_def_eq := rfl, cold_sound := id,
          times_le := fun ha hb hc _ => by rw [hst1.pres.now] at ha hb hc; exact ⟨ha, hb, hc⟩,
          probes_le := le_refl _, same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ },
        hntw1⟩
  obtain ⟨row1b, hrun1b, hst1b, hntw1b⟩ := hrow1_step
  have hst02 : TwLiveStep row row1b now1 := hst1.trans hst1b
  have htw_far_f : ((now1 = seq.FAR) && row1b.incarnation.tw_at_far) = false := by
    unfold isTimeWaitDue at hntw1b
    rw [hst1b.pres.state] at hntw1b
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hntw1b
    cases h1 : decide (now1 = seq.FAR) <;> cases h2 : row1b.incarnation.tw_at_far
    · rfl
    · rfl
    · rfl
    · simp only [decide_eq_true_eq] at h1
      rcases hntw1b.2 with hf | hf
      · simp [h1] at hf
      · change row1b.incarnation.tw_at_far = false at hf
        rw [h2] at hf; cases hf
  obtain ⟨c', haow, quiet⟩ : ∃ c', arrive.Conn.arrive_open_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1b decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      (reopenTwScope row seg = true → c' = row1b) := by
    rcases route with ineligible | ⟨eligible, stale⟩
    · have hno_reop2 : reopenTwScope row1b seg = false :=
        (hst02.pres.reopen_scope_eq htw seg).trans ineligible
      have hp3 : row1b.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true :=
        Or.inl (by rw [hst02.pres.state]; intro h; cases h)
      have hns : row1b.state ≠ conn.State.SynReceived := by rw [hst02.pres.state]; intro h; cases h
      have hred := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b decoded seg bytes row.ends ce now1 hno_reop2 hp3 hns
      dsimp only at hred
      have hB2 : 4294967296 ≤ row1b.recv.next.val := by rw [hst02.pres.recv]; exact hB
      have hrx2 : row1b.recv.next.val < seq.LIMIT.val := by rw [hst02.pres.recv]; exact hrx_lim
      have hW2 : row1b.recv.edge.val - row1b.recv.next.val ≤ 1073741824 := by rw [hst02.pres.recv]; exact hW
      have hack_all : ∀ (sk : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (skl : U8),
          ∃ step c2, arrive.Conn.arrive_ack_with
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row1b seg sk skl = ok (step, c2) ∧
            step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
            (∀ r, step ≠ arrive.Step.Reset r) ∧
            (step = arrive.Step.Go →
              c2.recv.next.val < seq.LIMIT.val ∧
              ∀ c5 : conn.Conn Bf Rn,
                c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
                c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
                c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
                (ColdMaskSound c2 → ColdMaskSound c5) →
                ∃ c6, arrive.Conn.arrive_text
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  c5 seg bytes = ok c6) := by
        intro sk skl
        obtain ⟨ack, -, step, c2, hacw, hbad, hgood⟩ :=
          TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row1b seg sk skl hst02.pres.state
            (by change row1b.send.una.val < seq.LIMIT.val; rw [hst02.pres.send]; exact huna_lim) hrx2
            (by change row1b.agreed.send_shift.val ≤ 14; rw [hst02.pres.agreed]; exact hsh)
        have hstep : step = arrive.Step.Drop ∨
            (step = arrive.Step.Go ∧ c2.state = row1b.state ∧ c2.recv = row1b.recv) := by
          by_cases hb : ack.val < row1b.send.una.val - row1b.send.max_window.val ∨ ack.val > row1b.send.max.val
          · exact Or.inl (hbad hb).1
          · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
            refine Or.inr ⟨hs, ?_⟩
            by_cases hcond : row1b.send.una = row1b.send.iss ∧ row1b.send.una.val < ack.val
            · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
              rw [hc]; exact ⟨rfl, rfl⟩
            · rw [hnt hcond]; exact ⟨rfl, rfl⟩
        refine ⟨step, c2, hacw, ?_, ?_, ?_⟩
        · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
        · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
        · intro hgo
          rcases hstep with h | ⟨-, hst, hrecv⟩
          · rw [h] at hgo; cases hgo
          · refine ⟨by rw [hrecv]; exact hrx2, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
            obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes (by change c5.state = .TimeWait; rw [h5st, hst]; exact hst02.pres.state)
              (by change c5.recv.fin = true; rw [h5recv, hrecv, hst02.pres.recv]; exact hrfin)
              (by change c5.recv.next.val < seq.LIMIT.val; rw [h5recv, hrecv]; exact hrx2)
            exact ⟨c6, hc6⟩
      rw [hred]
      obtain ⟨-, -, c', hgen, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b seg bytes _ _ _ hns hB2 hrx2 hW2 htext (fun _ _ _ _ => hack_all _ _)
      exact ⟨c', hgen, fun bad => by rw [ineligible] at bad; cases bad⟩
    · have scope := (hst02.pres.reopen_scope_eq htw seg).trans eligible
      have old : canReopenTw row seg = false := by simp [canReopenTw, stale]
      have stillOld := hst02.pres.cannot_reopen htw seg old
      have noReceive := arrive_open_with_stale_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1b decoded seg bytes row1b.ends ce now1 scope stillOld
      rw [hst02.pres.ends] at noReceive
      exact ⟨row1b, noReceive, fun _ => rfl⟩
  have hrow1_tw : ({ row1 with incarnation.state := conn.State.TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hst1.pres.state]
  have harr_rw : arrive_row_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s.key decoded seg bytes net decoded.fields.source_port decoded.fields.destination_port ce now1 =
      ok (arrive.Reply.None, c') := by
    unfold arrive_row_with
    have hi_eq : (if now1 > row1.now then ok now1 else ok row1.now) = ok now1 := by
      rw [hst1.pres.now]; simp
    have state : row1b.incarnation.state = .TimeWait := hst1b.pres.state
    rw [hi_eq, bind_ok, seq_reached_eq_tw, bind_ok, hrun1b, bind_ok, state]
    simp only [htw_far_f, Bool.false_eq_true, ↓reduceIte, hends, bind_ok, haow]
  obtain ⟨hcnt2, hupd2⟩ := laws.rows.2.1 rows1 i row1 back1 hrm1 c'
  have hwo_false : Tcp.row_would_owe_reset mem { s1 with rows := rows1 } i seg = ok false :=
    row_would_owe_reset_phase3_spec mem { s1 with rows := rows1 } i row1 seg hget1_i
      (Or.inl (by rw [hst1.pres.state]; trivial))
  have state1 : row1.incarnation.state = .TimeWait := hst1.pres.state
  have notSynSent : row1.incarnation.state ≠ .SynSent := by
    rw [state1]
    exact conn.State.noConfusion
  have old : canReopenTw row seg = false := by
    rcases route with ineligible | ⟨_, stale⟩
    · simp [canReopenTw, ineligible]
    · simp [canReopenTw, stale]
  have cannotOpen : (TcpLayerTier1.timeWaitSynScope row1 seg &&
      TcpLayerTier1.timeWaitSynFresh row1 seg) = false :=
    hst1.pres.cannot_reopen htw seg old
  have hlisten_false : Tcp.listen_syn_would_owe_reset mem { s1 with rows := rows1 }
      i seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec _ _ _ _ _ _ hget1_i notSynSent,
      state1, cannotOpen]
    simp
  have hrep_if : (if c'.reports.pending = true then ok true else ok s.reports_owed) =
      ok (if c'.reports.pending = true then true else s.reports_owed) := by
    cases c'.reports.pending <;> rfl
  refine ⟨row1b, c', back1 (some c'), hst02, quiet, haow, ?_,
    hcnt2.trans (hcnt1.trans hsame.1),
    by simpa using hupd2 i,
    fun j hj => by rw [hupd2 j]; simp only [hj, ↓reduceIte]; rw [hget1_ne j hj]; exact hsame.2 j⟩
  unfold Tcp.take_general
  rw [hsc1, bind_ok]
  cases hsp : seg.stamps with
  | none =>
    have hso : ({ seg with stamps := none } : arrive.Seg) = seg := by rw [← hsp]
    simp only [uncurry_apply_pair, hdec, hseg, hign, hsp, hso, hfind1, (owedLaw laws).as_ref, bind_ok,
      Bool.false_eq_true, ↓reduceIte, htick]
    split
    · simp only [hwo_false, hlisten_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
  | some p =>
    rcases p with ⟨v, e⟩
    have hso : ({ seg with stamps := some (v, e) } : arrive.Seg) = seg := by rw [← hsp]
    simp only [uncurry_apply_pair, hdec, hseg, hign, hsp, hso, hfind1, (owedLaw laws).as_ref, bind_ok,
      Bool.false_eq_true, ↓reduceIte, htick]
    split
    · simp only [hwo_false, hlisten_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair,
        hrm1, state1, hrow1_tw]
      rw [harr_rw]
      cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
        simp [hcs, hp, tx_tos_rst_spec, TcpLayerTopCloseSpec.reset_tsval_spec, bind_ok, uncurry_apply_pair, hrep_if, s1, Bool.or_eq_true]

/-- The ordinary receive uses the shared live TIME-WAIT row walk. -/
theorem take_general_tw_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (huna_lim : row.send.una.val < seq.LIMIT.val) (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (hno_reop : reopenTwScope row seg = false) :
    ∃ row2 c' rows_final,
      TwLiveStep row row2 now1 ∧
      arrive.Conn.arrive_open_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
        ok (.Row i,
          { s with
            clock := now1,
            rows := rows_final,
            reports_owed := if c'.reports.pending then true else s.reports_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c') ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  obtain ⟨ticked, row', rows, step, _, received, taken, count, chosen, other⟩ :=
    take_general_tw_no_reopen_spec mem laws s rows' net bytes syns ce now1
      hsame hdec hseg hign hfind hrow htw hrfin hB hrx_lim hW huna_lim hsh htext hnow hnot_tw
      hnot_ut farRto hka_far hidle_eq hwake0 hrep_sound hadv_sound hends (Or.inl hno_reop)
  exact ⟨ticked, row', rows, step, received, taken, count, chosen, other⟩

#print axioms TcpLayerTopCloseArriveTwClassify.take_general_tw_spec

end TcpLayerTopCloseArriveTwClassify
