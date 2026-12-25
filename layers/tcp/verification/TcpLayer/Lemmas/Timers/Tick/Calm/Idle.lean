import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCalmIdle`): the first steps of a tick that logs nothing

When the wake is reached and TIME-WAIT is not due, `Conn::tick` sets `owes := true`
and runs `idle_due`. This file carries a slot's facts across both steps when
`idle_due` does not close the row:
* `slotInv_owes_true`: `SlotInv` holds for `{ row with owes := true }`;
* `idle_due_kept_of`: `idle_due` answers `closed = false` exactly when the user
  timeout is not reached and the `now = FAR` user-timeout branch does not apply;
* `idle_due_kept`: the rows `idle_due` returns with `closed = false` (`IdleKept`);
* `idleKept_fields`: the fields such a row keeps;
* `rmi_idle_kept`, `slotInv_idle_kept`: `RowMatchesInc` and `SlotInv` across it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickRow
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCalmIdle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem ne_closed_of_ft {s : conn.State} (h : HasFourTuple s) : s ≠ .Closed := by
  intro hc; subst hc; exact h

theorem ne_listen_of_ft {s : conn.State} (h : HasFourTuple s) : s ≠ .Listen := by
  intro hc; subst hc; exact h

/-- The row returned by `idle_due` with `closed = false`, either immediately or after
adjusting the keep-alive bookkeeping and rearming the idle deadlines. -/
def IdleKept {B E : Type} (row row' : conn.Conn B E) (now : U64) : Prop :=
  row' = row ∨ IdleRearmed row row' now

/-- Neither the user timeout nor the keep-alive probe limit is due. -/
def IdleNoClose {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
  ¬ idleUtAtFar row now ∧
  ¬ KeepAliveAbortDue row now

theorem IdleNoClose.of_not_due {B E : Type} {row : conn.Conn B E} {now : U64}
    (notDue : ¬ IdleCloseDue row now) : IdleNoClose row now :=
  ⟨fun due => notDue (.inl (.inl due)), fun far => notDue (.inl (.inr far)),
    fun exhausted => notDue (.inr exhausted)⟩

/-- `idle_due` returning `closed = false` gives `IdleKept` and `IdleNoClose`. -/
theorem idle_due_kept {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (hidle_exact :
      row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row))
    (h : alive.Conn.idle_due bR bM eR eM row now = ok (false, row')) :
    IdleKept row row' now ∧ IdleNoClose row now := by
  obtain ⟨closed, r', heq, _, hf⟩ := idle_due_spec bR bM eR eM row now hiss hidle_exact
  rw [h] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj heq)
  obtain ⟨⟨hut, hfar, hka⟩, hshape⟩ := hf rfl
  refine ⟨?_, hut, hfar, hka⟩
  exact hshape.imp And.right id

/-- `idle_due` does not close the row when neither the user timeout nor the
keep-alive probe limit is due. -/
theorem idle_due_kept_of {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (hidle_exact :
      row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row))
    (hno : IdleNoClose row now) :
    ∃ row', alive.Conn.idle_due bR bM eR eM row now = ok (false, row') := by
  obtain ⟨closed, r', heq, ht, _⟩ := idle_due_spec bR bM eR eM row now hiss hidle_exact
  cases closed with
  | false => exact ⟨r', heq⟩
  | true =>
    exfalso
    obtain ⟨hcase, _⟩ := ht rfl
    rcases hcase with ⟨h1 | hfar, _⟩ | ⟨hka, _⟩
    · exact hno.1 ⟨h1.2.1, h1.2.2.1⟩
    · exact hno.2.1 hfar
    · exact hno.2.2 hka

/-- The fields a row kept by `idle_due` shares with its input. -/
structure IdleKeptFields {B E : Type} (row row' : conn.Conn B E) : Prop where
  state : row'.state = row.state
  generation : row'.generation = row.generation
  ends : row'.ends = row.ends
  bound : row'.bound = row.bound
  reset : row'.reset = row.reset
  reports : row'.reports = row.reports
  retrans : row'.retrans = row.retrans
  cold_mask : row'.cold_mask = row.cold_mask
  owes : row'.owes = row.owes
  send : row'.send = row.send
  recv : row'.recv = row.recv
  ecn : row'.ecn = row.ecn
  delayed_ack : TcpEffect.DelayedAck row row'
  now : row'.now = row.now
  timers_retransmit : row'.timers.retransmit = row.timers.retransmit
  timers_persist : row'.timers.persist = row.timers.persist
  timers_time_wait : row'.timers.time_wait = row.timers.time_wait
  tw_at_far : row'.tw_at_far = row.tw_at_far
  orphaned : row'.orphaned = row.orphaned
  ended : row'.incarnation.ended = row.incarnation.ended
  congestion : row'.congestion = row.congestion
  rtt : row'.rtt = row.rtt
  rtt_config : row'.rtt_config = row.rtt_config
  next_rtt_config : row'.next_rtt_config = row.next_rtt_config
  probe_answered : row'.probe_answered = row.probe_answered
  agreed : row'.agreed = row.agreed
  cc : row'.cc = row.cc
  send_cold : row'.send_cold = row.send_cold
  sacked : row'.sacked = row.sacked
  karn : row'.karn = row.karn
  resend : row'.resend = row.resend
  opened : row'.opened = row.opened
  reopen : row'.reopen = row.reopen
  idle : row'.idle = row.idle
  user_timeout_ms : row'.user_timeout_ms = row.user_timeout_ms
  keep_alive_ms : row'.keep_alive_ms = row.keep_alive_ms
  outstanding_since : row'.outstanding_since = row.outstanding_since
  recv_cold : row'.recv_cold = row.recv_cold
  send_buffer : row'.send_buffer = row.send_buffer
  early : row'.early = row.early
  settings : row'.settings = row.settings
  last_send : row'.last_send = row.last_send
  probes_unanswered : row'.probes_unanswered = row.probes_unanswered
  challenge : row'.challenge = row.challenge
  flight : row'.flight = row.flight

theorem idleKept_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    IdleKeptFields row row' := by
  have delayed : TcpEffect.DelayedAck row row' := by
    rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact .kept rfl rfl
    rcases rearmed.row_change with rfl | ⟨_, _, run⟩
    · exact .kept rfl rfl
    · exact run.delayed_ack.trans_same rfl rfl
  rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
  swap
  rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
  all_goals
    exact
      { state := rfl
        generation := rfl
        ends := rfl
        bound := rfl
        reset := rfl
        reports := rfl
        retrans := rfl
        cold_mask := rfl
        owes := rfl
        send := rfl
        recv := rfl
        ecn := rfl
        delayed_ack := delayed
        now := rfl
        timers_retransmit := rfl
        timers_persist := rfl
        timers_time_wait := rfl
        tw_at_far := rfl
        orphaned := rfl
        ended := rfl
        congestion := rfl
        rtt := rfl
        rtt_config := rfl
        next_rtt_config := rfl
        probe_answered := rfl
        agreed := rfl
        cc := rfl
        send_cold := rfl
        sacked := rfl
        karn := rfl
        resend := rfl
        opened := rfl
        reopen := rfl
        idle := rfl
        user_timeout_ms := rfl
        keep_alive_ms := rfl
        outstanding_since := rfl
        recv_cold := rfl
        send_buffer := rfl
        early := rfl
        settings := rfl
        last_send := rfl
        probes_unanswered := rfl
        challenge := rfl
        flight := rfl }

/-- `RowMatchesInc` across `idle_due` with `closed = false`. -/
theorem rmi_idle_kept {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hnow_eq : row.now.val = now.val)
    (hka_le : HasFourTuple row.state → row.keep_alive_from.val ≤ row.now.val)
    (hoff_far : row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR)
    (hka_exact : row.idle = conn.Idle.On → row.keep_alive_at.val = keepAliveDeadline row)
    (h : IdleKept row row' now) :
    RowMatchesInc deviceMtu lwB lwE l nm row' inc := by
  refine TcpLayerTopTimersTickRfc.rmi_idle_false hrm hnow_eq hka_le hoff_far hka_exact ?_
  rcases h with rfl | ⟨r1, deadlines, rfl, rearmed⟩
  · exact Or.inl rfl
  · have hr1 := rearmed.row_change
    rcases deadlines with ⟨ka, ut, it, wt⟩
    refine Or.inr ⟨r1, ka, ut, it, wt, hr1, rfl⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `activeAt_back` with the activity premise first, so the updated row is read off it. -/
theorem activeAt_back' {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (ha : ActiveAt deviceMtu laws cs l i row' inc)
    (hst : row'.state = row.state) (hgen : row'.generation = row.generation) :
    ActiveAt deviceMtu laws cs l i row inc :=
  activeAt_back h hst hgen ha

/-- The slot facts hold after `owes := true` on a row with a four-tuple. -/
theorem slotInv_owes_true {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hft : HasFourTuple row.state) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i { row with owes := true } := by
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i { row with owes := true } inc →
      ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    activeAt_back (row' := { row with owes := true }) h rfl rfl ha
  have hrd : RowReadyOrDeferred ({ row with owes := true } : conn.Conn Bf Rn) := Or.inl rfl
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨d1, d2, d3, d4, d5⟩ := h.idle_deadlines_exact
        exact ⟨d1, d2, d3, d4, d5.frame rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
          (ready := fun _ _ => .inl rfl)⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun _ _ _ => Or.inl hrd
      active_open_syn_due := fun _ _ _ _ => Or.inl hrd
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        exact ⟨n1, n2, n3, hd.imp (fun hh => ⟨hh.1, rfl⟩) id⟩
      unacked_rto_armed := fun inc t0 ha ht0 =>
        ⟨(h.unacked_rto_armed inc t0 (hback inc ha) ht0).1, Or.inl hrd⟩
      unacked_retransmit_armed := fun inc ha hlt =>
        h.unacked_retransmit_armed inc (hback inc ha) hlt
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl hrd, fun _ => Or.inl hrd⟩
      fin_queued_progress := fun _ _ _ => Or.inl hrd
      fin_queued_ready := fun _ _ _ _ _ _ => .inl hrd
      text_kept := fun _ _ => .of_ready hrd
      resend_kept := fun inc ha => (h.resend_kept inc (hback inc ha)).of_frame fun _ => hrd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl hrd
      pending_reset_tracked := fun _ => rfl
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h11 := h.slot_wf.keep_alive_ms_ok
  have h12 := h.slot_wf.user_timeout_ms_ok
  have hfr := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => absurd hc (ne_closed_of_ft hft)
      listener := fun hl => absurd hl (ne_listen_of_ft hft)
      connected := fun hf => ?_ }
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hfr hf
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
    TcpLayerTopTimersTickRfc.rmi_owes_true hm, c⟩

/-- The slot facts hold across `idle_due` with `closed = false`, run at the row's own
clock `now = row.now`. -/
theorem slotInv_idle_kept {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row' : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hnow : row.now = now) (howes : row.owes = true) (hk : IdleKept row row' now) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row' := by
  rcases hk with rfl | ⟨r1, deadlines, rfl, rearmed⟩
  · exact h
  rcases deadlines with ⟨ka, ut, it, wt⟩
  have hon := rearmed.idle_on
  have hr1 := rearmed.row_change
  have hka := rearmed.keep_alive_val
  have hut := rearmed.user_timeout_val
  have hit := rearmed.idle_val
  have hwt := rearmed.wake_val
  have h11 := h.slot_wf.keep_alive_ms_ok
  have h12 := h.slot_wf.user_timeout_ms_ok
  have hfr := h.slot_wf.connected
  have keepAliveFrom (four : HasFourTuple row.state) : row.keep_alive_from.val ≤ row.now.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := hfr four
    exact bound
  have hkf : HasFourTuple row.state → r1.keep_alive_from.val ≤ row.now.val := by
    intro hf
    have bound := keepAliveFrom hf
    rcases hr1 with rfl | ⟨_, _, run⟩
    · exact bound
    · cases run with
      | owed => exact bound
      | owedAck => exact bound
      | restart => exact Nat.le_of_eq (congrArg UScalar.val hnow.symm)
  have hown : r1.keep_alive_ms = seq.FAR → r1.keep_alive_owed = conn.KeepAlive.No := by
    intro hms
    rcases hr1 with rfl | ⟨hkr, hkr2, run⟩
    · exact h.idle_deadlines_exact.2.1 hms
    · cases run with
      | owed =>
        exfalso
        have hka_eq := (h.idle_deadlines_exact.2.2.2.1 hon).1
        rw [hka_eq] at hkr2
        unfold keepAliveDeadline at hkr2
        have hms' : row.keep_alive_ms = seq.FAR := hms
        simp [hms'] at hkr2
      | owedAck =>
        exfalso
        have hka_eq := (h.idle_deadlines_exact.2.2.2.1 hon).1
        rw [hka_eq] at hkr2
        unfold keepAliveDeadline at hkr2
        have hms' : row.keep_alive_ms = seq.FAR := hms
        simp [hms'] at hkr2
      | restart => exact h.idle_deadlines_exact.2.1 hms
  have hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { r1 with
          incarnation.timers := { r1.timers with idle := it, wake := wt },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut } inc := fun inc hm =>
    rmi_idle_kept hm (congrArg UScalar.val hnow) keepAliveFrom
      (fun hoff => (h.idle_deadlines_exact.2.2.1 hoff).1)
      (fun hon => (h.idle_deadlines_exact.2.2.2.1 hon).1)
      (Or.inr
        ⟨r1, { keep_alive_at := ka, user_timeout_at := ut, idle_at := it, wake_at := wt }, rfl, rearmed⟩)
  have hft_bounds : HasFourTuple r1.state →
      r1.send.iss.val ≤ r1.send.una.val ∧
      r1.keep_alive_from.val ≤ r1.now.val ∧
      r1.outstanding_since.val ≤ r1.now.val ∧
      r1.last_heard.val ≤ r1.now.val ∧
      1000 ≤ r1.rtt.rto.val := by
    intro hf
    have hf0 : HasFourTuple row.state := by
      rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact hf
    obtain ⟨_, a2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a19, _, _, _, a23, a24, _⟩ :=
      hfr hf0
    have hk := hkf hf0
    rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨a2, hk, a23, a24, a19⟩
  have hon1 : r1.idle = conn.Idle.On := by
    rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact hon
  have hms1 : r1.keep_alive_ms = seq.FAR ∨
      (1 ≤ r1.keep_alive_ms.val ∧ r1.keep_alive_ms.val ≤ seq.FAR.val / 4) := by
    rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact h11
  have hut1 : r1.user_timeout_ms = seq.FAR ∨
      (1 ≤ r1.user_timeout_ms.val ∧ r1.user_timeout_ms.val ≤ seq.FAR.val / 4) := by
    rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact h12
  have hdue1 : KaOwedDue r1 := by
    have hka_eq := (h.idle_deadlines_exact.2.2.2.1 hon).1
    rcases hr1 with rfl | ⟨hkr, hkr2, run⟩
    · exact h.idle_deadlines_exact.2.2.2.2
    · cases run with
      | owed | owedAck =>
        intro _ _
        have hnv : now.val = row.now.val := congrArg UScalar.val hnow.symm
        obtain ⟨k1, k3⟩ := KaOwedDue.at_deadline (t := now.val)
          (by rw [← hka_eq]; exact hkr) (by rw [← hka_eq]; exact hkr2)
        rw [hnv] at k1 k3
        refine ⟨fun hp0 => ?_, k3, fun _ => .inl howes⟩
        have hpr0 : row.probes_unanswered.val = 0 := by simpa [TcpEffect.owedAckRow] using hp0
        have hnot : ¬ 0 < row.probes_unanswered.val := by omega
        simp only [hnot, ↓reduceIte] at k1
        exact k1
      | restart =>
        intro ho _
        exfalso
        have hlt : keepAliveDeadline row < seq.FAR.val := by rw [← hka_eq]; exact hkr2
        have ho' : row.keep_alive_owed = conn.KeepAlive.Owed := ho
        unfold keepAliveDeadline at hlt
        simp [ho'] at hlt
  have hnb := arm_idle_notBefore r1 _ ka ut it wt rfl hon1 hka hut hit hms1 hut1 hft_bounds
  have hack_armed : ∀ inc idx rx,
      ActiveAt deviceMtu laws cs l i
        { r1 with
          incarnation.timers := { r1.timers with idle := it, wake := wt },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut } inc →
      inc.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
      r1.state ≠ .Closed ∧ r1.state ≠ .Listen ∧ r1.state ≠ .SynSent ∧
      ((r1.ack_owed = true ∧ r1.owes = true) ∨
       (r1.ack_owed = true ∧ (r1.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l (slotRecordId i r1) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clk.val)) ∨
       (r1.timers.ack ≠ seq.FAR ∧ r1.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
    intro inc idx rx ha hidx hneed hno
    rcases hr1 with rfl | ⟨_, _, run⟩
    · exact h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hidx hneed hno
    · cases run with
      | owed =>
        exact h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hidx hneed hno
      | owedAck =>
        have hold := h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hidx hneed hno
        exact ⟨hold.1, hold.2.1, hold.2.2.1, Or.inl ⟨rfl, howes⟩⟩
      | restart =>
        exact h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hidx hneed hno
  rcases hr1 with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
  all_goals
    exact
      { row_now_le := h.row_now_le
        row_ecn_hold_clock := h.row_ecn_hold_clock
        row_fresh_isn := h.row_fresh_isn
        reports_owed_sound := h.reports_owed_sound
        advice_owed_sound := h.advice_owed_sound
        cold_mask_sound := h.cold_mask_sound
        live_no_reset := h.live_no_reset
        live_no_close_report := h.live_no_close_report
        est_fin_none := h.est_fin_none
        est_recv_fin := h.est_recv_fin
        closed_fin_none := h.closed_fin_none
        iss_lt := h.iss_lt
        rx_shift_eq := h.rx_shift_eq
        retrans_limits_wf := h.retrans_limits_wf
        next_rtt_default := h.next_rtt_default
        syn_una_iss_sync := h.syn_una_iss_sync
        ts_offset_sync := h.ts_offset_sync
        receive_shift_sync := h.receive_shift_sync
        pre_sync_clean := h.pre_sync_clean
        send_max_le_buf := h.send_max_le_buf
        slot_wf := { h.slot_wf with
            closed := fun hc => absurd hc (ne_closed_of_ft hft)
            listener := fun hl => absurd hl (ne_listen_of_ft hft)
            connected := fun hf => by
                obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                  a18, a19, a20, _, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hfr hf
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                  a18, a19, a20, hkf hf, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
                  hrmi inc hm, c⟩ }
        reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (activeAt_back' h ha rfl rfl)
        rto_floor := fun inc ha => h.rto_floor inc (activeAt_back' h ha rfl rfl)
        persist_floor := fun inc ha => h.persist_floor inc (activeAt_back' h ha rfl rfl)
        persist_at_una := fun inc ha => h.persist_at_una inc (activeAt_back' h ha rfl rfl)
        time_wait_exact := fun inc ha => h.time_wait_exact inc (activeAt_back' h ha rfl rfl)
        time_wait_only := h.time_wait_only
        user_timeout_valid := hnb.1
        idle_positive_and_eligible := hnb.2
        idle_deadlines_exact := ⟨hit, hown,
          fun hoff => absurd (hon.symm.trans hoff) (by intro he; cases he),
          fun _ => ⟨hka, hut⟩, KaOwedDue.frame hdue1 rfl rfl rfl rfl rfl rfl rfl (le_refl _)⟩
        rtt_min_floor := h.rtt_min_floor
        timers_wake_eq := hwt
        owed_conn_replies := fun _ _ _ => Or.inl (Or.inl howes)
        active_open_syn_due := fun inc ha => h.active_open_syn_due inc (activeAt_back' h ha rfl rfl)
        ack_deadline_armed := hack_armed
        unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (activeAt_back' h ha rfl rfl)
        unacked_retransmit_armed := fun inc ha => h.unacked_retransmit_armed inc (activeAt_back' h ha rfl rfl)
        zwp_armed := fun inc b ha => h.zwp_armed inc b (activeAt_back' h ha rfl rfl)
        fin_queued_progress := fun inc ha => h.fin_queued_progress inc (activeAt_back' h ha rfl rfl)
        fin_queued_ready := fun inc ha => h.fin_queued_ready inc (activeAt_back' h ha rfl rfl)
        text_kept := fun _ _ => .of_ready (Or.inl howes)
        resend_kept := fun inc ha => (h.resend_kept inc (activeAt_back' h ha rfl rfl)).of_frame fun _ => .inl howes
        unsent_progress := fun inc ha => h.unsent_progress inc (activeAt_back' h ha rfl rfl)
        pending_reset_tracked := h.pending_reset_tracked
        pending_report_pullable := fun inc ha => h.pending_report_pullable inc (activeAt_back' h ha rfl rfl) }

end

#print axioms idle_due_kept
#print axioms idle_due_kept_of
#print axioms idleKept_fields
#print axioms rmi_idle_kept
#print axioms slotInv_owes_true
#print axioms slotInv_idle_kept

/-- `idle_due` keeps the time of the last keep-alive. -/
theorem idleKept_last_keep_alive {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) : row'.last_keep_alive = row.last_keep_alive := by
  rcases h with rfl | ⟨_, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

end TcpLayerTopTimersTickCalmIdle

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

end TcpLayerTopHandshakeSynRecvDuePlus
