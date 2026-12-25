import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the congestion-control update and the slot update in the connection set -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem rmi_update_cc_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with incarnation.cc := cc } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm [.cubic]
    (fun p hp => by
      cases p <;> first
        | exact (hp (by decide)).elim
        | simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf
  cases f <;> try exact absurd hf (by decide)
  case cubic_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds, rowCubicSync]
    intro four live active
    change cc.cubic.epoch_active = true at active
    have kept := epoch active
    rw [kept] at active
    rw [kept]
    exact hm.cubic_sync four live active

theorem slotInv_update_cc_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i
      { row with incarnation.cc := cc } := by
  have hback : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i
      { row with incarnation.cc := cc } inc → TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc :=
    fun inc ha => TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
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
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha => h.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha => h.ack_deadline_armed inc idx rx (hback inc ha)
      unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (hback inc ha)
      unacked_retransmit_armed := fun inc ha => h.unacked_retransmit_armed inc (hback inc ha)
      zwp_armed := fun inc b ha => h.zwp_armed inc b (hback inc ha)
      window_waits := fun inc ha => (h.window_waits inc (hback inc ha)).of_frame id
      fin_queued_progress := fun inc ha => h.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h.fin_queued_ready inc (hback inc ha)
      text_kept := fun inc ha => (h.text_kept inc (hback inc ha)).of_frame id
      resend_kept := fun inc ha => (h.resend_kept inc (hback inc ha)).of_frame id
      unsent_progress := fun inc ha => h.unsent_progress inc (hback inc ha)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have h3 := h.slot_wf.recv_storage
  have h4 := h.slot_wf.send_storage
  have h5 := h.slot_wf.early_rows
  have h15 := h.slot_wf.listener
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      listener := fun hl => by
          obtain ⟨w1, inc, last, matched, g⟩ := h15 hl
          exact ⟨w1, inc, last, rmi_update_cc_local matched cc epoch, g⟩
      connected := fun ft => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc, last, matched, g⟩ := bounds ft
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc, last, rmi_update_cc_local matched cc epoch, g⟩ }

theorem rmi_denied_shape_update_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (persist wake : U64) (eff : U64) (hNow : row.now.val ≤ eff.val) :
    let current : conn.Conn Bf Rn :=
      { row with
        incarnation.timers := { row.timers with persist := persist, wake := wake } }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { current with owes := false } inc ∧
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { current with now := eff } inc := by
  intro current
  have hcur : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm current inc :=
    TcpLayerTopFrame.rowMatchesInc_row_step hm []
      (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
      (fun f hf => by cases f <;> exact absurd hf (by decide))
  refine ⟨?_, TcpLayerTopTimersTickRfc.rmi_now_bump hcur hNow⟩
  refine TcpLayerTopFrame.rowMatchesInc_row_step hcur []
    (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf; cases f <;> exact absurd hf (by decide)

theorem build_inputs_of_slotInv_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) :
    RingWf (bufLaw laws) row.recv_buffer ∧
    row.early.len.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    row.agreed.receive_shift.val ≤ 14 ∧
    row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
    (row.state ≠ .SynSent →
      row.agreed.send_mss.val ≤ (TcpEffect.deviceMss row.ends.network deviceMtu).val) ∧
    TcpLayerTopTimersBurstHost.ColdTxSound row ∧
    TxChecksumAndMtuOk row := by
  have hRing := inv.slot_wf.recv_ring
  have hRuns := inv.slot_wf.early_runs
  have bounds := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, hShift, _, _, _, hWnd, _, _, _, _, _, _, _, _, _, _, hTx, _, _, _, _,
    _, _, matched, _⟩ := bounds four
  refine ⟨hRing, hRuns.1, hShift, hWnd, fun hns => ?_, inv.cold_mask_sound.1, hTx⟩
  have ha := (matched.agreed_sync four hns).1
  cases hst : row.agreed.stamps <;> simp only [hst] at ha <;> omega

/-- RCV.NXT stays at most `LIMIT - 2` on a live row: RCV.NXT <= right edge < LIMIT - 1. -/
theorem next_lim_of_slotInv_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) :
    row.recv.next.val ≤ seq.LIMIT.val - 2 := by
  have bounds := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hle, _, _, hlt, _⟩ := bounds four
  omega

theorem rel_of_slot_update_in_cs_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = s.advice_owed)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, inc ∈ cs (slotRecordId at_ row) →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hrec_new : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      RowRecords deviceMtu (runsLaw laws) row inc → RowRecords deviceMtu (runsLaw laws) row' inc)
    (arming : OrphanDeadlineRead (cs (slotRecordId at_ row)) row →
      OrphanDeadlineRead (cs (slotRecordId at_ row)) row')
    (hreopen : row'.reopen = row.reopen)
    (hdtw : ∀ da, TcpLayerTopInv.DeferredTwLive da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive da row' := by dtw_step)
    (retry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (cs (slotRecordId at_ row)) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (cs (slotRecordId at_ row)) := by retry_kept)
    (rowEnd : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs (slotRecordId at_ row')) := by row_end_kept) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h := by
  have hall : ∀ j r, SlotSome mem s' j r →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed j r := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact hnew (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 hnb hdue hslot)
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      have hs0 : SlotSome mem s j r := ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩
      exact TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 hnb hdue hs0)
        hup.clock (fun h0 => by rw [hro]; exact h0) (fun h0 => by rw [hao]; exact h0)
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ r.generation = r0.generation ∧ r.state = r0.state ∧
        r.ends = r0.ends ∧ r.bound = r0.bound ∧ r.reset = r0.reset ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ da, TcpLayerTopInv.DeferredTwLive da r0 → r.state ≠ .Closed →
          (r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TcpLayerTopInv.DeferredTwLive da r) := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row, hslot, hgen, hstate, hends, hbound, hreset, hpend, hpendR, hdef, hdtw⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      exact ⟨r, ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ h _ _ => h⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧ r.state = r0.state ∧
        r.reset = r0.reset ∧ r.reports.pending = r0.reports.pending ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ inc, inc ∈ cs (slotRecordId j r0) →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r inc) := by
    intro j r0 hs0
    by_cases hji : j = at_
    · subst hji
      obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      obtain ⟨_, _, _, hread0⟩ := hslot
      rw [hread0] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row', ⟨cnt, hup.count.trans hcnt, hlt, hup.at_row⟩,
        by simp [slotRecordId, hgen], hstate, hreset, hpend, hpendR, hdef, hrmi⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      exact ⟨r0, ⟨cnt, hup.count.trans hcnt, hlt, (hup.other j hji).trans hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l := by
    refine hci.frame [.rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case cookies => exact hup.cookies
      case cookieAckMtu => exact hup.cookie_ack_mtu
      case deviceMtu => exact hup.device_mtu
      case clock => exact hup.clock
      case clockLe => rw [hup.clock]
      case owed => exact hup.owed
      case owedLen => exact hup.owed_len
      case owedStart => exact hup.owed_start
      case turn => exact hup.turn
      case count => exact hup.count
      case deferredMask => exact hup.deferred_mask
      case deferredAt => exact hup.deferred_at
    · clock_rest
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hgen', _, _, _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst, by rw [← hdef']; exact hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hgen', hst', _, _, _, _, _, hdef', _⟩ := hback j r hs
        have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst) (by rw [← hdef']; exact hbit)
      deferred_tw_live := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, -, hst', _, _, _, _, _, hdef', hdtw'⟩ := hback j r hs
        rw [hup.deferred_at]
        exact hdtw' _ (hq.deferred_tw_live j r0 hs0 (by rw [← hst']; exact hst) (by rw [← hdef']; exact hbit)) hst hbit
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hgen', _, _, _, _, _, hpr', _⟩ := hback j r hs
            have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have activeBack : ∀ j r inc, ActiveRowInc deviceMtu mem laws s' cs l j r inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l j old inc ∧
        slotRecordId j r = slotRecordId j old ∧ r.reopen = old.reopen := by
    rintro j r inc ⟨hs, active⟩
    rcases (TcpLayerTopTimersTickFrame.slot_cases hup hslot j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · have oldInv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 hnb hdue hslot
      have oldActive := TcpLayerTopTimersTickNow.activeAt_back oldInv hstate hgen active
      exact ⟨row, ⟨hslot, oldActive⟩, by unfold slotRecordId; rw [hgen], hreopen⟩
    · exact ⟨r, ⟨hs0, active⟩, rfl, rfl⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs l :=
    hRows.1.keep_same_history (gen := hup.generation)
    { count_ok := by rw [hup.count]; exact hRows.1.count_ok
      rows := fun j r hs => (hall j r hs).toRowClauses
      reopen_no_syn_data := hRows.1.reopen_no_syn_data
      listen_start_clean := hRows.1.listen_start_clean
      all_syns_ws := hRows.1.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno => by
        apply hRows.1.closed_inc_ended nm hnm inc hinc
        rintro ⟨j, r0, hs0, hst0, hidr, hm⟩
        obtain ⟨r, hs, hid', hst', _, _, _, _, hrm⟩ := hfwd j r0 hs0
        subst hidr
        exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', hrm inc hinc hm⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, _⟩ := hback j r2 hs2
        rw [he1, he2]
        exact hRows.1.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 } activeBack
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs l :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv deviceMtu mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha => (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      window_waits := fun j r inc ha => (hall j r ha.1).window_waits inc ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha => (hall j r ha.1).pending_report_pullable inc ha.2 }
  have hRec' : RecordsInv deviceMtu laws s' cs := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hRows.2 hup hslot (fun _ _ => rfl) ?_ rowEnd
    intro old
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation hgen]
    exact old.of_kept (fun inc last => hrec_new inc last) arming retry
  exact ⟨hRel.kept, hClk', hQ', ⟨cs, hR, ⟨hRows', hRec'⟩, hnb', hdue'⟩,
    hRel.only_logged, hRel.opened⟩

theorem rel_row_now_bump_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ { row with now := eff })
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hNowLe : row.now.val ≤ eff.val) (hEffEq : eff = s.clock) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h := by
  obtain ⟨rel', rows', nb', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hRel hR hRows.1 hNB hDue hslot hup
      hro hao rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => TcpLayerTopTimersTickRfc.rmi_now_bump matched hNowLe)
      (fun inv => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump inv hNowLe (by rw [hEffEq])) hup.clock hro hao)
  have hRec' : RecordsInv deviceMtu laws s' cs := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hRows.2 hup hslot (fun _ _ => rfl) ?_
    intro old
    exact old.of_kept (fun _ _ hr0 =>
      rowRecords_of_same_fields hr0 rfl hNowLe rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl
        (fun hss => (hr0.2.1.syn_sent hss).ack_far)
        (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
        rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
        rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
        (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hNowLe))
  exact ⟨rel'.kept, rel'.clock_inv, rel'.host_queue, ⟨cs, hR, ⟨rows', hRec'⟩, nb', due'⟩,
    rel'.only_logged, rel'.opened⟩

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
