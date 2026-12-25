import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenSlot`): the slot facts of the row back in LISTEN

An R2 return to LISTEN (`TcpLayerTopTimersTickReturnRun.tick_return_listen_run`) leaves in the
slot `listenRow X rs`, the row `listen_again` makes from the row `X` the R1 marks left
(`TcpLayerTopHandshakeSynRecvEndNextListen.listenRow`: LISTEN, buffers emptied, every timer
stopped, settings kept). `slotInv_listenRow` proves its slot facts (`SlotInv`) from the
SYN-RECEIVED row's, given that `X` agrees with that row on what the facts read (buffers,
send state, SACK runs, R1 and R2 limits, settings), a clock no later than the host's, the
host's report and advice flags covering `X`'s, the LISTEN row's cold mask sound, and the row
matching the record's last log `d` (`RowMatchesInc`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvEndNextListenSlot (ringWf_clear)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnListenSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The timers of a row back in LISTEN: all stopped. -/
theorem listenRow_timers (X : conn.Conn Bf Rn) (rs : conn.ReopenState) :
    (listenRow X rs).timers.retransmit = seq.FAR ∧ (listenRow X rs).timers.persist = seq.FAR ∧
    (listenRow X rs).timers.time_wait = seq.FAR ∧ (listenRow X rs).timers.ack = seq.FAR ∧
    (listenRow X rs).timers.idle = seq.FAR ∧ (listenRow X rs).timers.wake = seq.FAR := by
  simp only [listenRow]; rewrite [conn.Timers.NONE_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The slot facts of the row back in LISTEN.** -/
theorem slotInv_listenRow_with_mask {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk clk' : U64} {ro ao ro' ao' : Bool} {i : Usize} {row X : conn.Conn Bf Rn}
    {rs : conn.ReopenState} {d : Inc Msg} (mask : U8)
    (h0 : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hst : row.state = .SynReceived)
    (hrs : rs.from_tw = false)
    (hgen : X.generation = row.generation)
    (hreset : X.reset = row.reset)
    (hclose : X.reports.close = row.reports.close)
    (hrecv : X.recv = row.recv) (hsend : X.send = row.send)
    (hrecvBuf : X.recv_buffer = row.recv_buffer) (hsendBuf : X.send_buffer = row.send_buffer)
    (hearly : X.early = row.early) (hsacked : X.sacked = row.sacked)
    (hretrans : X.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (hackd : X.ack_delay_ms = row.ack_delay_ms)
    (hka : X.keep_alive_ms = row.keep_alive_ms) (hut : X.user_timeout_ms = row.user_timeout_ms)
    (hidle : X.idle = row.idle) (hrtt : X.rtt_config = row.rtt_config)
    (hnext_rtt : X.next_rtt_config = row.next_rtt_config)
    (hnow : X.now.val ≤ clk'.val)
    (hro : ro' = false → X.reports.pending = false)
    (hao : ao' = false → X.retrans.negative_advice_owed = false)
    (hcold : ColdMaskSound { listenRow X rs with incarnation.cold_mask := mask })
    (hlast : (cs' (slotRecordId i row)).getLast? = some d)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i row) { listenRow X rs with incarnation.cold_mask := mask } d)
    (hka_intvl : X.settings.keep_alive_intvl_ms = row.settings.keep_alive_intvl_ms := by rfl)
    (hka_probes : X.settings.keep_alive_probes = row.settings.keep_alive_probes := by rfl)
    (hinitial : X.send_cold.iw_sent = row.send_cold.iw_sent := by rfl) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk' ro' ao' i { listenRow X rs with incarnation.cold_mask := mask } := by
  let listener := { listenRow X rs with incarnation.cold_mask := mask }
  change SlotInv laws config key cookieKey deviceMtu cs' l' clk' ro' ao' i listener
  change ColdMaskSound listener at hcold
  change RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i row) listener d at hm
  have hid : slotRecordId i listener = slotRecordId i row := by
    unfold slotRecordId
    rw [show listener.generation = row.generation from hgen]
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hlive : row.state ≠ .Closed := by rw [hst]; exact fun h => by cases h
  have hnft : ¬ HasFourTuple listener.state := id
  have hstL : listener.state = .Listen := rfl
  obtain ⟨htr, htp, httw, _, hti, htw⟩ := listenRow_timers X rs
  have w := h0.slot_wf
  have hwfF := w.connected hft
  have hedge : row.recv.edge.val - row.recv.next.val ≤ 1073741824 := hwfF.window_limit
  obtain ⟨_, _, _, hgen0⟩ := hwfF.matched
  have hact : ∀ inc, ActiveAt deviceMtu laws cs' l' i listener inc → inc = d := by
    intro inc ha
    have h2 := ha.2.1
    rw [hid, hlast] at h2
    exact (Option.some.inj h2).symm
  have hproto : d.proto = [] := (hm.listen_sync hstL).2.2.1
  have hreset' : listener.reset = conn.Reset.None := by
    show X.reset = conn.Reset.None
    rw [hreset]; exact h0.live_no_reset hlive
  refine
    { row_now_le := hnow
      row_ecn_hold_clock := fun four => (hnft four).elim
      row_fresh_isn := FreshIsnClock.of_state_eq hstL ⟨nofun, nofun⟩
      reports_owed_sound := hro
      advice_owed_sound := hao
      cold_mask_sound := hcold
      live_no_reset := fun _ => hreset'
      live_no_close_report := fun _ => by
        show X.reports.close = conn.CloseReport.None
        rw [hclose]; exact h0.live_no_close_report hlive
      est_fin_none := fun established => by cases established
      est_recv_fin := fun established => by cases established
      closed_fin_none := fun closed => by cases closed
      iss_lt := by
        show X.send.iss.val < _
        rw [hsend]; exact h0.iss_lt
      rx_shift_eq := by
        show tcpShiftFor ((bufLaw laws).view X.recv_buffer.storage).length = _
        rw [hrecvBuf]; exact h0.rx_shift_eq
      retrans_limits_wf := by
        show X.retrans.r2_syn_ms = _
        rw [hretrans]; exact h0.retrans_limits_wf
      next_rtt_default := by
        show X.next_rtt_config = _
        rw [hnext_rtt]; exact h0.next_rtt_default
      syn_una_iss_sync := fun h => absurd h hnft
      ts_offset_sync := fun h => absurd h hnft
      receive_shift_sync := fun h => absurd h hnft
      pre_sync_clean := ⟨(fun h => by cases h), fun _ => ⟨rfl, rfl, rfl, by
          show X.recv.edge.val - X.recv.next.val ≤ 1073741824
          rw [hrecv]; exact hedge⟩, (fun h => by cases h)⟩
      send_max_le_buf := fun h => absurd h hnft
      slot_wf := ?_
      reopen_saved_sync := fun _ _ h => by
        exact False.elim (Bool.noConfusion (hrs.symm.trans h))
      rto_floor := fun _ _ h => absurd htr h
      persist_floor := fun _ _ h => absurd htp h
      persist_at_una := fun _ _ h => absurd htp h
      time_wait_exact := fun _ _ h => by cases h
      time_wait_only := fun _ => ⟨httw, rfl⟩
      user_timeout_valid := fun h => absurd rfl h
      idle_positive_and_eligible := fun h => absurd hti h
      idle_deadlines_exact := ⟨by simp [listener, listenRow, conn.Timers.NONE_eq], fun _ => rfl,
        fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [keepAliveDeadline, listener, listenRow], by simp [userTimeoutDeadline, listener, listenRow]⟩,
        KaOwedDue.of_no rfl⟩
      rtt_min_floor := by
        show 1000 ≤ X.rtt_config.minimum.val ∧ X.rtt_config = _
        rw [hrtt]; exact h0.rtt_min_floor
      timers_wake_eq := by simp [listener, listenRow, conn.Timers.NONE_eq]
      owed_conn_replies := fun inc ha h => by
        obtain rfl := hact inc ha
        rw [hproto] at h
        exact absurd rfl h
      active_open_syn_due := fun _ _ h => by cases h
      ack_deadline_armed := fun inc idx rx ha hidx => by
        obtain rfl := hact inc ha
        rw [hproto] at hidx
        simp at hidx
      unacked_rto_armed := fun inc t0 ha h => by
        obtain rfl := hact inc ha
        rw [hproto] at h
        simp [earliestOutstanding, sndState, withPrefix, withPrefixAux, SndState.init] at h
      unacked_retransmit_armed := fun _ _ _ => Or.inr (Or.inr rfl)
      zwp_armed := fun inc b ha h => by
        obtain rfl := hact inc ha
        rw [hproto] at h
        simp [peerAckWindow, sndState, withPrefix, withPrefixAux, SndState.init] at h
      window_waits := fun _ ha => .of_opening ha.2.2 (.inl hstL)
      fin_queued_progress := fun _ _ h => by cases h
      fin_queued_ready := fun _ _ h => by cases h
      text_kept := fun _ _ => .of_empty rfl
      resend_kept := fun inc ha => .of_listen hstL htr
        (TcpLayerLetGo.answered_of_idle (by obtain rfl := hact inc ha; rw [hproto]; rfl))
      unsent_progress := fun _ _ h => absurd h hnft
      pending_reset_tracked := fun h => absurd hreset' h
      pending_report_pullable := fun inc ha h => by
        obtain rfl := hact inc ha
        exact absurd hm.no_pending_obl h }
  refine
    { recv_ring := ?_, send_ring := ?_, recv_storage := ?_, send_storage := ?_,
      early_rows := ?_, sacked_rows := ?_, sack_board := ?_,
      early_runs := TcpLayerSackInv.runs_clear_inv (runsLaw laws) X.early _ _ _ rfl,
      ack_delay_le := ?_, challenge_le := ?_, keep_alive_ms_ok := ?_, user_timeout_ms_ok := ?_,
      keep_alive_intvl_ms_ok := ?_, keep_alive_probes_ok := ?_,
      idle_off_iff := ?_
      closed := fun h => by cases h
      listener := fun _ => ⟨htw, d, by rw [hid]; exact hlast, by rw [hid]; exact hm,
        by rw [show listener.generation = row.generation from hgen]; exact hgen0⟩
      connected := fun h => absurd h hnft
      flight := FlightSlotWf.of_cleared (runsLaw laws) X.flight _ _ _ _
      initial_none := w.initial_none.of_frame (congrArg (·.iss) hsend) hinitial
        (congrArg (·.max.val) hsend).ge }
  · show RingWf (bufLaw laws) { X.recv_buffer with start := 0#usize, len := 0#usize }
    rw [hrecvBuf]; exact ringWf_clear _ _ w.recv_ring
  · show RingWf (bufLaw laws) { X.send_buffer with start := 0#usize, len := 0#usize }
    rw [hsendBuf]; exact ringWf_clear _ _ w.send_ring
  · show ((bufLaw laws).view X.recv_buffer.storage).length = config.receive_bytes.val
    rw [hrecvBuf]; exact w.recv_storage
  · show ((bufLaw laws).view X.send_buffer.storage).length = config.send_bytes.val
    rw [hsendBuf]; exact w.send_storage
  · show config.early_runs.val ≤ ((runsLaw laws).view X.early.rows).length
    rw [hearly]; exact w.early_rows
  · show config.runs.val ≤ ((runsLaw laws).view X.sacked.rows).length
    rw [hsacked]; exact w.sacked_rows
  · show TcpLayerSackInv.RunsInv (runsLaw laws) X.sacked (X.send.una.val + 1) X.send.max.val
    rw [hsacked, hsend]; exact w.sack_board
  · show X.ack_delay_ms.val ≤ 200
    rw [hackd]; exact w.ack_delay_le
  · exact Nat.zero_le _
  · show X.keep_alive_ms = seq.FAR ∨ (1 ≤ X.keep_alive_ms.val ∧ X.keep_alive_ms.val ≤ seq.FAR.val / 4)
    rw [hka]; exact w.keep_alive_ms_ok
  · show X.user_timeout_ms = seq.FAR ∨
      (1 ≤ X.user_timeout_ms.val ∧ X.user_timeout_ms.val ≤ seq.FAR.val / 4)
    rw [hut]; exact w.user_timeout_ms_ok
  · show 1 ≤ X.settings.keep_alive_intvl_ms.val ∧ X.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4
    rw [hka_intvl]; exact w.keep_alive_intvl_ms_ok
  · show 2 ≤ X.settings.keep_alive_probes.val ∧ X.settings.keep_alive_probes.val ≤ 127
    rw [hka_probes]; exact w.keep_alive_probes_ok
  · show X.idle = conn.Idle.Off ↔ (X.keep_alive_ms = seq.FAR ∧ X.user_timeout_ms = seq.FAR)
    rw [hidle, hka, hut]; exact w.idle_off_iff

theorem slotInv_listenRow {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk clk' : U64} {ro ao ro' ao' : Bool} {i : Usize} {row X : conn.Conn Bf Rn}
    {rs : conn.ReopenState} {d : Inc Msg}
    (h0 : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hst : row.state = .SynReceived)
    (hrs : rs.from_tw = false)
    (hgen : X.generation = row.generation)
    (hreset : X.reset = row.reset)
    (hclose : X.reports.close = row.reports.close)
    (hrecv : X.recv = row.recv) (hsend : X.send = row.send)
    (hrecvBuf : X.recv_buffer = row.recv_buffer) (hsendBuf : X.send_buffer = row.send_buffer)
    (hearly : X.early = row.early) (hsacked : X.sacked = row.sacked)
    (hretrans : X.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (hackd : X.ack_delay_ms = row.ack_delay_ms)
    (hka : X.keep_alive_ms = row.keep_alive_ms) (hut : X.user_timeout_ms = row.user_timeout_ms)
    (hidle : X.idle = row.idle) (hrtt : X.rtt_config = row.rtt_config)
    (hnext_rtt : X.next_rtt_config = row.next_rtt_config)
    (hnow : X.now.val ≤ clk'.val)
    (hro : ro' = false → X.reports.pending = false)
    (hao : ao' = false → X.retrans.negative_advice_owed = false)
    (hcold : ColdMaskSound (listenRow X rs))
    (hlast : (cs' (slotRecordId i row)).getLast? = some d)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i row) (listenRow X rs) d)
    (hka_intvl : X.settings.keep_alive_intvl_ms = row.settings.keep_alive_intvl_ms := by rfl)
    (hka_probes : X.settings.keep_alive_probes = row.settings.keep_alive_probes := by rfl)
    (hinitial : X.send_cold.iw_sent = row.send_cold.iw_sent := by rfl) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk' ro' ao' i (listenRow X rs) := by
  have same : ({ listenRow X rs with incarnation.cold_mask := (listenRow X rs).cold_mask } :
      conn.Conn Bf Rn) = listenRow X rs := by
    generalize listenRow X rs = row'
    cases row'
    rfl
  have updated := slotInv_listenRow_with_mask (listenRow X rs).cold_mask h0 hst hrs hgen hreset hclose
    hrecv hsend hrecvBuf hsendBuf hearly hsacked hretrans hackd hka hut hidle hrtt hnext_rtt hnow hro hao
    (same.symm ▸ hcold) hlast (same.symm ▸ hm) hka_intvl hka_probes hinitial
  rwa [same] at updated


end

end TcpLayerTopTimersTickReturnListenSlot
