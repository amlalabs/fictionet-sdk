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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCloseSlot`): the slot facts of a closed row

A tick that closes a live row (`close_row`, after clearing the buffers or not)
leaves a CLOSED row whose slot facts (`SlotInv`) speak of the row alone: every
clause about the row's record is guarded by a live state. `slotInv_closed` builds
them from the slot facts of the live row before the tick and the fields the close
sets; `coldMaskSound_closed` carries the cold-mask summary over `close_row`'s
clearing of the deferral bit.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Closing a row clears the deferred and initial-window bits and keeps the transmit bit. -/
theorem cold_tx_of_cleared (c : U8) :
    ((c &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (c.val &&& conn.COLD_TX.val) := by
  have mask : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val &&& conn.COLD_TX.val =
      conn.COLD_TX.val := by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_TX_eq]; decide
  rw [UScalar.val_and, Nat.and_assoc, mask]

/-- Closing a row keeps the receive bit. -/
theorem cold_rx_of_cleared (c : U8) :
    ((c &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (c.val &&& conn.COLD_RX.val) := by
  have mask : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val &&& conn.COLD_RX.val =
      conn.COLD_RX.val := by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_RX_eq]; decide
  rw [UScalar.val_and, Nat.and_assoc, mask]

/-- The fields of `Timers.NONE`: every timer at `FAR`. -/
theorem timers_none :
    conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
    conn.Timers.NONE.time_wait = seq.FAR ∧ conn.Timers.NONE.ack = seq.FAR ∧
    conn.Timers.NONE.idle = seq.FAR ∧ conn.Timers.NONE.wake = seq.FAR := by
  rewrite [conn.Timers.NONE_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The cold-mask summary after `close_row` clears the deferred and initial-window bits: each cold
condition of the closed row is covered by the same bit of the mask before. -/
theorem coldMaskSound_closed {Bf Rn : Type} {row0 row1 : conn.Conn Bf Rn}
    (hmask : row1.cold_mask = row0.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    (htx : coldTx row1 = true → (row0.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (hrx : coldRx row1 = true → (row0.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) :
    ColdMaskSound row1 :=
  ⟨fun h => by rw [hmask, cold_tx_of_cleared]; exact htx h,
   fun h => by rw [hmask, cold_rx_of_cleared]; exact hrx h⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-- The slot facts of a CLOSED row `row1` made from the live row `row0`. -/
theorem slotInv_closed_of_challenge_count {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk : U64} {ro ao ro' ao' : Bool} {i : Usize} {row0 row1 : conn.Conn Bf Rn}
    (h0 : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row0)
    (oldWindow : row0.recv.edge.val - row0.recv.next.val ≤ 1073741824)
    (hst : row1.state = .Closed)
    (hnow : row1.now.val ≤ clk.val)
    (hro : ro' = false → row1.reports.pending = false)
    (hao : ao' = false → row1.retrans.negative_advice_owed = false)
    (hcold : ColdMaskSound row1)
    (hrecv_st : row1.recv_buffer.storage = row0.recv_buffer.storage)
    (hsend_st : row1.send_buffer.storage = row0.send_buffer.storage)
    (hearly_rows : row1.early.rows = row0.early.rows)
    (hsacked_rows : row1.sacked.rows = row0.sacked.rows)
    (hrecv_wf : RingSized row1.recv_buffer)
    (hsend_wf : RingSized row1.send_buffer)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row1)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) row1.early row1.recv.next.val
      (min row1.recv.edge.val
        (row1.recv.next.val +
          (row1.recv_buffer.size.val - row1.recv_buffer.len.val))))
    (hedge : row1.recv.edge = row0.recv.edge)
    (hnext : row1.recv.next = row0.recv.next)
    (hack_delay : row1.ack_delay_ms = row0.ack_delay_ms)
    (challenge : row1.challenge.count.val ≤ row1.settings.challenge_limit.val)
    (hka_ms : row1.keep_alive_ms = row0.keep_alive_ms)
    (hut_ms : row1.user_timeout_ms = row0.user_timeout_ms)
    (hidle : row1.idle = row0.idle)
    (hr2s : row1.retrans.r2_syn_ms = row0.retrans.r2_syn_ms)
    (hrtt_cfg : row1.rtt_config = row0.rtt_config)
    (hnext_rtt : row1.next_rtt_config = row0.next_rtt_config)
    (howes : row1.owes =
      match row1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
    (htimers : row1.timers = conn.Timers.NONE)
    (hdef : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (htwf : row1.incarnation.tw_at_far = false)
    (hka_at : row1.keep_alive_at = seq.FAR)
    (hut_at : row1.user_timeout_at = seq.FAR)
    (hkao : row1.keep_alive_owed = conn.KeepAlive.No)
    (hka_intvl : row1.settings.keep_alive_intvl_ms = row0.settings.keep_alive_intvl_ms := by first | rfl | assumption)
    (hka_probes : row1.settings.keep_alive_probes = row0.settings.keep_alive_probes := by first | rfl | assumption)
    (hflight : row1.flight = TcpEffect.flightCleared row0.flight := by first | rfl | assumption)
    (hfin_none : row1.send.fin = conn.Fin.None := by first | rfl | assumption)
    (hiss_kept : row1.send.iss = row0.send.iss := by first | rfl | assumption)
    (hinitial : InitialNone row1.send.iss row1.send.max row1.send_cold.iw_sent := by
      first | initial_kept | assumption)
    (hhandoff : row1.retrans.first_handoff = .None := by first | rfl | assumption)
    (hempty : row1.send_buffer.len = 0#usize := by first | rfl | assumption)
    (recv_size : row1.recv_buffer.size = row0.recv_buffer.size := by first | rfl | assumption)
    (send_size : row1.send_buffer.size = row0.send_buffer.size := by first | rfl | assumption)
    (orphaned : row0.orphaned = true → row1.orphaned = true := by first | exact id | assumption) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' i row1 := by
  obtain ⟨hN1, hN2, hN3, hN4, hN5, hN6⟩ := timers_none
  have hnot4 : ¬ HasFourTuple row1.state := by rw [hst]; simp [HasFourTuple]
  have hnotL : row1.state ≠ .Listen := by rw [hst]; exact fun h => by cases h
  have hnotA : ∀ {inc : Inc Msg}, ¬ ActiveAt deviceMtu laws cs' l' i row1 inc := fun ha => ha.1 hst
  have hrl := h0.slot_wf.recv_storage
  have hsl := h0.slot_wf.send_storage
  have hackd := h0.slot_wf.ack_delay_le
  have hka0 := h0.slot_wf.keep_alive_ms_ok
  have hut0 := h0.slot_wf.user_timeout_ms_ok
  have hidle0 := h0.slot_wf.idle_off_iff
  exact
    { row_now_le := hnow
      row_ecn_hold_clock := EcnHoldClock.of_closed hst
      row_fresh_isn := FreshIsnClock.of_closed hst
      reports_owed_sound := hro
      advice_owed_sound := hao
      cold_mask_sound := hcold
      live_no_reset := fun h => absurd hst h
      live_no_close_report := fun h => absurd hst h
      est_fin_none := fun established => by rw [hst] at established; cases established
      est_recv_fin := fun established => by rw [hst] at established; cases established
      closed_fin_none := fun _ => hfin_none
      iss_lt := by rw [hiss_kept]; exact h0.iss_lt
      rx_shift_eq := by rw [recv_size]; exact h0.rx_shift_eq
      retrans_limits_wf := by rw [hr2s]; exact h0.retrans_limits_wf
      next_rtt_default := by rw [hnext_rtt]; exact h0.next_rtt_default
      syn_una_iss_sync := fun h => absurd h hnot4
      ts_offset_sync := fun h => absurd h hnot4
      receive_shift_sync := fun h => absurd h hnot4
      pre_sync_clean := ⟨fun _ => by rw [hedge, hnext]; exact oldWindow,
        fun h => absurd h hnotL, fun h => by rw [hst] at h; cases h⟩
      send_max_le_buf := fun h => absurd h hnot4
      slot_wf := ⟨hrecv_wf, hsend_wf, by rw [recv_size]; exact hrl, by rw [send_size]; exact hsl,
        h0.slot_wf.stored.kept
          (by simp only [TcpLayerTopStart.placesOf, hrecv_st, hsend_st, hearly_rows, hsacked_rows])
          fun gone => ⟨orphaned gone.1, .inr hst⟩, hsack, hruns,
        by rw [hack_delay]; exact hackd, challenge,
        by rw [hka_ms]; exact hka0, by rw [hut_ms]; exact hut0,
        by rw [hka_intvl]; exact h0.slot_wf.keep_alive_intvl_ms_ok,
        by rw [hka_probes]; exact h0.slot_wf.keep_alive_probes_ok,
        by rw [hidle, hka_ms, hut_ms]; exact hidle0,
        fun _ => ⟨howes, by rw [htimers, hN6], hdef⟩,
        fun h => absurd h hnotL, fun h => absurd h hnot4,
        (FlightSlotWf.of_cleared _ _ _ _ _ _).of_eq hflight, hinitial, fun _ => ⟨hempty, hhandoff⟩,
        fun put => absurd (hhandoff.symm.trans put) nofun⟩
      reopen_saved_sync := fun _ ha => absurd ha hnotA
      rto_floor := fun _ ha => absurd ha hnotA
      persist_floor := fun _ ha => absurd ha hnotA
      persist_at_una := fun _ ha => absurd ha hnotA
      time_wait_exact := fun _ ha => absurd ha hnotA
      time_wait_only := fun _ => ⟨by rw [htimers, hN3], htwf⟩
      user_timeout_valid := fun h => absurd hut_at h
      idle_positive_and_eligible := fun h => absurd (by rw [htimers, hN5]) h
      idle_deadlines_exact := by
        refine ⟨by rw [htimers, hN5, hka_at, hut_at]; simp, fun _ => hkao,
          fun _ => ⟨hka_at, hut_at, hkao⟩, fun _ => ⟨?_, ?_⟩, KaOwedDue.of_no hkao⟩
        · rw [hka_at]; unfold keepAliveDeadline; simp [hst]
        · rw [hut_at]; unfold userTimeoutDeadline; simp [hst]
      rtt_min_floor := by rw [hrtt_cfg]; exact h0.rtt_min_floor
      timers_wake_eq := by rw [htimers, hN1, hN2, hN3, hN4, hN5, hN6]; simp
      owed_conn_replies := fun _ ha => absurd ha hnotA
      active_open_syn_due := fun _ ha => absurd ha hnotA
      ack_deadline_armed := fun _ _ _ ha => absurd ha hnotA
      unacked_rto_armed := fun _ _ ha => absurd ha hnotA
      unacked_retransmit_armed := fun _ ha => absurd ha hnotA
      window_waits := fun _ ha => absurd ha hnotA
      fin_queued_progress := fun _ ha => absurd ha hnotA
      fin_queued_ready := fun _ ha => absurd ha hnotA
      text_kept := fun _ ha => absurd ha hnotA
      resend_kept := fun _ ha => absurd ha hnotA
      unsent_progress := fun _ ha => absurd ha hnotA
      pending_reset_tracked := fun h => by
        rw [howes]; revert h; cases row1.reset <;> simp
      pending_report_pullable := fun _ ha => absurd ha hnotA }


/-- Closing a row directly preserves its challenge accounting. -/
theorem slotInv_closed {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk : U64} {ro ao ro' ao' : Bool} {i : Usize} {row0 row1 : conn.Conn Bf Rn}
    (h0 : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row0)
    (hft : HasFourTuple row0.state)
    (hst : row1.state = .Closed)
    (hnow : row1.now.val ≤ clk.val)
    (hro : ro' = false → row1.reports.pending = false)
    (hao : ao' = false → row1.retrans.negative_advice_owed = false)
    (hcold : ColdMaskSound row1)
    (hrecv_st : row1.recv_buffer.storage = row0.recv_buffer.storage)
    (hsend_st : row1.send_buffer.storage = row0.send_buffer.storage)
    (hearly_rows : row1.early.rows = row0.early.rows)
    (hsacked_rows : row1.sacked.rows = row0.sacked.rows)
    (hrecv_wf : RingSized row1.recv_buffer)
    (hsend_wf : RingSized row1.send_buffer)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row1)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) row1.early row1.recv.next.val
      (min row1.recv.edge.val
        (row1.recv.next.val +
          (row1.recv_buffer.size.val - row1.recv_buffer.len.val))))
    (hedge : row1.recv.edge = row0.recv.edge)
    (hnext : row1.recv.next = row0.recv.next)
    (hack_delay : row1.ack_delay_ms = row0.ack_delay_ms)
    (hchal : row1.challenge = row0.challenge)
    (hchal_limit : row1.settings.challenge_limit = row0.settings.challenge_limit)
    (hka_ms : row1.keep_alive_ms = row0.keep_alive_ms)
    (hut_ms : row1.user_timeout_ms = row0.user_timeout_ms)
    (hidle : row1.idle = row0.idle)
    (hr2s : row1.retrans.r2_syn_ms = row0.retrans.r2_syn_ms)
    (hrtt_cfg : row1.rtt_config = row0.rtt_config)
    (hnext_rtt : row1.next_rtt_config = row0.next_rtt_config)
    (howes : row1.owes =
      match row1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
    (htimers : row1.timers = conn.Timers.NONE)
    (hdef : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (htwf : row1.incarnation.tw_at_far = false)
    (hka_at : row1.keep_alive_at = seq.FAR)
    (hut_at : row1.user_timeout_at = seq.FAR)
    (hkao : row1.keep_alive_owed = conn.KeepAlive.No)
    (hka_intvl : row1.settings.keep_alive_intvl_ms = row0.settings.keep_alive_intvl_ms := by first | rfl | assumption)
    (hka_probes : row1.settings.keep_alive_probes = row0.settings.keep_alive_probes := by first | rfl | assumption)
    (hflight : row1.flight = TcpEffect.flightCleared row0.flight := by first | rfl | assumption)
    (hfin_none : row1.send.fin = conn.Fin.None := by first | rfl | assumption)
    (hiss_kept : row1.send.iss = row0.send.iss := by first | rfl | assumption)
    (hinitial : InitialNone row1.send.iss row1.send.max row1.send_cold.iw_sent := by
      first | initial_kept | assumption)
    (hhandoff : row1.retrans.first_handoff = .None := by first | rfl | assumption)
    (hempty : row1.send_buffer.len = 0#usize := by first | rfl | assumption)
    (recv_size : row1.recv_buffer.size = row0.recv_buffer.size := by first | rfl | assumption)
    (send_size : row1.send_buffer.size = row0.send_buffer.size := by first | rfl | assumption)
    (orphaned : row0.orphaned = true → row1.orphaned = true := by first | exact id | assumption) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' i row1 := by
  apply slotInv_closed_of_challenge_count (hfin_none := hfin_none) (hiss_kept := hiss_kept) (hinitial := hinitial) (hhandoff := hhandoff)
    (hempty := hempty) (recv_size := recv_size) (send_size := send_size) (orphaned := orphaned)
    h0 (h0.slot_wf.connected hft).window_limit hst hnow hro hao hcold hrecv_st hsend_st
    hearly_rows hsacked_rows hrecv_wf hsend_wf hsack hruns hedge hnext hack_delay ?_
    hka_ms hut_ms hidle hr2s hrtt_cfg hnext_rtt howes htimers hdef htwf hka_at hut_at hkao hka_intvl hka_probes
  rw [hchal, hchal_limit]
  exact h0.slot_wf.challenge_le

end

end TcpLayerTopTimersTickCloseSlot
