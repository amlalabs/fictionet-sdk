import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # The slot facts of a CLOSED row after a RECEIVE

A RECEIVE on a CLOSED row moves its clock and takes octets from its receive buffer.
`slotInv_closed_user` carries every slot fact: those of an open row hold of no CLOSED row,
and the others read nothing else that moves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpLayerTopDataUserClosed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- What a RECEIVE writes on a CLOSED row. -/
def closedRead (row : conn.Conn Bf Rn) (now : U64) (buffer : ring.Ring Bf)
    (cold : conn.RecvCold) (mask : U8) : conn.Conn Bf Rn :=
  { row with
    now := now
    recv_buffer := buffer
    incarnation := { row.incarnation with recv_cold := cold, cold_mask := mask } }

theorem slotInv_closed_user {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk clk' : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {buffer : ring.Ring Bf} {cold : conn.RecvCold} {mask : U8}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (closed : row.state = .Closed) (later : row.now.val ≤ now.val) (inClock : now.val ≤ clk'.val)
    (maskSound : ColdMaskSound (closedRead row now buffer cold mask))
    (deferred : mask.val &&& conn.COLD_DEFERRED.val =
      row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (storage : buffer.storage = row.recv_buffer.storage)
    (ring : RingWf (bufLaw laws) buffer)
    (runs : TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
      (min row.recv.edge.val
        (row.recv.next.val +
          (((bufLaw laws).view buffer.storage).length - buffer.len.val)))) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk' ro ao i
      (closedRead row now buffer cold mask) := by
  have is : (closedRead row now buffer cold mask).state = .Closed := closed
  have no4 : ¬ HasFourTuple (closedRead row now buffer cold mask).state := by rw [is]; exact id
  have notListen : (closedRead row now buffer cold mask).state ≠ .Listen := by
    rw [is]; exact fun h => by cases h
  have inactive : ∀ {inc : Inc Msg},
      ¬ ActiveAt deviceMtu laws cs' l' i (closedRead row now buffer cold mask) inc :=
    fun active => active.1 is
  exact
    { row_now_le := inClock
      row_ecn_hold_clock := EcnHoldClock.of_closed is
      row_fresh_isn := FreshIsnClock.of_closed is
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := maskSound
      live_no_reset := fun live => absurd is live
      live_no_close_report := fun live => absurd is live
      est_fin_none := fun state => by rw [is] at state; cases state
      est_recv_fin := fun state => by rw [is] at state; cases state
      closed_fin_none := fun _ => h.closed_fin_none closed
      iss_lt := h.iss_lt
      rx_shift_eq := by
        change tcpShiftFor ((bufLaw laws).view buffer.storage).length = _
        rw [storage]
        exact h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := fun four => absurd four no4
      ts_offset_sync := fun four => absurd four no4
      receive_shift_sync := fun four => absurd four no4
      pre_sync_clean := ⟨fun _ => h.pre_sync_clean.1 closed, fun state => absurd state notListen,
        fun state => by rw [is] at state; cases state⟩
      send_max_le_buf := fun four => absurd four no4
      slot_wf :=
        { recv_ring := ring
          send_ring := h.slot_wf.send_ring
          recv_storage := by
            rw [show (closedRead row now buffer cold mask).recv_buffer.storage =
              row.recv_buffer.storage from storage]
            exact h.slot_wf.recv_storage
          send_storage := h.slot_wf.send_storage
          early_rows := h.slot_wf.early_rows
          sacked_rows := h.slot_wf.sacked_rows
          sack_board := h.slot_wf.sack_board
          early_runs := runs
          ack_delay_le := h.slot_wf.ack_delay_le
          challenge_le := h.slot_wf.challenge_le
          keep_alive_ms_ok := h.slot_wf.keep_alive_ms_ok
          user_timeout_ms_ok := h.slot_wf.user_timeout_ms_ok
          keep_alive_intvl_ms_ok := h.slot_wf.keep_alive_intvl_ms_ok
          keep_alive_probes_ok := h.slot_wf.keep_alive_probes_ok
          idle_off_iff := h.slot_wf.idle_off_iff
          closed := fun _ =>
            ⟨(h.slot_wf.closed closed).1, (h.slot_wf.closed closed).2.1,
              deferred.trans (h.slot_wf.closed closed).2.2⟩
          listener := fun state => absurd state notListen
          connected := fun four => absurd four no4
          flight := h.slot_wf.flight
          listener_empty := fun state => absurd state notListen }
      reopen_saved_sync := fun _ active => absurd active inactive
      rto_floor := fun _ active => absurd active inactive
      persist_floor := fun _ active => absurd active inactive
      persist_at_una := fun _ active => absurd active inactive
      time_wait_exact := fun _ active => absurd active inactive
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := fun armed => by
        obtain ⟨eligible, at_, before, due⟩ := h.idle_positive_and_eligible armed
        exact ⟨eligible, at_, before.trans later, due⟩
      idle_deadlines_exact := by
        obtain ⟨d1, d2, d3, d4, d5⟩ := h.idle_deadlines_exact
        have none_ : ∀ r : conn.Conn Bf Rn, r.state = .Closed → userTimeoutDeadline r = seq.FAR.val :=
          fun r over => by simp [userTimeoutDeadline, over]
        have same := (none_ row closed).trans (none_ (closedRead row now buffer cold mask) is).symm
        exact ⟨d1, d2, d3, fun on => ⟨(d4 on).1, (d4 on).2.trans same⟩,
          KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl later (ready := fun _ eligible => by
            have eligible : TcpEffect.KeepAliveEligible row.state := eligible
            rw [closed] at eligible; rcases eligible with h | h | h <;> cases h)⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun _ active => absurd active inactive
      active_open_syn_due := fun _ active => absurd active inactive
      ack_deadline_armed := fun _ _ _ active => absurd active inactive
      unacked_rto_armed := fun _ _ active => absurd active inactive
      unacked_retransmit_armed := fun _ active => absurd active inactive
      zwp_armed := fun _ _ active => absurd active inactive
      window_waits := fun _ active => absurd active inactive
      fin_queued_progress := fun _ active => absurd active inactive
      fin_queued_ready := fun _ active => absurd active inactive
      text_kept := fun _ active => absurd active inactive
      resend_kept := fun _ active => absurd active inactive
      unsent_progress := fun _ active => absurd active inactive
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun _ active => absurd active inactive }

#print axioms slotInv_closed_user
end TcpLayerTopDataUserClosed
