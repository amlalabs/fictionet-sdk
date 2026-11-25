import TcpLayerTopTimersTickCalmTail

/-! # Phase 4 (`TcpLayerTopTimersTickEcnSlot`): the slot facts after an ECN timer-hold release

The retransmission timer is reached on a row with nothing outstanding and an ECN
timer hold (`ecn.timer_hold = true`): `Conn::tick` (`layers/tcp/src/output.rs`) sets
`timers.retransmit := FAR` and `ecn.timer_hold := false` and refreshes the cold mask.

* `rmi_ecn_release_tw`: in TIME-WAIT the hold is tied to nothing in the log
  (`RowMatchesInc.ecn_sync` speaks of the hold outside TIME-WAIT only), so the released
  row matches the same incarnation.
* `slotInv_ecn_release`: the slot facts of the released row (with `timers.wake`
  settled again) against a reading `cs'` of the log `l ++ es` that replaces the last
  log `inc` of the row's record by `inc'`, given that the released row matches `inc'`
  and `inc'` keeps the agreement, protocol log, pair and start of `inc` and owes
  nothing. With `es = []` and `inc' = inc` it is the release that logs nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEcnSlot

/-- In TIME-WAIT, releasing the ECN timer hold keeps `RowMatchesInc` with the same
incarnation. -/
theorem rmi_ecn_release_tw {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (htw : row.state = .TimeWait) :
    RowMatchesInc lwB lwE l nm
      { row with
        cold_mask := mask,
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } } inc := by
  refine
    { in_names := hrm.in_names
      not_ended := hrm.not_ended
      not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort
      no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst
      no_pending_obl := hrm.no_pending_obl
      sent_le_now := hrm.sent_le_now
      pair_eq := hrm.pair_eq
      phase_eq := hrm.phase_eq
      listening_eq := hrm.listening_eq
      listen_sync := hrm.listen_sync
      syn_sent_syns := hrm.syn_sent_syns
      syn_recv_passive := hrm.syn_recv_passive
      syn_recv_reopened := hrm.syn_recv_reopened
      syn_recv_not_resumed := hrm.syn_recv_not_resumed
      syn_recv_listen_carried := hrm.syn_recv_listen_carried
      agreed_scaling_sync := hrm.agreed_scaling_sync
      live_sync := hrm.live_sync
      state_sync := hrm.state_sync
      fin_called_iff := hrm.fin_called_iff
      fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := hrm.fin_sent_iff
      snd_sync := hrm.snd_sync
      unsent_syn_no_syns := hrm.unsent_syn_no_syns
      rcv_sync := hrm.rcv_sync
      rx_ack_window_sync := hrm.rx_ack_window_sync
      rx_urgent_sync := hrm.rx_urgent_sync
      agreed_sync := hrm.agreed_sync
      our_syns_ws := hrm.our_syns_ws
      ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      ecn_sync := ?_
      owed_sync := hrm.owed_sync
      receive_mss_ok := hrm.receive_mss_ok
      path_room := hrm.path_room
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := hrm.syn_ack_peer_sync
      ecn_setup_syn_ack := hrm.ecn_setup_syn_ack
      urgent_sync := hrm.urgent_sync
      alive_sync := hrm.alive_sync
      ack_allowance_sync := hrm.ack_allowance_sync
      ack_timer_unacked := hrm.ack_timer_unacked
      syn_probe_unanswered := hrm.syn_probe_unanswered
      tw_una_max := hrm.tw_una_max
      retrans_sync := hrm.retrans_sync
      rto_sync := hrm.rto_sync
      retrans_timer_ge_lastSend := fun _ hne => absurd rfl hne
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  intro hft
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, _, _⟩ := hrm.ecn_sync hft
  exact ⟨e1, e2, e3, e4, e5, e6, e7, fun hntw => absurd htw hntw, fun hntw => absurd htw hntw⟩

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rrd_of_bit {r r' : conn.Conn Bf Rn} (ho : r'.owes = r.owes)
    (hb : (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    RowReadyOrDeferred r → RowReadyOrDeferred r' := fun hr =>
  hr.elim (fun h => Or.inl (ho.trans h)) (fun h => Or.inr (fun h0 => h (hb.symm.trans h0)))

/-- **The slot facts after an ECN timer-hold release.** `row` (slot `i`, four-tuple,
nothing outstanding) has its retransmission timer stopped, its hold cleared and its
cold mask refreshed (`r`), and `timers.wake` settled again to `w`. The reading `cs'`
of the grown log `l ++ es` replaces the record's last log `inc` by `inc'`, which keeps
the agreement, protocol log, pair and start of `inc`, owes nothing, and is matched by
the released row. -/
theorem slotInv_ecn_release
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row r : conn.Conn Bf Rn} {w : U64}
    {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (h : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hmax : row.send.una = row.send.max)
    (hr : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } } = ok r)
    (hw : w.val = min r.timers.retransmit.val
      (min r.timers.ack.val (min r.timers.time_wait.val
        (min r.timers.persist.val r.timers.idle.val))))
    (hcs : cs (slotRecordId i row) = pre ++ [inc])
    (hcs' : cs' (slotRecordId i row) = pre ++ [inc'])
    (hag : inc'.agreed = inc.agreed) (hpr : inc'.proto = inc.proto)
    (hpair : inc'.pair = inc.pair) (hstart : inc'.start = inc.start)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened)
    (hrm' : ∀ mask : U8,
      r = { row with
        cold_mask := mask,
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } } →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row)
        { r with timers := { r.timers with wake := w } } inc') :
    SlotInv laws config key cs' (l ++ es) clk ro ao i { r with timers := { r.timers with wake := w } } ∧
    r = { row with
      cold_mask := r.cold_mask,
      timers := { row.timers with retransmit := seq.FAR },
      ecn := { row.ecn with timer_hold := false } } ∧
    (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { row with
      timers := { row.timers with retransmit := seq.FAR },
      ecn := { row.ecn with timer_hold := false } }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hm).2
  rw [hm] at hr
  obtain rfl := ok_inj hr
  have hrm := hrm' mask rfl
  refine ⟨?_, rfl, hbit⟩
  set row' : conn.Conn Bf Rn :=
    { row with
      cold_mask := mask,
      timers := { row.timers with retransmit := seq.FAR, wake := w },
      ecn := { row.ecn with timer_hold := false } } with hrow'
  have hbit' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hbit
  have hsound' : ColdMaskSound row' := hsound
  have hw' : w.val = min seq.FAR.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val))) := hw
  have hrm2 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row' inc' :=
    hrm
  show SlotInv laws config key cs' (l ++ es) clk ro ao i row'
  have hrd := rrd_of_bit (r := row) (r' := row') rfl hbit'
  have hid : slotRecordId i row' = slotRecordId i row := rfl
  have hne : row.state ≠ .Closed := ne_closed_of_ft hft
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hact0 : ActiveAt laws cs l i row inc := ⟨hne, hlast, rmi_last_of_slot h hne hlast⟩
  -- every incarnation the released row is active at is `inc'`
  have hlast' : (pre ++ [inc']).getLast? = some inc' := by simp
  have hinc : ∀ inc0, ActiveAt laws cs' (l ++ es) i row' inc0 → inc0 = inc' := by
    rintro inc0 ⟨_, hl0, _⟩
    rw [hid, hcs', hlast'] at hl0
    exact (Option.some.inj hl0).symm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfr⟩ := h.slot_wf
  have hnlt : ¬ row.send.una.val < row.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
  have hnlt2 : ¬ row.send.una.val < row.send.next.val := by
    obtain ⟨_, _, _, a4, _⟩ := hfr hft
    rw [hmax]; omega
  have hgen : row.generation.val > 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, c⟩ := hfr hft
    exact c
  exact
    { row_now_le := h.row_now_le
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hsound'
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        fun hc => absurd hc (ne_closed_of_ft hft), fun hl => absurd hl (ne_listen_of_ft hft),
        fun hf => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, _⟩ := hfr hf
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc',
            by rw [hid, hcs', hlast'], hrm2, hgen⟩⟩
      reopen_saved_sync := fun inc0 ha htw => by
        obtain rfl := hinc inc0 ha
        obtain ⟨b1, b2, b3, pre0, prev, hc, hb⟩ := h.reopen_saved_sync inc hact0 htw
        have hpre : pre = pre0 ++ [prev] := by
          have e : pre ++ [inc] = (pre0 ++ [prev]) ++ [inc] := by rw [← hcs, hc]; simp
          exact List.append_inj_left' e rfl
        refine ⟨b1, b2, hstart.trans b3, pre0, prev, by rw [hid, hcs', hpre]; simp, ?_⟩
        unfold ReopenBody at hb ⊢
        rw [hpair]
        exact hb
      rto_floor := fun _ _ hne => (hne rfl).elim
      persist_floor := fun _ _ => h.persist_floor inc hact0
      persist_at_una := fun _ _ => h.persist_at_una inc hact0
      time_wait_exact := fun inc0 ha => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr]
        exact h.time_wait_exact inc hact0
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hw'
      owed_conn_replies := fun inc0 ha hne0 => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr] at hne0
        exact hrd (h.owed_conn_replies inc hact0 hne0)
      active_open_syn_due := fun _ _ hs hn => hrd (h.active_open_syn_due inc hact0 hs hn)
      ack_deadline_armed := fun inc0 idx rx ha hrx hn hno => by
        obtain rfl := hinc inc0 ha
        rw [hpr] at hrx hno
        rw [hag, hpr] at hn
        rw [hag] at hno
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx hact0 hrx hn hno
        refine ⟨n1, n2, n3, ?_⟩
        rcases hd with hd | ⟨x, y, z⟩ | hd
        · exact Or.inl hd
        · refine Or.inr (Or.inl ⟨x, fun h0 => y (hbit'.symm.trans h0), ?_⟩)
          rcases z with z | z
          · exact Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right z)
          · exact Or.inr z
        · exact Or.inr (Or.inr hd)
      unacked_rto_armed := fun inc0 t0 ha ht0 => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr] at ht0
        exact absurd (h.unacked_rto_armed inc t0 hact0 ht0).1 hnlt
      zwp_armed := fun inc0 b ha hp hpos => by
        obtain rfl := hinc inc0 ha
        rw [hag, hpr] at hp
        obtain ⟨z1, _⟩ := h.zwp_armed inc b hact0 hp hpos
        exact ⟨fun he => (z1 he).imp_left hrd, fun hlt => absurd hlt hnlt2⟩
      fin_queued_progress := fun _ _ hq => (h.fin_queued_progress inc hact0 hq).imp_left hrd
      fin_queued_ready := fun _ _ hq hm hl => hrd (h.fin_queued_ready inc hact0 hq hm hl)
      unsent_progress := fun _ _ hf hs hp he =>
        (h.unsent_progress inc hact0 hf hs hp he).imp_left hrd
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc0 ha hnp => by
        obtain rfl := hinc inc0 ha
        exact absurd hno' hnp }

end

#print axioms rmi_ecn_release_tw
#print axioms slotInv_ecn_release

end TcpLayerTopTimersTickEcnSlot
