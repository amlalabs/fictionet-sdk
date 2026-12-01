import TcpLayerTopFrame
import TcpLayerTopTimersTickCalmIdle
import TcpLayerTopTimersTickCalmMask

/-! # Phase 4 (`TcpLayerTopTimersTickCalmTail`): the end of a tick that logs nothing

After `idle_due`, `Conn::tick` either leaves the row alone (retransmission timer not
reached), releases an ECN timer hold (timer reached with `send.una = send.max`:
`timers.retransmit := FAR`, `ecn.timer_hold := false`, `refresh_cold_mask`), or runs
`retransmit_timeout`; then the tail fires the delayed-ACK timer (`ack_owed := true`,
`timers.ack := FAR`), stops a reached persist timer, and settles `timers.wake`.
* `rmi_tick_tail`, `rmi_wake_set`: `RowMatchesInc` across the tail and across a new
  `timers.wake`;
* `tick_ack_cases`, `ite_eq_cases`: the tail's two `if`s as disjunctions;
* `slotInv_ecn_hold_clear`: `SlotInv` across the ECN timer-hold release (with the
  wake settled again);
* `slotInv_tick_tail`: `SlotInv` across the tail.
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

namespace TcpLayerTopTimersTickCalmTail

/-- `RowMatchesInc` across the tick tail (`ack_owed`, `timers.ack`, `timers.persist`,
`timers.wake`). An ACK newly owed needs a positive count of segments not yet
acknowledged, outside SYN-SENT. -/
theorem rmi_tick_tail {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hack_mono : row.ack_owed = true → ack_owed' = true)
    (hack_new : ack_owed' = true → row.ack_owed = true ∨
      (HasFourTuple row.state → row.state ≠ .SynSent → 0 < row.recv.unacknowledged.val))
    (hack_t : ack_t' = seq.FAR ∨ ack_t' = row.timers.ack) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hrm [.ackOwed, .timersAck] ?_ ?_
  · intro part unchanged
    cases part <;> simp [TcpLayerTopFrame.Part.Same] <;> (first | rfl | exact False.elim (unchanged (by decide)))
  frame_rest
  case owed_sync =>
    intro hft r hr
    rcases hrm.owed_sync hft r hr with ⟨n, rfl, hao, hle⟩ | ⟨rfl, hao⟩ | ⟨rfl, hne⟩
    · exact Or.inl ⟨n, rfl, hack_mono hao, hle⟩
    · exact Or.inr (Or.inl ⟨rfl, hack_mono hao⟩)
    · exact Or.inr (Or.inr ⟨rfl, hne⟩)
  case ack_allowance_sync =>
    intro hft hns
    obtain ⟨hun, hzero, how⟩ := hrm.ack_allowance_sync hft hns
    refine ⟨hun, hzero, fun hao => ?_⟩
    rcases hack_new hao with hold | hpos
    · exact how hold
    · left
      have := hpos hft hns
      omega
  case ack_owed_read =>
    intro hft hns hao h0 hno
    rcases hack_new hao with hold | hpos
    · exact hrm.ack_owed_read hft hns hold h0 hno
    · have := hpos hft hns
      have hun := (hrm.ack_allowance_sync hft hns).1
      omega
  case ack_timer_unacked =>
    intro hft hns hne
    rcases hack_t with h | h
    · exact absurd h hne
    · exact hrm.ack_timer_unacked hft hns (h ▸ hne)

/-- `RowMatchesInc` does not read `timers.wake`. -/
theorem rmi_wake_set {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (w : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with incarnation.timers := { row.timers with wake := w } } inc :=
  rmi_tick_tail (ack_owed' := row.ack_owed) (ack_t' := row.timers.ack)
    (persist_t' := row.timers.persist) (wake_t' := w) hrm id Or.inl (Or.inr rfl)

/-- The delayed-ACK step of the tail as a disjunction. -/
theorem tick_ack_cases {Bf Rn : Type} {row : conn.Conn Bf Rn} {now : U64}
    {ack_owed' : Bool} {ack_t' : U64}
    (h : if row.timers.ack.val ≤ now.val ∧ row.timers.ack.val < seq.FAR.val
      then ack_owed' = true ∧ ack_t' = seq.FAR
      else ack_owed' = row.ack_owed ∧ ack_t' = row.timers.ack) :
    (row.timers.ack.val ≤ now.val ∧ row.timers.ack.val < seq.FAR.val ∧
      ack_owed' = true ∧ ack_t' = seq.FAR) ∨
    (ack_owed' = row.ack_owed ∧ ack_t' = row.timers.ack) := by
  split at h
  · rename_i hc
    exact Or.inl ⟨hc.1, hc.2, h⟩
  · exact Or.inr h

/-- An `if` choosing between two values of one variable, as a disjunction. -/
theorem ite_eq_cases {c : Prop} {inst : Decidable c} {x y z : U64}
    (h : @ite _ c inst (x = y) (x = z)) : x = y ∨ x = z := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- `RowMatchesInc` across the tick tail, with the delayed-ACK step as in
`tick_ack_cases`. When the delayed-ACK timer fires on a row that owed no ACK, the row
(outside SYN-SENT) holds a positive count of segments not yet acknowledged
(`RowMatchesInc.ack_timer_unacked`). -/
theorem rmi_tick_tail_of {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hack : (row.timers.ack.val ≤ now.val ∧ row.timers.ack.val < seq.FAR.val ∧
        ack_owed' = true ∧ ack_t' = seq.FAR) ∨
      (ack_owed' = row.ack_owed ∧ ack_t' = row.timers.ack)) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine rmi_tick_tail hrm ?_ ?_ ?_
  · rcases hack with ⟨_, _, rfl, _⟩ | ⟨rfl, _⟩
    · exact fun _ => rfl
    · exact id
  · intro hao
    rcases hack with ⟨_, h2, _, _⟩ | ⟨rfl, _⟩
    · exact Or.inr (fun hft hns => hrm.ack_timer_unacked hft hns
        (fun he => by rw [he] at h2; exact Nat.lt_irrefl _ h2))
    · exact Or.inl hao
  · rcases hack with ⟨_, _, _, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rrd_of_bit {r r' : conn.Conn Bf Rn} (ho : r'.owes = r.owes)
    (hb : (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    RowReadyOrDeferred r → RowReadyOrDeferred r' := fun hr =>
  hr.elim (fun h => Or.inl (ho.trans h)) (fun h => Or.inr (fun h0 => h (hb.symm.trans h0)))

/-- **ECN timer-hold release.** The retransmission timer is reached on a row with
nothing outstanding (`send.una = send.max`) and no hold set (`ecn.timer_hold = false`):
`Conn::tick` stops the timer, clears the hold and refreshes the cold mask. With
`timers.wake` settled again to `w`, the slot facts hold. -/
theorem slotInv_ecn_hold_clear
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row r : conn.Conn Bf Rn} {w : U64}
    (h : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hmax : row.send.una = row.send.max) (hhold : row.ecn.timer_hold = false)
    (hr : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := { row.ecn with timer_hold := false } } = ok r)
    (hw : w.val = min r.timers.retransmit.val
      (min r.timers.ack.val (min r.timers.time_wait.val
        (min r.timers.persist.val r.timers.idle.val)))) :
    SlotInv laws config key cs l clk ro ao i { r with incarnation.timers := { r.timers with wake := w } } ∧
    r = { row with
      incarnation.cold_mask := r.cold_mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR },
      incarnation.ecn := { row.ecn with timer_hold := false } } ∧
    (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { row with
      incarnation.timers := { row.timers with retransmit := seq.FAR },
      incarnation.ecn := { row.ecn with timer_hold := false } }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hm).2
  rw [hm] at hr
  obtain rfl := ok_inj hr
  refine ⟨?_, rfl, hbit⟩
  have hbit' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hbit
  have hsound' : ColdMaskSound
      ({ row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
        incarnation.ecn := { row.ecn with timer_hold := false } } : conn.Conn Bf Rn) := hsound
  have hw' : w.val = min seq.FAR.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val))) := hw
  show SlotInv laws config key cs l clk ro ao i
    { row with
      incarnation.cold_mask := mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
      incarnation.ecn := { row.ecn with timer_hold := false } }
  have hrd := rrd_of_bit (r := row)
    (r' := { row with
      incarnation.cold_mask := mask,
      incarnation.timers := { row.timers with retransmit := seq.FAR, wake := w },
      incarnation.ecn := { row.ecn with timer_hold := false } }) rfl hbit'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfr⟩ := h.slot_wf
  have hnlt : ¬ row.send.una.val < row.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
  have hnlt2 : ¬ row.send.una.val < row.send.next.val := by
    obtain ⟨_, _, _, a4, _⟩ := hfr hft
    rw [hmax]; omega
  exact
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := fun _ _ hold _ => by cases hold
      row_fresh_isn := h.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hsound'
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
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
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm', c⟩ := hfr hf
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
            rmi_wake_set w (TcpLayerTopTimersTickRfc.rmi_ecn_hold_clear (row := row) (mask := mask) hm' hhold),
            c⟩⟩
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (activeAt_back' h ha rfl rfl)
      rto_floor := fun _ _ hne => (hne rfl).elim
      persist_floor := fun inc ha => h.persist_floor inc (activeAt_back' h ha rfl rfl)
      persist_at_una := fun inc ha => h.persist_at_una inc (activeAt_back' h ha rfl rfl)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (activeAt_back' h ha rfl rfl)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hw'
      owed_conn_replies := fun inc ha hne =>
        hrd (h.owed_conn_replies inc (activeAt_back' h ha rfl rfl) hne)
      active_open_syn_due := fun inc ha hs hn =>
        (h.active_open_syn_due inc (activeAt_back' h ha rfl rfl) hs hn).elim (fun r => Or.inl (hrd r))
          (fun flight => absurd flight.1 hnlt)
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hrx hn hno
        refine ⟨n1, n2, n3, ?_⟩
        rcases hd with hd | ⟨x, y, z⟩ | hd
        · exact Or.inl hd
        · exact Or.inr (Or.inl ⟨x, fun h0 => y (hbit'.symm.trans h0), z⟩)
        · exact Or.inr (Or.inr hd)
      unacked_rto_armed := fun inc t0 ha ht0 =>
        absurd (h.unacked_rto_armed inc t0 (activeAt_back' h ha rfl rfl) ht0).1 hnlt
      unacked_retransmit_armed := fun _ _ hlt => absurd hlt hnlt
      zwp_armed := fun inc b ha hp hpos => by
        obtain ⟨z1, _⟩ := h.zwp_armed inc b (activeAt_back' h ha rfl rfl) hp hpos
        refine ⟨fun he => ?_, fun hlt => absurd hlt hnlt2⟩
        rcases z1 he with r | p | flight | sat
        · exact Or.inl (hrd r)
        · exact Or.inr (Or.inl p)
        · exact absurd flight.1 hnlt
        · exact Or.inr (Or.inr (Or.inr (sat.of_frame (le_refl _) (fun hh => by rw [hhold] at hh; cases hh) (le_refl _))))
      fin_queued_progress := fun inc ha hq =>
        (h.fin_queued_progress inc (activeAt_back' h ha rfl rfl) hq).imp hrd
          (fun rest => rest.imp id (fun q => Or.imp (fun (a : TcpLayerTopInv.QueuedTimerArmed row) => TcpLayerTopInv.QueuedTimerArmed.of_frame (before := row) a id (fun hh => by rw [hhold] at hh; cases hh)) id q))
      fin_queued_ready := fun inc ha hq hm hl hfree =>
        hrd (h.fin_queued_ready inc (activeAt_back' h ha rfl rfl) hq hm hl hhold)
      unsent_progress := fun inc ha hf hs hp he =>
        (h.unsent_progress inc (activeAt_back' h ha rfl rfl) hf hs hp he).imp hrd
          (fun q => Or.imp (fun (a : TcpLayerTopInv.QueuedTimerArmed row) => TcpLayerTopInv.QueuedTimerArmed.of_frame (before := row) a id (fun hh => by rw [hhold] at hh; cases hh)) id q)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (activeAt_back' h ha rfl rfl) }

/-- **The tick tail.** On a row that owes a transmission (`owes = true`, set by
`Conn::tick`), firing the delayed-ACK timer (`ack_owed := true`, `timers.ack := FAR`),
stopping the persist timer or leaving it, and settling `timers.wake` keep the slot
facts. When the delayed-ACK timer fires on a row that owed no ACK, the row (outside
SYN-SENT) holds a positive count of segments not yet acknowledged (`RowMatchesInc.ack_timer_unacked`). -/
theorem slotInv_tick_tail {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (h : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (howes : row.owes = true)
    (hack : (row.timers.ack.val ≤ now.val ∧ row.timers.ack.val < seq.FAR.val ∧
        ack_owed' = true ∧ ack_t' = seq.FAR) ∨
      (ack_owed' = row.ack_owed ∧ ack_t' = row.timers.ack))
    (hpers : persist_t' = seq.FAR ∨ persist_t' = row.timers.persist)
    (hwake : wake_t'.val = min row.timers.retransmit.val
      (min ack_t'.val (min row.timers.time_wait.val (min persist_t'.val row.timers.idle.val)))) :
    SlotInv laws config key cs l clk ro ao i
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } := by
  have hrd : RowReadyOrDeferred
      ({ row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } :
        conn.Conn Bf Rn) := Or.inl howes
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfr⟩ := h.slot_wf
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
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hfr hf
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
            a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
            rmi_tick_tail_of hm hack, c⟩⟩
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (activeAt_back' h ha rfl rfl)
      rto_floor := fun inc ha => h.rto_floor inc (activeAt_back' h ha rfl rfl)
      persist_floor := fun inc ha hne => by
        rcases hpers with rfl | rfl
        · exact (hne rfl).elim
        · exact h.persist_floor inc (activeAt_back' h ha rfl rfl) hne
      persist_at_una := fun inc ha hne => by
        rcases hpers with rfl | rfl
        · exact (hne rfl).elim
        · exact h.persist_at_una inc (activeAt_back' h ha rfl rfl) hne
      time_wait_exact := fun inc ha => h.time_wait_exact inc (activeAt_back' h ha rfl rfl)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hwake
      owed_conn_replies := fun _ _ _ => hrd
      active_open_syn_due := fun _ _ _ _ => Or.inl hrd
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx (activeAt_back' h ha rfl rfl) hrx hn hno
        refine ⟨n1, n2, n3, ?_⟩
        rcases hack with ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, howes⟩
        · exact hd
      unacked_rto_armed := fun inc t0 ha ht0 =>
        ⟨(h.unacked_rto_armed inc t0 (activeAt_back' h ha rfl rfl) ht0).1, Or.inl hrd⟩
      unacked_retransmit_armed := fun inc ha hlt =>
        h.unacked_retransmit_armed inc (activeAt_back' h ha rfl rfl) hlt
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl hrd, fun _ => Or.inl hrd⟩
      fin_queued_progress := fun _ _ _ => Or.inl hrd
      fin_queued_ready := fun _ _ _ _ _ _ => hrd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl hrd
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (activeAt_back' h ha rfl rfl) }

end

#print axioms rmi_tick_tail
#print axioms rmi_wake_set
#print axioms rmi_tick_tail_of
#print axioms tick_ack_cases
#print axioms ite_eq_cases
#print axioms slotInv_ecn_hold_clear
#print axioms slotInv_tick_tail

end TcpLayerTopTimersTickCalmTail
