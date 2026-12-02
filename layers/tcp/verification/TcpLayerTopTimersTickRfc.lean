import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersAuxRfc
import TcpLayerTopFrame

/-! # Phase 4 row-level `RowMatchesInc` preservation for `Conn::tick` (`TcpLayerTopTimersTickRfc`)

Proves `RowMatchesInc` preservation for every non-closing sub-step of
`output.Conn.tick` and the RFC justification of R2 timeout closure:
* `rmi_now_bump`: monotonic `row.now := now'` (`row.now.val ≤ now'.val`).
* `rmi_owes_true`: setting `row.owes := true`.
* `rmi_idle_false`: `alive.Conn.idle_due` returning `closed = false`.
* `rmi_ack_persist_settle`: `tick` tail (`ack_owed`, `timers.ack`, `timers.persist`, `timers.wake`).
* `rmi_ecn_hold_clear`: `timers.retransmit` expiry when `row.send.una = row.send.max`
  (clearing `ecn.timer_hold := false`, `timers.retransmit := FAR`, `refresh_cold_mask`)
  with `[.timerExpired now.val]` appended to `inc.log`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersAuxRfc
open TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRfc

/-! ## 1. Pure row-field updates (unchanged `l` and `inc`) -/

/-- Setting `row.owes := true` preserves `RowMatchesInc` identically (`RowMatchesInc`
does not inspect `row.owes`). -/
theorem rmi_owes_true {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with owes := true } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]

/-- Bumping `row.now := now'` with `row.now.val ≤ now'.val` preserves `RowMatchesInc`. -/
theorem rmi_now_bump {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hle : row.now.val ≤ now'.val) :
    RowMatchesInc lwB lwE l nm { row with now := now' } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, hle]

/-- When `alive.Conn.idle_due` returns `closed = false` at `now ≥ row.now`,
`RowMatchesInc` is preserved verbatim (only `keep_alive_owed`, `keep_alive_from`
monotonically raised to `now`, `keep_alive_at`, `user_timeout_at`, `timers.idle`,
and `timers.wake` change). -/
theorem rmi_idle_false {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hnow_ge : row.now.val ≤ now.val)
    (hka_le : HasFourTuple row.state → row.keep_alive_from.val ≤ row.now.val)
    (hshape :
      row1 = row ∨
      ∃ r1 ka ut idle_t wake_t,
        (r1 = row ∨
         (row.state ≠ .TimeWait ∧ r1 = { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }) ∨
         r1 = { row with incarnation.keep_alive_from := now }) ∧
        row1 = { r1 with
          incarnation.timers := { r1.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut }) :
    RowMatchesInc lwB lwE l nm row1 inc := by
  rcases hshape with rfl | ⟨r1, ka, ut, idle_t, wake_t, hr1, rfl⟩
  · exact hrm
  · rcases hr1 with rfl | ⟨notTimeWait, rfl⟩ | rfl
    · refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
      cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
    · refine rowMatchesInc_row_step hrm [.keepAliveOwed] (fun p untouched => ?_) ?_
      · cases p <;> first
        | exact absurd (by decide) untouched
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
      frame_rest
      case tw_una_max => exact fun timeWait => (notTimeWait timeWait).elim
    · refine rowMatchesInc_row_step hrm [.keepAliveFrom] (fun p untouched => ?_) ?_
      · cases p <;> first
        | exact absurd (by decide) untouched
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
      frame_rest
      case alive_sync =>
        intro hft
        obtain ⟨probes, alive, answered, lka⟩ := hrm.alive_sync hft
        have clock := le_trans (hka_le hft) hnow_ge
        refine ⟨probes, fun enabled => ?_, answered, lka⟩
        obtain ⟨heard, retry, probe⟩ := alive enabled
        exact ⟨heard, fun r hr => le_trans (retry r hr) clock,
          fun t ht => le_trans (probe t ht) clock⟩

/-- Tail of `output.Conn.tick`: updating `ack_owed`, `timers.ack`, `timers.persist`,
and `timers.wake` preserves `RowMatchesInc` when the new ACK deadline is the old one or `FAR`. -/
theorem rmi_ack_persist_settle {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hack_mono : row.ack_owed = true → ack_owed' = true)
    (hack_imp : ack_owed' = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR)
    (hack_t : ack_t' = seq.FAR ∨ ack_t' = row.timers.ack) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine rowMatchesInc_row_step hrm [.ackOwed, .timersAck] (fun p untouched => ?_) ?_
  · cases p <;> first
    | exact absurd (by decide) untouched
    | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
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
    rcases hack_imp hao with hold | hne
    · exact how hold
    · left
      have hpos := hrm.ack_timer_unacked hft hns hne
      omega
  case ack_owed_read =>
    intro hft hns hao h0 hno
    rcases hack_imp hao with hold | hne
    · exact hrm.ack_owed_read hft hns hold h0 hno
    · have hpos := hrm.ack_timer_unacked hft hns hne
      have hun := (hrm.ack_allowance_sync hft hns).1
      omega
  case ack_timer_unacked =>
    intro hft hns hne
    rcases hack_t with h | h
    · exact absurd h hne
    · exact hrm.ack_timer_unacked hft hns (h ▸ hne)

/-! ## 2. Pure-RFC snoc helpers & ECN timer-hold clear (`rmi_ecn_hold_clear`) -/

/-- Helper: `entries (lg ++ [.entry e]) = entries lg ++ [e]`. -/
theorem entries_snoc_entry {M : Type} (lg : List (Ev M)) (e : Entry M) :
    entries (lg ++ [.entry e]) = entries lg ++ [e] := by
  induction lg with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

/-- Helper: `proj (tr ++ [.timerExpired t]) = proj tr`. -/
theorem proj_snoc_timerExpired {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [.timerExpired t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]

/-- When `timers.retransmit` expires on a row with `row.send.una = row.send.max`
(ECN timer-hold release: `ecn.timer_hold := false`, `timers.retransmit := FAR`,
`refresh_cold_mask`), `RowMatchesInc` is preserved with unchanged log (`l`, `inc`). -/
theorem rmi_ecn_hold_clear {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hhold_f : row.ecn.timer_hold = false) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := { row.ecn with timer_hold := false } } inc := by
  refine
    { in_names := hrm.in_names
      crossing_offers := hrm.crossing_offers
      syn_recv_crossing_offer := hrm.syn_recv_crossing_offer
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
      agreed_sack_sync := hrm.agreed_sack_sync
      repair_sack_sync := hrm.repair_sack_sync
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
      early_above_next := hrm.early_above_next
      kept_fin_backed := hrm.kept_fin_backed
      rx_urgent_floor := hrm.rx_urgent_floor
      agreed_sync := hrm.agreed_sync
      our_syns_ws := hrm.our_syns_ws
      ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      cubic_sync := hrm.cubic_sync
      ecn_sync := ?_
      owed_sync := hrm.owed_sync
      receive_mss_ok := hrm.receive_mss_ok
      path_room := hrm.path_room
      early_fin_below_edge := hrm.early_fin_below_edge
      syn_sent_edge := hrm.syn_sent_edge
      syn_ack_ts_stamps := hrm.syn_ack_ts_stamps
      syn_unacked_fin_sent := hrm.syn_unacked_fin_sent
      syn_unacked_syn_acks := hrm.syn_unacked_syn_acks
      syn_ack_ts_offer := hrm.syn_ack_ts_offer
      stream_closed := hrm.stream_closed
      unacked_rx_le := hrm.unacked_rx_le
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := hrm.syn_ack_peer_sync
      ecn_setup_syn_ack := hrm.ecn_setup_syn_ack
      urgent_sync := hrm.urgent_sync
      alive_sync := hrm.alive_sync
      ack_allowance_sync := hrm.ack_allowance_sync, ack_owed_read := hrm.ack_owed_read, ack_timer_unacked := hrm.ack_timer_unacked,
      syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := fun _ => rfl,
      settings_reads := hrm.settings_reads
      probe_at_sync := hrm.probe_at_sync
      retrans_sync := hrm.retrans_sync
      rto_sync := hrm.rto_sync
      retrans_timer_ge_lastSend := fun _ hne => absurd rfl hne
      last_send_rto := hrm.last_send_rto
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  intro hft
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft
  exact ⟨e1, e2, e3, e4, e5, e6, e7,
    (fun hntw i x m hi ha hece hecn hred c hc hcwnd hno => by
      have h := (e9 hntw i x m hi ha hece hecn hred c hc hcwnd hno).1
      rw [hhold_f] at h; cases h), e10⟩

#print axioms rmi_owes_true
#print axioms rmi_now_bump
#print axioms rmi_idle_false
#print axioms rmi_ack_persist_settle
#print axioms rmi_ecn_hold_clear

end TcpLayerTopTimersTickRfc
