import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersAuxRfc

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
    RowMatchesInc lwB lwE l nm { row with owes := true } inc :=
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
    ecn_sync := hrm.ecn_sync
    owed_sync := hrm.owed_sync
    receive_mss_ok := hrm.receive_mss_ok
    path_room := hrm.path_room
    syn_unacked_no_text := hrm.syn_unacked_no_text
    syn_ack_peer_sync := hrm.syn_ack_peer_sync
    ecn_setup_syn_ack := hrm.ecn_setup_syn_ack
    urgent_sync := hrm.urgent_sync
    alive_sync := hrm.alive_sync
    ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
    syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := hrm.tw_retransmit_clear,
    settings_reads := hrm.settings_reads
    retrans_sync := hrm.retrans_sync
    rto_sync := hrm.rto_sync
    retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend
    last_send_rto := hrm.last_send_rto
    karn_sync := hrm.karn_sync
    sent_before := hrm.sent_before
    written_eq := hrm.written_eq
    send_buf_bytes := hrm.send_buf_bytes
    recv_buf_bytes := hrm.recv_buf_bytes
    recv_early_bytes := hrm.recv_early_bytes }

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
      sent_le_now := fun t ht =>
        (hrm.sent_le_now t (le_trans hle ht)).trans (hrm.sent_le_now now'.val hle).symm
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
      ts_sync := ?_
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      cubic_sync := hrm.cubic_sync
      ecn_sync := hrm.ecn_sync
      owed_sync := hrm.owed_sync
      receive_mss_ok := hrm.receive_mss_ok
      path_room := hrm.path_room
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := hrm.syn_ack_peer_sync
      ecn_setup_syn_ack := hrm.ecn_setup_syn_ack
      urgent_sync := hrm.urgent_sync
      alive_sync := hrm.alive_sync
      ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
      syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := hrm.tw_retransmit_clear,
      settings_reads := hrm.settings_reads
      retrans_sync := hrm.retrans_sync
      rto_sync := hrm.rto_sync
      retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend
      last_send_rto := hrm.last_send_rto
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  intro hft hst
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrm.ts_sync hft hst
  refine ⟨h1, h2, by dsimp only [conn.Conn.send_cold] at *; omega, h4, h5, h6, fun tc htc => ?_⟩
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h7 tc htc
  exact ⟨ha, hb, hc, fun hinv => by have := hd hinv; dsimp only [conn.Conn.send_cold, conn.Conn.recv_cold] at *; omega, he, hf⟩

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
  · have hka_ge : HasFourTuple row.state → row.keep_alive_from.val ≤ r1.keep_alive_from.val := by
      intro hft
      rcases hr1 with rfl | ⟨notTimeWait, rfl⟩ | rfl
      · exact le_refl _
      · exact le_refl _
      · exact le_trans (hka_le hft) hnow_ge
    -- All fields other than `keep_alive_owed`, `keep_alive_from`, `keep_alive_at`,
    -- `user_timeout_at`, `timers.idle`, `timers.wake` are identical to `row`!
    rcases hr1 with rfl | ⟨notTimeWait, rfl⟩ | rfl
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          crossing_offers := hrm.crossing_offers,
          syn_recv_crossing_offer := hrm.syn_recv_crossing_offer,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, sent_le_now := hrm.sent_le_now, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, syn_recv_reopened := hrm.syn_recv_reopened, syn_recv_not_resumed := hrm.syn_recv_not_resumed,
          syn_recv_listen_carried := hrm.syn_recv_listen_carried,
          agreed_scaling_sync := hrm.agreed_scaling_sync,
          agreed_sack_sync := hrm.agreed_sack_sync,
          repair_sack_sync := hrm.repair_sack_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          early_above_next := hrm.early_above_next, kept_fin_backed := hrm.kept_fin_backed, rx_urgent_floor := hrm.rx_urgent_floor,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, cubic_sync := hrm.cubic_sync, ecn_sync := hrm.ecn_sync,
          owed_sync := hrm.owed_sync, receive_mss_ok := hrm.receive_mss_ok, path_room := hrm.path_room, syn_unacked_no_text := hrm.syn_unacked_no_text,
          syn_ack_peer_sync := hrm.syn_ack_peer_sync, ecn_setup_syn_ack := hrm.ecn_setup_syn_ack,
          urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
          ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
          syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := hrm.tw_retransmit_clear,
          settings_reads := hrm.settings_reads, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          last_send_rto := hrm.last_send_rto,
          karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
          written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
          recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          crossing_offers := hrm.crossing_offers,
          syn_recv_crossing_offer := hrm.syn_recv_crossing_offer,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, sent_le_now := hrm.sent_le_now, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, syn_recv_reopened := hrm.syn_recv_reopened, syn_recv_not_resumed := hrm.syn_recv_not_resumed,
          syn_recv_listen_carried := hrm.syn_recv_listen_carried,
          agreed_scaling_sync := hrm.agreed_scaling_sync,
          agreed_sack_sync := hrm.agreed_sack_sync,
          repair_sack_sync := hrm.repair_sack_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          early_above_next := hrm.early_above_next, kept_fin_backed := hrm.kept_fin_backed, rx_urgent_floor := hrm.rx_urgent_floor,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, cubic_sync := hrm.cubic_sync, ecn_sync := hrm.ecn_sync,
          owed_sync := hrm.owed_sync, receive_mss_ok := hrm.receive_mss_ok, path_room := hrm.path_room, syn_unacked_no_text := hrm.syn_unacked_no_text,
          syn_ack_peer_sync := hrm.syn_ack_peer_sync, ecn_setup_syn_ack := hrm.ecn_setup_syn_ack,
          urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
          ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
          syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := fun timeWait => (notTimeWait timeWait).elim, tw_retransmit_clear := hrm.tw_retransmit_clear,
          settings_reads := hrm.settings_reads, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          last_send_rto := hrm.last_send_rto,
          karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
          written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
          recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
    · refine
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          crossing_offers := hrm.crossing_offers,
          syn_recv_crossing_offer := hrm.syn_recv_crossing_offer,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, sent_le_now := hrm.sent_le_now, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, syn_recv_reopened := hrm.syn_recv_reopened, syn_recv_not_resumed := hrm.syn_recv_not_resumed,
          syn_recv_listen_carried := hrm.syn_recv_listen_carried,
          agreed_scaling_sync := hrm.agreed_scaling_sync,
          agreed_sack_sync := hrm.agreed_sack_sync,
          repair_sack_sync := hrm.repair_sack_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          early_above_next := hrm.early_above_next, kept_fin_backed := hrm.kept_fin_backed, rx_urgent_floor := hrm.rx_urgent_floor,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, cubic_sync := hrm.cubic_sync, ecn_sync := hrm.ecn_sync,
          owed_sync := hrm.owed_sync, receive_mss_ok := hrm.receive_mss_ok, path_room := hrm.path_room, syn_unacked_no_text := hrm.syn_unacked_no_text,
          syn_ack_peer_sync := hrm.syn_ack_peer_sync, ecn_setup_syn_ack := hrm.ecn_setup_syn_ack,
          urgent_sync := hrm.urgent_sync, alive_sync := ?_,
          ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
          syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := hrm.tw_retransmit_clear,
          settings_reads := hrm.settings_reads, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          last_send_rto := hrm.last_send_rto,
          karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
          written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
          recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
      intro hft
      obtain ⟨h1, h2, h3⟩ := hrm.alive_sync hft
      have hge := hka_ge hft
      refine ⟨h1, fun hon => ?_, h3⟩
      obtain ⟨ha, hb, hc⟩ := h2 hon
      exact ⟨ha, fun r hr => le_trans (hb r hr) hge, fun t0 ht0 => le_trans (hc t0 ht0) hge⟩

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
  refine
    { in_names := hrm.in_names, not_ended := hrm.not_ended,
      crossing_offers := hrm.crossing_offers,
      syn_recv_crossing_offer := hrm.syn_recv_crossing_offer,
      not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
      no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
      no_pending_obl := hrm.no_pending_obl, sent_le_now := hrm.sent_le_now, pair_eq := hrm.pair_eq,
      phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
      listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
      syn_recv_passive := hrm.syn_recv_passive, syn_recv_reopened := hrm.syn_recv_reopened, syn_recv_not_resumed := hrm.syn_recv_not_resumed,
      syn_recv_listen_carried := hrm.syn_recv_listen_carried,
      agreed_scaling_sync := hrm.agreed_scaling_sync,
      agreed_sack_sync := hrm.agreed_sack_sync,
      repair_sack_sync := hrm.repair_sack_sync,
      live_sync := hrm.live_sync, state_sync := hrm.state_sync,
      fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
      fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
      unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
      rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          early_above_next := hrm.early_above_next, kept_fin_backed := hrm.kept_fin_backed, rx_urgent_floor := hrm.rx_urgent_floor,
      agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
      ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
      cong_sync := hrm.cong_sync, cubic_sync := hrm.cubic_sync, ecn_sync := hrm.ecn_sync,
      owed_sync := fun hft r hr => by
        rcases hrm.owed_sync hft r hr with ⟨n, rfl, hao, hle⟩ | ⟨rfl, hao⟩ | ⟨rfl, hne⟩
        · exact Or.inl ⟨n, rfl, hack_mono hao, hle⟩
        · exact Or.inr (Or.inl ⟨rfl, hack_mono hao⟩)
        · exact Or.inr (Or.inr ⟨rfl, hne⟩),
      receive_mss_ok := hrm.receive_mss_ok, path_room := hrm.path_room, syn_unacked_no_text := hrm.syn_unacked_no_text,
      syn_ack_peer_sync := hrm.syn_ack_peer_sync, ecn_setup_syn_ack := hrm.ecn_setup_syn_ack,
      urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
      ack_allowance_sync := ?_, ack_timer_unacked := ?_, retrans_sync := hrm.retrans_sync,
      syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := hrm.tw_retransmit_clear,
      settings_reads := hrm.settings_reads,
      rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          last_send_rto := hrm.last_send_rto,
      karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
      written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
      recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
  · intro hft hns
    obtain ⟨hun, hzero, how⟩ := hrm.ack_allowance_sync hft hns
    refine ⟨hun, hzero, fun hao => ?_⟩
    rcases hack_imp hao with hold | hne
    · exact how hold
    · left
      have hpos := hrm.ack_timer_unacked hft hns hne
      omega
  · intro hft hns hne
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
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := hrm.syn_ack_peer_sync
      ecn_setup_syn_ack := hrm.ecn_setup_syn_ack
      urgent_sync := hrm.urgent_sync
      alive_sync := hrm.alive_sync
      ack_allowance_sync := hrm.ack_allowance_sync, ack_timer_unacked := hrm.ack_timer_unacked,
      syn_probe_unanswered := hrm.syn_probe_unanswered, tw_una_max := hrm.tw_una_max, tw_probe_clear := hrm.tw_probe_clear, tw_retransmit_clear := fun _ => rfl,
      settings_reads := hrm.settings_reads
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
