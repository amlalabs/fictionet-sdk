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
    not_ended := hrm.not_ended
    not_awaiting_rst := hrm.not_awaiting_rst
    not_pending_abort := hrm.not_pending_abort
    no_abort_call := hrm.no_abort_call
    no_owed_rst := hrm.no_owed_rst
    no_pending_obl := hrm.no_pending_obl
    pair_eq := hrm.pair_eq
    phase_eq := hrm.phase_eq
    listening_eq := hrm.listening_eq
    listen_sync := hrm.listen_sync
    syn_sent_syns := hrm.syn_sent_syns
    syn_recv_passive := hrm.syn_recv_passive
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
    ecn_sync := hrm.ecn_sync
    urgent_sync := hrm.urgent_sync
    alive_sync := hrm.alive_sync
    ack_allowance_sync := hrm.ack_allowance_sync
    retrans_sync := hrm.retrans_sync
    rto_sync := hrm.rto_sync
    retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend
    karn_sync := hrm.karn_sync
    sent_before := hrm.sent_before
    written_eq := hrm.written_eq
    send_buf_bytes := hrm.send_buf_bytes
    recv_buf_bytes := hrm.recv_buf_bytes
    recv_early_bytes := hrm.recv_early_bytes }

/-- Bumping `row.now := now'` with `row.now.val ≤ now'.val` preserves `RowMatchesInc`
(parameterized cleanly on `hts_bytes` until 2H `#356` makes `ts_sync` `row.now`-independent). -/
theorem rmi_now_bump {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hle : row.now.val ≤ now'.val)
    (hts_bytes : HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
      (row.send_cold.ts_bytes_at.val = now'.val →
        bytesSent inc.proto now'.val -
          (if now'.val = 0 then 0 else bytesSent inc.proto (now'.val - 1)) ≤
          row.send_cold.ts_bytes.val) ∧
      (row.send_cold.ts_bytes_at.val < now'.val →
        bytesSent inc.proto now'.val =
          (if now'.val = 0 then 0 else bytesSent inc.proto (now'.val - 1)))) :
    RowMatchesInc lwB lwE l nm { row with now := now' } inc := by
  refine
    { in_names := hrm.in_names
      not_ended := hrm.not_ended
      not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort
      no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst
      no_pending_obl := hrm.no_pending_obl
      pair_eq := hrm.pair_eq
      phase_eq := hrm.phase_eq
      listening_eq := hrm.listening_eq
      listen_sync := hrm.listen_sync
      syn_sent_syns := hrm.syn_sent_syns
      syn_recv_passive := hrm.syn_recv_passive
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
      ts_sync := ?_
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      ecn_sync := hrm.ecn_sync
      urgent_sync := hrm.urgent_sync
      alive_sync := hrm.alive_sync
      ack_allowance_sync := hrm.ack_allowance_sync
      retrans_sync := hrm.retrans_sync
      rto_sync := hrm.rto_sync
      retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  intro hft hst
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := hrm.ts_sync hft hst
  obtain ⟨hb1, hb2⟩ := hts_bytes hft hst
  refine ⟨h1, h2, by omega, h4, hb1, hb2, fun tc htc => ?_⟩
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h7 tc htc
  exact ⟨ha, hb, hc, fun hinv => by have := hd hinv; omega, he, hf⟩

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
         r1 = { row with keep_alive_owed := conn.KeepAlive.Owed } ∨
         r1 = { row with keep_alive_from := now }) ∧
        row1 = { r1 with
          timers := { r1.timers with idle := idle_t, wake := wake_t },
          keep_alive_at := ka,
          user_timeout_at := ut }) :
    RowMatchesInc lwB lwE l nm row1 inc := by
  rcases hshape with rfl | ⟨r1, ka, ut, idle_t, wake_t, hr1, rfl⟩
  · exact hrm
  · have hka_ge : HasFourTuple row.state → row.keep_alive_from.val ≤ r1.keep_alive_from.val := by
      intro hft
      rcases hr1 with rfl | rfl | rfl
      · exact le_refl _
      · exact le_refl _
      · have := hka_le hft; omega
    -- All fields other than `keep_alive_owed`, `keep_alive_from`, `keep_alive_at`,
    -- `user_timeout_at`, `timers.idle`, `timers.wake` are identical to `row`!
    rcases hr1 with rfl | rfl | rfl
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, agreed_scaling_sync := hrm.agreed_scaling_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync,
          urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
          ack_allowance_sync := hrm.ack_allowance_sync, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
          written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
          recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, agreed_scaling_sync := hrm.agreed_scaling_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync,
          urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
          ack_allowance_sync := hrm.ack_allowance_sync, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
          karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
          written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
          recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
    · refine
        { in_names := hrm.in_names, not_ended := hrm.not_ended,
          not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
          no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
          no_pending_obl := hrm.no_pending_obl, pair_eq := hrm.pair_eq,
          phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
          listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
          syn_recv_passive := hrm.syn_recv_passive, agreed_scaling_sync := hrm.agreed_scaling_sync,
          live_sync := hrm.live_sync, state_sync := hrm.state_sync,
          fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
          fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
          unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
          rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
          agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
          ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
          cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync,
          urgent_sync := hrm.urgent_sync, alive_sync := ?_,
          ack_allowance_sync := hrm.ack_allowance_sync, retrans_sync := hrm.retrans_sync,
          rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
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
and `timers.wake` preserves `RowMatchesInc` (given `timers.ack ≠ FAR → 0 < unacknowledged`). -/
theorem rmi_ack_persist_settle {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hack_imp : ack_owed' = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR)
    (hack_timer_pos : HasFourTuple row.state → row.state ≠ .SynSent →
      row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val) :
    RowMatchesInc lwB lwE l nm
      { row with
        ack_owed := ack_owed',
        timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine
    { in_names := hrm.in_names, not_ended := hrm.not_ended,
      not_awaiting_rst := hrm.not_awaiting_rst, not_pending_abort := hrm.not_pending_abort,
      no_abort_call := hrm.no_abort_call, no_owed_rst := hrm.no_owed_rst,
      no_pending_obl := hrm.no_pending_obl, pair_eq := hrm.pair_eq,
      phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq,
      listen_sync := hrm.listen_sync, syn_sent_syns := hrm.syn_sent_syns,
      syn_recv_passive := hrm.syn_recv_passive, agreed_scaling_sync := hrm.agreed_scaling_sync,
      live_sync := hrm.live_sync, state_sync := hrm.state_sync,
      fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing,
      fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync,
      unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync,
      rx_ack_window_sync := hrm.rx_ack_window_sync, rx_urgent_sync := hrm.rx_urgent_sync,
      agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws,
      ts_sync := hrm.ts_sync, settings_sync := hrm.settings_sync,
      cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync,
      urgent_sync := hrm.urgent_sync, alive_sync := hrm.alive_sync,
      ack_allowance_sync := ?_, retrans_sync := hrm.retrans_sync,
      rto_sync := hrm.rto_sync, retrans_timer_ge_lastSend := hrm.retrans_timer_ge_lastSend,
      karn_sync := hrm.karn_sync, sent_before := hrm.sent_before,
      written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes,
      recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
  intro hft hns
  obtain ⟨hun, how⟩ := hrm.ack_allowance_sync hft hns
  refine ⟨hun, fun hao => ?_⟩
  rcases hack_imp hao with hold | hne
  · exact how hold
  · left
    have hpos := hack_timer_pos hft hns hne
    omega

/-! ## 2. Pure-RFC snoc helpers for `.timerExpired t` with `una = max` (ECN hold clear) -/

private theorem rtoAfter_snoc_timerExpired_none {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : earliestOutstanding a (proj tr) = none) :
    rtoAfter p a (tr ++ [.timerExpired t]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  have hproj : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj]
  rw [hproj, heo]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_not_self, Bool.and_false]

private theorem congestionNow_snoc_timerExpired {M : Type} (tr : List (Entry M)) (t : Nat) :
    congestionNow (tr ++ [.timerExpired t]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  rfl

private theorem dupAcks_snoc_timerExpired {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    dupAcks a (tr ++ [.timerExpired t]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem inRecovery_snoc_timerExpired {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    inRecovery a (tr ++ [.timerExpired t]) = inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem lossEpisode_snoc_timerExpired {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    lossEpisode a (tr ++ [.timerExpired t]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem rtoRecoveryPoint_snoc_timerExpired_none {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (heo : earliestOutstanding a (proj tr) = none) :
    rtoRecoveryPoint a (tr ++ [.timerExpired t]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [heo]; rfl

private theorem reducedThisWindow_snoc_timerExpired {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ [.timerExpired t]) = true := by
  unfold reducedThisWindow lastReductionOffset at h ⊢
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsn : sentNew a (tr ++ [.timerExpired t]) = sentNew a tr := by
    unfold sentNew
    rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  dsimp only
  rw [hsn]
  simp

/-- Helper: `entries (inc.log ++ [.entry (.timerExpired t)]) = entries inc.log ++ [.timerExpired t]`. -/
theorem entries_snoc_entry {M : Type} (lg : List (LogItem M)) (e : Entry M) :
    entries (lg ++ [.entry e]) = entries lg ++ [e] := by
  simp [entries, List.filterMap_append]

/-- Helper: `proj (entries inc.log ++ [.timerExpired t]) = proj (entries inc.log)`. -/
theorem proj_snoc_timerExpired {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [.timerExpired t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]; simp [proj]

/-- When `timers.retransmit` expires on a row with `row.send.una = row.send.max`
(ECN timer-hold release: `ecn.timer_hold := false`, `timers.retransmit := FAR`,
`refresh_cold_mask`), appending `.entry (.timerExpired now.val)` to `inc` preserves
`RowMatchesInc` (given `l'` has the same `toHostLog` prefix + `.timerExpired` on `nm`). -/
theorem rmi_ecn_hold_clear {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {mask : U8} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna_eq : row.send.una = row.send.max)
    (hinc'_pair : inc'.pair = inc.pair)
    (hinc'_agreed : inc'.agreed = inc.agreed)
    (hinc'_start : inc'.start = inc.start)
    (hinc'_proto : inc'.proto = inc.proto)
    (hinc'_entries : entries inc'.log = entries inc.log ++ [.timerExpired now.val])
    (hnm' : nm ∈ names (toHostLog l'))
    (hno_pend' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) (inc'.start == .reopened)) :
    RowMatchesInc lwB lwE l' nm
      { row with
        cold_mask := mask,
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } } inc' := by
  have heo_none : earliestOutstanding inc.agreed inc.proto = none := by
    have h := earliestOutstanding_of_row hrm hft hiss (by rw [huna_eq]) (by rw [huna_eq]; omega)
    have hnot : ¬ row.send.una.val < row.send.max.val := by rw [huna_eq]; omega
    rwa [ite_eq_right hnot] at h
  have htr : entries inc'.log = entries inc.log ++ [.timerExpired now.val] := hinc'_entries
  have hnot_listen : row.state ≠ conn.State.Listen := by
    intro h; rw [h] at hft; exact hft
  have hlistening : listening (entries inc'.log) = listening (entries inc.log) := by
    rw [htr]; unfold listening
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  have hlive : connectionLive inc'.agreed (entries inc'.log) (inc'.start == .reopened) =
      connectionLive inc.agreed (entries inc.log) (inc.start == .reopened) := by
    rw [hinc'_agreed, hinc'_start, htr]
    unfold connectionLive
    have hproj : proj (entries inc.log ++ [.timerExpired now.val]) = proj (entries inc.log) :=
      proj_snoc_timerExpired _ _
    rw [hproj]
    have huser : ∀ (f : Entry Msg → Bool), f (.timerExpired now.val) = false →
        (entries inc.log ++ [.timerExpired now.val]).any f = (entries inc.log).any f := by
      intro f hf; simp [List.any_append, hf]
    have hlist : listening (entries inc.log ++ [.timerExpired now.val]) = listening (entries inc.log) := by
      unfold listening; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    rw [hlist, huser _ rfl]
  have hno_abort : (entries inc'.log).any Entry.abortCall = false := by
    rw [htr, List.any_append, hrm.no_abort_call]; rfl
  have hclose_any : (entries inc'.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
    rw [htr, List.any_append]; simp [Entry.closeCall]
  have hsent_stream : sendStream (entries inc'.log) = sendStream (entries inc.log) := by
    rw [htr]; unfold sendStream; simp [List.flatMap_append]
  have hrecv_stream : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [htr]; unfold receivedStream; simp [List.flatMap_append]
  have hwritten : written (entries inc'.log) = written (entries inc.log) := by
    rw [htr]; unfold written; simp [List.foldl_append]
  have hsentNew : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
    rw [hinc'_agreed, htr]; unfold sentNew
    rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  have hurg : urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log) := by
    rw [htr]; unfold urgentEndOffset
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  have hlastCall_ne : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc'.log) f = lastCall (entries inc.log) f := by
    intro α f; rw [htr]; unfold lastCall
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]; rfl
  refine
    { in_names := hnm'
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_agreed, hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := hno_abort
      no_owed_rst := by rw [hinc'_agreed, hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := hno_pend'
      pair_eq := fun h => by rw [hinc'_pair]; exact hrm.pair_eq h
      phase_eq := by rw [hinc'_agreed, hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hlistening]; exact hrm.listening_eq
      listen_sync := fun h => absurd h hnot_listen
      syn_sent_syns := fun h => by rw [hinc'_proto]; exact hrm.syn_sent_syns h
      syn_recv_passive := fun h => by rw [hinc'_proto]; exact hrm.syn_recv_passive h
      agreed_scaling_sync := fun h1 h2 => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync h1 h2
      live_sync := fun h => by
        rw [hlive]
        refine ⟨(hrm.live_sync h).1, fun hss => ?_⟩
        -- `listens inc'.log = false` when `row.state = .SynSent`
        -- (Since `row.state = .SynSent`, `listening (entries inc'.log) = false` and `listens` only checks `.openPassive`!)
        have hli := (hrm.live_sync h).2 hss
        unfold listens at hli ⊢
        rw [htr]
        simp [List.any_append, hli]
      state_sync := fun h => by rw [hinc'_agreed, hinc'_proto]; exact hrm.state_sync h
      fin_called_iff := fun h => by rw [hclose_any]; exact hrm.fin_called_iff h
      fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := fun h => by rw [hinc'_proto]; exact hrm.fin_sent_iff h
      snd_sync := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.snd_sync h1 h2
      unsent_syn_no_syns := fun h1 h2 => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns h1 h2
      rcv_sync := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.rcv_sync h1 h2
      rx_ack_window_sync := fun h => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync h
      rx_urgent_sync := fun h1 h2 h3 => by
        dsimp only; rw [hinc'_agreed, hinc'_proto, hrecv_stream]
        exact hrm.rx_urgent_sync h1 h2 h3
      agreed_sync := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.agreed_sync h1 h2
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.ts_sync h1 h2
      settings_sync := by
        have hset := hrm.settings_sync
        unfold nagleOn cubicOn r2Now userTimeoutNow keepAliveNow reportsOn diffservNow ttlNow openedPassively at hset ⊢
        simp only [hlastCall_ne]
        exact hset
      cong_sync := ?_
      ecn_sync := ?_
      urgent_sync := fun h => by rw [hinc'_agreed, hinc'_proto, hurg]; exact hrm.urgent_sync h
      alive_sync := fun h => by rw [hinc'_agreed, hinc'_proto]; exact hrm.alive_sync h
      ack_allowance_sync := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.ack_allowance_sync h1 h2
      retrans_sync := fun _ hlt => by rw [huna_eq] at hlt; omega
      rto_sync := fun h => by
        dsimp only; rw [hinc'_agreed, htr, rtoAfter_snoc_timerExpired_none tcpEndpointConfig.rto inc.agreed (entries inc.log) now.val heo_none]
        exact hrm.rto_sync h
      retrans_timer_ge_lastSend := fun _ hne => absurd rfl hne
      karn_sync := ?_
      sent_before := fun h => by rw [hinc'_agreed, hinc'_proto]; exact hrm.sent_before h
      written_eq := fun h => by rw [hwritten, hsentNew]; exact hrm.written_eq h
      send_buf_bytes := fun h => by dsimp only; rw [hsent_stream]; exact hrm.send_buf_bytes h
      recv_buf_bytes := fun h1 h2 => by
        dsimp only; rw [hinc'_agreed, hinc'_proto, hrecv_stream]
        exact hrm.recv_buf_bytes h1 h2
      recv_early_bytes := fun h1 h2 => by rw [hinc'_agreed, hinc'_proto]; exact hrm.recv_early_bytes h1 h2 }
  · -- cong_sync
    intro h1 hest
    rw [hinc'_agreed, hinc'_proto] at hest
    have hc := hrm.cong_sync h1 hest
    rw [hinc'_agreed, hinc'_proto, htr, congestionNow_snoc_timerExpired,
      dupAcks_snoc_timerExpired, inRecovery_snoc_timerExpired, lossEpisode_snoc_timerExpired,
      rtoRecoveryPoint_snoc_timerExpired_none _ _ _ heo_none]
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      ?_, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, _⟩ := hc.2.2.2.2.2.2.2.1 ep hep
      refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, ?_⟩
      intro i s n _ _ _ _ ⟨y, hy1, hy2, _⟩
      rw [huna_eq] at hy1; omega
    · intro _ _ _ _ _ _ _ y hy1 hy2 _
      rw [huna_eq] at hy1; omega
  · -- ecn_sync
    intro h1
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := hrm.ecn_sync h1
    rw [hinc'_agreed, hinc'_proto, htr]
    exact ⟨e1, e2, e3, e4, e5, e6,
      fun h => reducedThisWindow_snoc_timerExpired _ _ _ (e7 h),
      fun _ hth => by cases hth⟩
  · -- karn_sync
    intro h1
    obtain ⟨k1, k2⟩ := hrm.karn_sync h1
    refine ⟨fun hact => by
      have := (k1 hact).1; have := (k1 hact).2.1; rw [huna_eq] at *; omega,
      fun _ _ _ _ _ _ _ _ y hy1 hy2 _ => by rw [huna_eq] at hy1; omega⟩

#print axioms rmi_owes_true
#print axioms rmi_now_bump
#print axioms rmi_idle_false
#print axioms rmi_ack_persist_settle
#print axioms rmi_ecn_hold_clear

end TcpLayerTopTimersTickRfc
