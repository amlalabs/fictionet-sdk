import TcpLayerTopCloseLog
import TcpLayerTopTimersTickSlot

/-! # Phase 3 (close): the invariant across a step that only moves clocks

A host call refused for a stale name changes the host only by moving the
host clock forward (`step_clock`) and, on the slot it names, the row's
clock (`row.now`). Its log only gains events no host reading sees. This
file shows `TcpTopRel` survives every such step (`frame`): the state step
is `Step` (rows `Bumped`), the log step is `LogStep`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseFrame

/-- `r'` is the row `r` with its clock moved forward, to at most `c`. -/
def Bumped {Bf Rn : Type} (c : Nat) (r r' : conn.Conn Bf Rn) : Prop :=
  r' = { r with now := r'.now } ∧ r.now.val ≤ r'.now.val ∧ r'.now.val ≤ c

theorem bumped_cases {Bf Rn : Type} {c : Nat} {r r' : conn.Conn Bf Rn} (h : Bumped c r r') :
    ∃ x : U64, r' = { r with now := x } ∧ r.now.val ≤ x.val ∧ x.val ≤ c :=
  ⟨r'.now, h.1, h.2.1, h.2.2⟩

/-- A state step that moves only the host clock (forward) and the rows'
clocks (`Bumped`). -/
structure Step {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  key : s'.key = s.key
  owed : s'.owed = s.owed
  owed_len : s'.owed_len = s.owed_len
  owed_start : s'.owed_start = s.owed_start
  turn : s'.turn = s.turn
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  reports_owed : s'.reports_owed = s.reports_owed
  advice_owed : s'.advice_owed = s.advice_owed
  clock_le : s.clock.val ≤ s'.clock.val
  count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows
  back : ∀ j r', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some r') →
    ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r) ∧
      Bumped s'.clock.val r r'
  fwd : ∀ j r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r) →
    ∃ r', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some r') ∧
      Bumped s'.clock.val r r'

/-- A log step that adds nothing any host reading sees. -/
structure LogStep (rb : Usize) (key : Std.Array U8 32#usize) (l l' : List (CallsEv Msg)) :
    Prop where
  host : toHostLog l' = toHostLog l
  owed : owedState l' = owedState l
  reports : pendingReports l' = pendingReports l
  sub : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l'
  nd : NonDecreasing l'
  rec_back : (tcpHostForm rb key).Recoverable l' ((tcpHostForm rb key).latest l') →
    (tcpHostForm rb key).Recoverable l ((tcpHostForm rb key).latest l)

section rows

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s s' : Tcp M Bf Rn Rw Ow}

theorem slot_back (hs : Step mem s s') {i : Usize} {r' : conn.Conn Bf Rn}
    (h : SlotSome mem s' i r') : ∃ r, SlotSome mem s i r ∧ Bumped s'.clock.val r r' := by
  obtain ⟨n, hn, hi, hr⟩ := h
  obtain ⟨r, hr0, hb⟩ := hs.back i r' hr
  exact ⟨r, ⟨n, by rw [← hs.count]; exact hn, hi, hr0⟩, hb⟩

theorem slot_fwd (hs : Step mem s s') {i : Usize} {r : conn.Conn Bf Rn}
    (h : SlotSome mem s i r) : ∃ r', SlotSome mem s' i r' ∧ Bumped s'.clock.val r r' := by
  obtain ⟨n, hn, hi, hr⟩ := h
  obtain ⟨r', hr0, hb⟩ := hs.fwd i r hr
  exact ⟨r', ⟨n, by rw [hs.count]; exact hn, hi, hr0⟩, hb⟩

end rows

/-! ## `RowMatchesInc` and the row's `slot_wf` do not read the row's clock -/

section rmi

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem rmi_now {l l' : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowMatchesInc lwB lwE l nm r inc) (hl : toHostLog l' = toHostLog l) (x : U64)
    (hx : r.now.val ≤ x.val) :
    RowMatchesInc lwB lwE l' nm { r with now := x } inc where
  in_names := by rw [hl]; exact h.in_names
  not_ended := h.not_ended
  not_awaiting_rst := h.not_awaiting_rst
  not_pending_abort := h.not_pending_abort
  no_owed_rst := h.no_owed_rst
  no_abort_call := h.no_abort_call
  no_pending_obl := h.no_pending_obl
  sent_le_now := fun t ht => by
    rw [h.sent_le_now t (Nat.le_trans hx ht), h.sent_le_now x.val hx]
  pair_eq := h.pair_eq
  phase_eq := h.phase_eq
  listening_eq := h.listening_eq
  listen_sync := by rw [hl]; exact h.listen_sync
  syn_sent_syns := h.syn_sent_syns
  syn_recv_passive := h.syn_recv_passive
  syn_recv_reopened := h.syn_recv_reopened
  syn_recv_not_resumed := h.syn_recv_not_resumed
  syn_recv_listen_carried := by rw [hl]; exact h.syn_recv_listen_carried
  agreed_scaling_sync := h.agreed_scaling_sync
  agreed_sack_sync := h.agreed_sack_sync
  repair_sack_sync := h.repair_sack_sync
  live_sync := h.live_sync
  state_sync := h.state_sync
  fin_called_iff := h.fin_called_iff
  fin_in_closing := h.fin_in_closing
  fin_sent_iff := h.fin_sent_iff
  snd_sync := h.snd_sync
  unsent_syn_no_syns := h.unsent_syn_no_syns
  rcv_sync := h.rcv_sync
  rx_ack_window_sync := h.rx_ack_window_sync
  rx_urgent_sync := h.rx_urgent_sync
  early_above_next := h.early_above_next
  kept_fin_backed := h.kept_fin_backed
  rx_urgent_floor := h.rx_urgent_floor
  agreed_sync := h.agreed_sync
  our_syns_ws := h.our_syns_ws
  ts_sync := fun hft hst => by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.ts_sync hft hst
    exact ⟨t1, t2, Nat.le_trans t3 hx, t4, t5, t6, fun tc htc => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := t7 tc htc
      exact ⟨c1, c2, c3, fun hinv => by
        change tsIdleLimitMs < x.val - r.recv_cold.ts_recent_at.val
        exact Nat.lt_of_lt_of_le (c4 hinv) (Nat.sub_le_sub_right hx _), c5, c6⟩⟩
  settings_sync := h.settings_sync
  cong_sync := h.cong_sync
  cubic_sync := h.cubic_sync
  ecn_sync := h.ecn_sync
  owed_sync := h.owed_sync
  receive_mss_ok := h.receive_mss_ok
  syn_ack_peer_sync := h.syn_ack_peer_sync
  ecn_setup_syn_ack := h.ecn_setup_syn_ack
  path_room := h.path_room
  early_fin_below_edge := h.early_fin_below_edge
  syn_sent_edge := h.syn_sent_edge
  syn_ack_ts_stamps := h.syn_ack_ts_stamps
  syn_unacked_fin_sent := h.syn_unacked_fin_sent
  syn_unacked_syn_acks := h.syn_unacked_syn_acks
  syn_ack_ts_offer := h.syn_ack_ts_offer
  stream_closed := h.stream_closed
  unacked_rx_le := h.unacked_rx_le
  syn_unacked_no_text := h.syn_unacked_no_text
  urgent_sync := h.urgent_sync
  alive_sync := h.alive_sync
  ack_owed_read := h.ack_owed_read
  ack_allowance_sync := h.ack_allowance_sync
  ack_timer_unacked := h.ack_timer_unacked
  syn_probe_unanswered := h.syn_probe_unanswered
  tw_una_max := h.tw_una_max
  tw_probe_clear := h.tw_probe_clear
  tw_retransmit_clear := h.tw_retransmit_clear
  settings_reads := h.settings_reads
  crossing_offers := h.crossing_offers
  syn_recv_crossing_offer := h.syn_recv_crossing_offer
  probe_at_sync := h.probe_at_sync
  retrans_sync := h.retrans_sync
  rto_sync := h.rto_sync
  retrans_timer_ge_lastSend := h.retrans_timer_ge_lastSend
  last_send_rto := h.last_send_rto
  karn_sync := h.karn_sync
  sent_before := h.sent_before
  written_eq := h.written_eq
  send_buf_bytes := h.send_buf_bytes
  recv_buf_bytes := h.recv_buf_bytes
  recv_early_bytes := h.recv_early_bytes

end rmi

section frame

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (laws : TcpStorageLaws mem) (config : memory.Config)

/-- The `slot_wf` clause of `RowsInv` at one slot, word for word. -/
def SlotWf (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (i : Usize)
    (row : conn.Conn Bf Rn) : Prop :=
    RingWf (bufLaw laws) row.recv_buffer ∧
    RingWf (bufLaw laws) row.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
      (min row.recv.edge.val
        (row.recv.next.val +
          (((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val))) ∧
    row.ack_delay_ms.val ≤ 200 ∧
    row.challenge.count.val ≤ row.settings.challenge_limit.val ∧
    (row.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (row.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (row.idle = conn.Idle.Off ↔
      (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)) ∧
    (row.state = .Closed →
      row.owes = (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row.timers.wake = seq.FAR ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (row.state = .Listen →
      row.timers.wake = seq.FAR ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
        row.generation.val > 0) ∧
    (HasFourTuple row.state →
      seq.CYCLE.val ≤ row.send.iss.val ∧
      row.send.iss.val ≤ row.send.una.val ∧
      row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧
      row.send.max.val < seq.LIMIT.val ∧
      (row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧ sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val) ∧
      row.send.window.val ≤ 1073741824 ∧
      row.send.max_window.val ≤ 1073725440 ∧
      row.agreed.send_shift.val ≤ 14 ∧
      row.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row.recv.irs.val ∧
      row.recv.irs.val ≤ row.recv.next.val ∧
      row.recv.next.val ≤ row.recv.edge.val ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
      row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val ∧
      row.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row.rtt_config).Valid ∧
      (RttProofs.tcp row.rtt).Bounded ∧
      1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 ∧
      row.keep_alive_from.val ≤ row.now.val ∧
      row.retrans.una_since.val ≤ row.now.val ∧
      row.outstanding_since.val ≤ row.now.val ∧
      row.last_heard.val ≤ row.now.val ∧
      TxChecksumAndMtuOk row ∧
      CongestionWf row.congestion row.cc.cubic ∧
      (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
        (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
        (at'.val < row.send.una.val → row.send_buffer.len.val = 0)) ∧
      row.recv.edge.val - row.recv.next.val ≤
        ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val ∧
      (row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val) ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
        row.generation.val > 0)

theorem slotWf_now {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {x : U64} (h : SlotWf laws config cs l i r)
    (hl : toHostLog l' = toHostLog l) (hx : r.now.val ≤ x.val) :
    SlotWf laws config cs l' i { r with now := x } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_, ?_⟩
  · intro hst
    obtain ⟨w, inc, h1, h2, h3⟩ := a15 hst
    exact ⟨w, inc, h1, rmi_now h2 hl x hx, h3⟩
  · intro hf
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, h2, h3⟩ := a16 hf
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, Nat.le_trans b20 hx, Nat.le_trans b20b hx, Nat.le_trans b21 hx, Nat.le_trans b22 hx,
      b23, b24, b25, b26, b27.imp id (fun h0 => Nat.le_trans h0 hx),
      inc, h1, rmi_now h2 hl x hx, h3⟩

variable {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}

theorem activeRowInc_back {key : Std.Array U8 32#usize}
    (hrows : RowsInv mem laws config key s cs l) (hs : Step mem s s')
    {i : Usize} {r' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ActiveRowInc mem laws s' cs l' i r' inc) :
    ∃ r x, r' = { r with now := x } ∧ r.now.val ≤ x.val ∧ ActiveRowInc mem laws s cs l i r inc := by
  obtain ⟨hsl, hst, hlast, _⟩ := h
  obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
  obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
  have hwf := hrows.slot_wf i r hsl0
  have hlast0_eq : slotRecordId i { r with now := x } = slotRecordId i r := rfl
  rw [hlast0_eq] at hlast
  by_cases hst_l : r.state = conn.State.Listen
  · obtain ⟨-, inc0, hlast0, hm0, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst_l
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact ⟨r, x, rfl, hx, hsl0, hst, hlast, hm0⟩
  · have hft : HasFourTuple r.state := by
      cases h0 : r.state <;> simp_all [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc0, hlast0, hm0, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact ⟨r, x, rfl, hx, hsl0, hst, hlast, hm0⟩

/-- `TcpTopRel` survives a step that moves only clocks and adds only events
no host reading sees; the witness `cs` reads the grown log. -/
theorem frame_with {key : Std.Array U8 32#usize} {h h' : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hs : Step mem s s')
    (hl : LogStep config.receive_bytes key l l')
    (hlat : s'.clock.val = (tcpHostForm config.receive_bytes key).latest l')
    (hk : Kept (tcpHostForm config.receive_bytes key) tcpReading l' h') :
    TcpTopRel mem laws config key s' l' h' ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs ∧
      RowsInv mem laws config key s' cs l' ∧ NotBeforeInv mem laws s' cs l' ∧
      DueInv mem laws s' cs l' := by
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  refine
    ⟨{ kept := hk, clock_inv := ?_, host_queue := ?_, witness := ⟨cs, ?w1, ?w2, ?w3, ?w4⟩,
       no_wire_close := hl.host.symm ▸ hrel.no_wire_close
       no_rtt_cleared := hl.host.symm ▸ hrel.no_rtt_cleared
       open_first := hl.host.symm ▸ hrel.open_first }, ?w1, ?w2, ?w3, ?w4⟩
  · -- ClockInv
    refine
      { key_eq := hs.key.trans hc.key_eq
        non_decreasing := hl.nd
        clock_eq := hlat
        host_time_le := ?_
        owed_cap_pos := by rw [hs.owed]; exact hc.owed_cap_pos
        owed_cap_ok := by rw [hs.owed]; exact hc.owed_cap_ok
        owed_len_le := by rw [hs.owed, hs.owed_len]; exact hc.owed_len_le
        owed_start_lt := by rw [hs.owed, hs.owed_start]; exact hc.owed_start_lt
        turn_bound := ?_
        deferred_clock := ?_
        row_now_le := ?_
        row_ecn_hold_clock := ?_
        row_fresh_isn := ?_ }
    · rw [hl.host]
      intro e he ta ht
      exact Nat.le_trans (hc.host_time_le e he ta ht) hs.clock_le
    · intro n hn
      rw [hs.count] at hn
      rw [hs.turn]
      exact hc.turn_bound n hn
    · intro hm
      rw [hs.deferred_mask] at hm
      rw [hs.deferred_at]
      exact Nat.le_trans (hc.deferred_clock hm) hs.clock_le
    · intro i r' hsl
      obtain ⟨_, _, hb⟩ := slot_back hs hsl
      exact hb.2.2
    · intro i r' hsl
      obtain ⟨row, previous, stepped⟩ := slot_back hs hsl
      rw [stepped.1]
      exact (hc.row_ecn_hold_clock i row previous).clock_mono hs.clock_le
    · intro i r' hsl
      obtain ⟨row, previous, stepped⟩ := slot_back hs hsl
      rw [stepped.1]
      exact (hc.row_fresh_isn i row previous).clock_mono hs.clock_le
  · -- HostQueueInv
    obtain ⟨ost, ho, hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    obtain ⟨prs, hp, hpnd, hp1, hp2⟩ := hq.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [hl.owed]; exact ho, by rw [hs.owed_len]; exact hlen,
          by rw [hs.owed_len, hs.owed_start, hs.owed]; exact hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_
        deferred_row_logged := ?_, deferred_tw_live := ?_
        deferred_owed_imp := by rw [hs.deferred_mask, hs.owed_len]; exact hq.deferred_owed_imp
        deferred_mask_bits := by rw [hs.deferred_mask]; exact hq.deferred_mask_bits
        deferred_at_far := by rw [hs.deferred_mask, hs.deferred_at]; exact hq.deferred_at_far
        reports_owed_sound := ?_
        advice_owed_sound := ?_
        pending_reports_match := ⟨prs, by rw [hl.reports]; exact hp, hpnd, ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨i, r, ends, seqNo, tos, hop, tsp, tsv, tse, hsl, hid, hre, hm⟩ := hab1 nm entry hmem
      obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact ⟨i, _, ends, seqNo, tos, hop, tsp, tsv, tse, hsl', hid, hre, hm⟩
    · intro i r' ends seqNo tos hop tsp tsv tse hsl hre
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hab2 i r ends seqNo tos hop tsp tsv tse hsl0 hre
    · rintro ⟨i, r', hsl, hst, hcold⟩
      rw [hs.deferred_mask]
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.deferred_rows_sync ⟨i, r, hsl0, hst, hcold⟩
    · intro i r' hsl hst hcold
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      rw [hs.deferred_at]
      exact hl.sub _ _ (hq.deferred_row_logged i r hsl0 hst hcold)
    · intro i r' hsl hst hcold
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      rw [hs.deferred_at]
      exact hq.deferred_tw_live i r hsl0 hst hcold
    · intro hro i r' hsl
      rw [hs.reports_owed] at hro
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.reports_owed_sound hro i r hsl0
    · intro hao i r' hsl
      rw [hs.advice_owed] at hao
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.advice_owed_sound hao i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hp1 i r hsl0
    · intro nm rr
      rw [hp2]
      constructor
      · rintro ⟨i, r, hsl, hid, hin⟩
        obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
        obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
        exact ⟨i, _, hsl', hid, hin⟩
      · rintro ⟨i, r', hsl, hid, hin⟩
        obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
        obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
        exact ⟨i, r, hsl0, hid, hin⟩
  · rw [hl.host]; exact hreads
  · -- RowsInv
    refine
      { count_ok := ?_
        gen_mono := ?_
        cold_mask_sound := ?_
        live_no_reset := ?_
        live_no_close_report := ?_
        est_fin_none := ?_
        est_recv_fin := ?_
        rx_shift_eq := ?_
        retrans_limits_wf := ?_
        syn_una_iss_sync := ?_
        ts_offset_sync := ?_
        receive_shift_sync := ?_
        pre_sync_clean := ?_
        send_max_le_buf := ?_
        reopen_no_syn_data := by rw [hl.host]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hl.host]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hl.host]; exact hrows.listen_start_clean
        slot_wf := ?_
        closed_inc_ended := ?_
        unique_tcb := ?_
        unique_listen := ?_
        reopen_saved_sync := ?_ }
    · obtain ⟨n, hn, hle⟩ := hrows.count_ok
      exact ⟨n, by rw [hs.count]; exact hn, hle⟩
    · intro i r' g hsl hnm
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      rw [hl.host] at hnm
      exact hrows.gen_mono i r g hsl0 hnm
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.cold_mask_sound i r hsl0
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.live_no_reset i r hsl0 hst
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.live_no_close_report i r hsl0 hst
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.est_fin_none i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.est_recv_fin i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.rx_shift_eq i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.retrans_limits_wf i r hsl0
    · intro i r' hsl hft
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.syn_una_iss_sync i r hsl0 hft
    · intro i r' hsl hft
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.ts_offset_sync i r hsl0 hft
    · intro i r' hsl hft
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.receive_shift_sync i r hsl0 hft
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.pre_sync_clean i r hsl0
    · intro i r' hsl hft
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hrows.send_max_le_buf i r hsl0 hft
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      have h0 : SlotWf laws config cs l i r := hrows.slot_wf i r hsl0
      exact slotWf_now laws config h0 hl.host hx
    · intro nm hnm inc hinc hnot
      rw [hl.host] at hnm
      obtain ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, hack⟩ :=
        hrows.closed_inc_ended nm hnm inc hinc (by
          rintro ⟨i, r, hsl, hst, hid, hm⟩
          obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
          obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
          exact hnot ⟨i, _, hsl', hst, hid, rmi_now hm hl.host x hx⟩)
      refine ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, fun hrec => ?_⟩
      obtain ⟨ha, hf⟩ := hack (hl.rec_back hrec)
      exact ⟨ackDeadlinesOkCalls_mono hl.sub ha, finishedAckOkCalls_mono hl.sub hf⟩
    · intro i j r1' r2' hij hs1 hs2 hf1 hf2
      obtain ⟨r1, hs10, hb1⟩ := slot_back hs hs1
      obtain ⟨x1, rfl, -, -⟩ := bumped_cases hb1
      obtain ⟨r2, hs20, hb2⟩ := slot_back hs hs2
      obtain ⟨x2, rfl, -, -⟩ := bumped_cases hb2
      exact hrows.unique_tcb i j r1 r2 hij hs10 hs20 hf1 hf2
    · intro i j r1' r2' hij hs1 hs2 hl1 hl2 hp
      obtain ⟨r1, hs10, hb1⟩ := slot_back hs hs1
      obtain ⟨x1, rfl, -, -⟩ := bumped_cases hb1
      obtain ⟨r2, hs20, hb2⟩ := slot_back hs hs2
      obtain ⟨x2, rfl, -, -⟩ := bumped_cases hb2
      exact hrows.unique_listen i j r1 r2 hij hs10 hs20 hl1 hl2 hp
    · intro i r' inc ha hftw
      obtain ⟨r, x, rfl, hx, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨hst, hstart, saved, pre, prev, hsaved, hcs, hbody, hbodySeat⟩ :=
        hrows.reopen_saved_sync i r inc ha0 hftw
      exact ⟨hst, hstart, saved, pre, prev, hsaved, hcs,
        TcpLayerTopTimersTickSlot.reopenBody_now_mono hbody hx, by reopen_seat hbodySeat⟩
  · -- NotBeforeInv
    refine
      { rto_floor := ?_
        persist_floor := ?_
        persist_at_una := fun i r' inc ha => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact (hnb.persist_at_una i r inc ha0).clock_mono hs.clock_le
        time_wait_exact := ?_
        time_wait_only := ?_
        user_timeout_valid := ?_
        idle_positive_and_eligible := ?_
        idle_deadlines_exact := ?_
        rtt_min_floor := ?_
        timers_wake_eq := ?_ }
    · intro i r' inc ha hre
      obtain ⟨r, x, rfl, hx, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨t, ht, hle⟩ := hnb.rto_floor i r inc ha0 hre
      exact ⟨t, Nat.le_trans ht hx, hle⟩
    · intro i r' inc ha hre
      obtain ⟨r, x, rfl, hx, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨t, ht, hle⟩ := hnb.persist_floor i r inc ha0 hre
      exact ⟨t, Nat.le_trans ht hx, hle⟩
    · intro i r' inc ha hst
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact hnb.time_wait_exact i r inc ha0 hst
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.time_wait_only i r hsl0 hst
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.user_timeout_valid i r hsl0 hst
    · intro i r' hsl hid
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      obtain ⟨hel, t, ht, hlt⟩ := hnb.idle_positive_and_eligible i r hsl0 hid
      exact ⟨hel, t, Nat.le_trans ht hx, hlt⟩
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact i r hsl0
      exact ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl hx⟩
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.rtt_min_floor i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.timers_wake_eq i r hsl0
  · -- DueInv
    have hcl := hs.clock_le
    refine
      { owed_conn_replies := ?_
        active_open_syn_due := ?_
        ack_deadline_armed := ?_
        unacked_rto_armed := ?_
        unacked_retransmit_armed := ?_
        zwp_armed := ?_
        fin_queued_ready := fun i r' inc ha h1 h2 h3 hfree => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact hdue.fin_queued_ready i r inc ha0 h1 h2 h3 hfree
        fin_queued_progress := ?_
        unsent_progress := ?_
        pending_reset_tracked := ?_
        pending_report_pullable := ?_ }
    · intro i r' inc ha hne
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact hdue.owed_conn_replies i r inc ha0 hne
    · intro i r' inc ha hst hnx
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact (hdue.active_open_syn_due i r inc ha0 hst hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hcl _))⟩)
    · intro i r' inc idx rx ha hrx hneed hnot
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2, h3, h4⟩ := hdue.ack_deadline_armed i r inc idx rx ha0 hrx hneed hnot
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hl.sub) (fun h => Nat.le_trans h hcl)⟩)
      · exact Or.inr (Or.inr h4)
    · intro i r' inc t0 ha ht0
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed i r inc t0 ha0 ht0
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h2.clock_mono hcl))
    · intro i r' inc ha hlt
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.unacked_retransmit_armed i r inc ha0 hlt with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (h2.clock_mono hcl))
      · exact Or.inr (Or.inr h2)
    · intro i r' inc b ha hpw hbuf
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.zwp_armed i r inc b ha0 hpw hbuf
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rcases h1 he with h | h | hrt_zwp | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (h.clock_mono hcl)))
      · rcases h2 he with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (h.clock_mono hcl))
    · intro i r' inc ha hf
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.fin_queued_progress i r inc ha0 hf with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hcl _))))
    · intro i r' inc ha hft hne hbuf huna
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.unsent_progress i r inc ha0 hft hne hbuf huna with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hcl _)))
    · intro i r' hsl hre
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hdue.pending_reset_tracked i r hsl0 hre
    · intro i r' inc ha hno
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.pending_report_pullable i r inc ha0 hno
      exact ⟨h1, by rw [hs.reports_owed]; exact h2⟩

/-- `TcpTopRel` survives a step that moves only clocks and adds only events
no host reading sees. -/
theorem frame {key : Std.Array U8 32#usize} {h h' : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) (hs : Step mem s s')
    (hl : LogStep config.receive_bytes key l l')
    (hlat : s'.clock.val = (tcpHostForm config.receive_bytes key).latest l')
    (hk : Kept (tcpHostForm config.receive_bytes key) tcpReading l' h') :
    TcpTopRel mem laws config key s' l' h' := by
  obtain ⟨cs0, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (frame_with laws config hrel hreads hrows hnb hdue hs hl hlat hk).1

end frame

end TcpLayerTopCloseFrame
