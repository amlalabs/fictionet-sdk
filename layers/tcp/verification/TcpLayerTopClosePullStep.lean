import TcpLayerTopAssembly
import TcpLayerTopClosePull
import TcpLayerTopCloseReports
import TcpLayerTopCloseFrame
import TcpLayerTopCloseStale

/-! # Phase 3 (close): `Takes.pull` step (`pull_core`)

Proves the `Takes.pull` transition of `TcpLayerTopAssembly.Phase3Close` for all
valid configs, arenas, memory, and keys:

* When `s.reports_owed = false`: `pull` returns `(.Nothing, s)` with `es = []`.
* When `s.reports_owed = true` and no row has a report: `pull` steps the clock
  to `max s.clock now`, clears `reports_owed`, leaves every row unchanged
  (since `pending = true ↔ rowPendingReports ≠ [] ↔ firstReport ≠ none`), and
  logs `[.clockTick (r.clock l now)]`.
* When `s.reports_owed = true` and row `i` holds a report `rep`: `pull` steps
  the clock, takes `rep` from row `i`, keeps `reports_owed = true`, and logs
  `[.pullReport (r.clock l now) (slotRecordId i r) (tcpReportOf tr')]`.

`pull_core` proves the entire `pull_step` obligation up to the `m.refused`
continuation (which will plug in `CallsEv.upperRefusal` as soon as it lands).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec TcpLayerTopClosePull
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseReports TcpLayerTopCloseStale

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopClosePullStep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `skim` is the identity on every row of a `TcpTopRel` state -/

theorem skim_eq_self {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) {j : Usize} {o : Option (conn.Conn Bf Rn)}
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok o) :
    skim o = o := by
  cases o with
  | none => rfl
  | some r =>
    unfold skim
    by_cases hcond : r.reports.pending = true ∧ firstReport r.reports = none
    · obtain ⟨hpend, hfirst⟩ := hcond
      obtain ⟨_, _, _, hp1, -⟩ := hrel.host_queue.pending_reports_match
      have hne := (hp1 j r (slot_of_row hrel hrow)).mp hpend
      exact absurd ((firstReport_none_iff r).mp hfirst) hne
    · simp [hcond]

theorem skimmed_rows_eq {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) {t' : Rw} {lo hi : Nat}
    (hsk : Skimmed mem s.rows t' lo hi) (j : Usize) :
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  by_cases hrange : lo ≤ j.val ∧ j.val < hi
  · obtain ⟨o, hrow, -, hrow'⟩ := (hsk.2 j).1 hrange.1 hrange.2
    rw [hrow', hrow, skim_eq_self hrel hrow]
  · exact (hsk.2 j).2 hrange

/-! ## Neutral `clockTick` step when `pull_report` finds nothing -/

theorem neutral_clockTick (t : Nat) : Neutral (CallsEv.clockTick (Message := Msg) t) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem kept_clockTick (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading (l ++ [.clockTick t]) h := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  refine ⟨allowed_neutral rb key (neutral_clockTick t) rfl hlt hal, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hbe]; simp [tcpHostForm, HostCalls.form, CallsEv.below]
  · rw [List.flatMap_append, hab]; simp [tcpHostForm, HostCalls.form, CallsEv.above]
  · have hm : (tcpHostForm rb key).madeUp (l ++ [.clockTick t]) = (tcpHostForm rb key).madeUp l := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.up]
    rw [hm]; exact hu
  · have hm : (tcpHostForm rb key).madeDown (l ++ [.clockTick t]) = (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hm]; exact hd

/-! ## `RowMatchesInc` and `SlotWf` across changing only `row.reports` (preserving the typed report setting) -/

theorem rmi_reports {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : conn.Reports} (hen : ({ r with reports := rs } : conn.Conn Bf Rn).settings.reports = r.settings.reports)
    (h : RowMatchesInc lwB lwE l nm r inc) (hl : toHostLog l' = toHostLog l) :
    RowMatchesInc lwB lwE l' nm { r with reports := rs } inc where
  in_names := by rw [hl]; exact h.in_names
  not_ended := h.not_ended
  not_awaiting_rst := h.not_awaiting_rst
  not_pending_abort := h.not_pending_abort
  no_owed_rst := h.no_owed_rst
  no_abort_call := h.no_abort_call
  no_pending_obl := h.no_pending_obl
  sent_le_now := h.sent_le_now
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
  ts_sync := h.ts_sync
  settings_sync := by
    have _ := hen
    exact h.settings_sync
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

theorem slotWf_reports {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {rs : conn.Reports} (hen : ({ r with reports := rs } : conn.Conn Bf Rn).settings.reports = r.settings.reports)
    (h : SlotWf laws config cs l i r) (hl : toHostLog l' = toHostLog l) :
    SlotWf laws config cs l' i { r with reports := rs } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_, ?_⟩
  · intro hst
    obtain ⟨w, inc, h1, h2, h3⟩ := a15 hst
    exact ⟨w, inc, h1, rmi_reports hen h2 hl, h3⟩
  · intro hf
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, h2, h3⟩ := a16 hf
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, rmi_reports hen h2 hl, h3⟩

/-! ## `Kept` across `pullReport` -/

theorem kept_pullReport (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    {prs prs' : List (Nat × Report)}
    (hprs : pendingReports l = some prs)
    (rr : fictionet_interface_streams.tcp.TcpRowReport)
    (hrem : removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs')
    (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading
      (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)])
      (h ++ [.up (.record (.Report rr))]) := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  obtain ⟨h1, h2, -, h4, hicmp, hthrottle⟩ := hal
  have hhost : toHostLog (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      toHostLog l := by rw [toHostLog_append]; simp [toHostLog]
  have howed : owedState (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hpend : pendingReports (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      some prs' := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp [pendingReportsFrom, reportsStep, hrem]
  have hnd : NonDecreasing (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) := by
    have := nonDecreasing_insert (l := l) (m := [])
      (e := .pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)) (t := t)
      (by simpa using h4) rfl
      (fun x hx tx htx => Nat.le_trans (time_le_latest rb key l x hx tx htx) hlt)
      (fun x hx => by cases hx)
    simpa using this
  refine ⟨⟨?_, by rw [howed]; exact h2, ⟨prs', hpend⟩, hnd, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (HostForm.form Msg _ key 0 tcpEndpointConfig).Allowed (toHostLog _); rw [hhost]; exact h1
  · exact unmatchedIcmpOk_append hicmp (by
      intro e he t' err same
      rw [List.mem_singleton] at he
      subst e
      cases same)
  · simpa only [HostChallengeThrottleOk, hhost] using hthrottle
  · rw [List.flatMap_append, hbe, tookBelow_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow]
  · rw [List.flatMap_append, hab, tookAbove_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove]
  · have hups : ups (h ++ [.up (.record (.Report rr))]) = ups h ++ [.record (.Report rr)] := by
      simp [ups, List.filterMap_append, Ev.asUp]
    have hmade : (tcpHostForm rb key).madeUp
        (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
        (tcpHostForm rb key).madeUp l ++ [.user (tcpNameId rr.name) (.report (tcpReportOf rr.report))] := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
    rw [hups, hmade]
    exact forall₂_append hu (.cons rfl .nil)
  · have hdowns : downs (h ++ [.up (.record (.Report rr))]) = downs h := by
      simp [downs, List.filterMap_append, Ev.asDown]
    have hmade : (tcpHostForm rb key).madeDown
        (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
        (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hdowns, hmade]; exact hd

/-! ## `TcpTopRel` after `pull_report` returns `.Nothing` (clearing `reports_owed`) -/

theorem rel_pull_nothing {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {now1 : U64} {t' : Rw} {count : Usize}
    (hnow : s.clock.val ≤ now1.val)
    (hcount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hsk : Skimmed mem s.rows t' 0 count.val)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes key).latest l ≤ tEv) :
    TcpTopRel mem laws config key { s with clock := now1, rows := t', reports_owed := false }
      (l ++ [.clockTick tEv]) h := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := false }
  let l' : List (CallsEv Msg) := l ++ [.clockTick tEv]
  have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := skimmed_rows_eq hrel hsk
  have hslotIff : ∀ j r, SlotSome mem s' j r ↔ SlotSome mem s j r := by
    intro j r
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      exact ⟨n, by rw [← hsk.1]; exact hn, hj, by rw [← hrowEq j]; exact hr⟩
    · rintro ⟨n, hn, hj, hr⟩
      exact ⟨n, by rw [hsk.1]; exact hn, hj, by rw [hrowEq j]; exact hr⟩
  have hne := neutral_clockTick tEv
  have hh := toHostLog_neutral hne l []
  have ho := owedState_neutral hne l []
  have hp := pendingReports_neutral hne l []
  simp only [List.append_nil] at hh ho hp
  have hlatle : (tcpHostForm config.receive_bytes key).latest l ≤
      (tcpHostForm config.receive_bytes key).latest l' := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hlatEq : s'.clock.val = (tcpHostForm config.receive_bytes key).latest l' := by
    show now1.val = _
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    change now1.val = max ((tcpHostForm config.receive_bytes key).latest l) tEv
    omega
  have hk := kept_clockTick config.receive_bytes key hlt hrel.kept
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l' :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_drop_neutral config.receive_bytes key hne (fun _ _ h => nomatch h) hlatle
  have hnoPend : ∀ j r, SlotSome mem s' j r → r.reports.pending = false := by
    intro j r hsl
    have hsl0 := (hslotIff j r).mp hsl
    obtain ⟨n, hn, hj, hr⟩ := hsl0
    rw [hcount] at hn
    obtain rfl := Result.ok_injective hn
    obtain ⟨o, hro, hno, -⟩ := (hsk.2 j).1 (Nat.zero_le _) hj
    rw [hr] at hro
    obtain rfl := Result.ok_injective hro
    cases hp0 : r.reports.pending
    · rfl
    · have hfn := hno r rfl hp0
      obtain ⟨_, _, _, hp1, -⟩ := hrel.host_queue.pending_reports_match
      have hne0 := (hp1 j r ⟨count, hcount, hj, hr⟩).mp hp0
      exact absurd ((firstReport_none_iff r).mp hfn) hne0
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hactIff : ∀ j r inc, ActiveRowInc mem laws s' cs l' j r inc ↔
      ActiveRowInc mem laws s cs l j r inc := by
    intro j r inc
    constructor
    · rintro ⟨hsl, hst, hlast, hm⟩
      exact ⟨(hslotIff j r).mp hsl, hst, hlast, rmi_now hm hh.symm r.now (Nat.le_refl _)⟩
    · rintro ⟨hsl, hst, hlast, hm⟩
      exact ⟨(hslotIff j r).mpr hsl, hst, hlast, rmi_now hm hh r.now (Nat.le_refl _)⟩
  refine
    { kept := hk
      clock_inv := ?_
      host_queue := ?_
      witness := ⟨cs, ?_, ?_, ?_, ?_⟩
      no_wire_close := hh.symm ▸ hrel.no_wire_close
      no_rtt_cleared := hh.symm ▸ hrel.no_rtt_cleared
      open_first := hh.symm ▸ hrel.open_first }
  · refine
      { key_eq := hc.key_eq
        non_decreasing := hk.allowed.2.2.2.1
        clock_eq := hlatEq
        host_time_le := by
          rw [hh]; intro e he ta ht
          exact Nat.le_trans (hc.host_time_le e he ta ht) hnow
        owed_cap_pos := hc.owed_cap_pos
        owed_cap_ok := hc.owed_cap_ok
        owed_len_le := hc.owed_len_le
        owed_start_lt := hc.owed_start_lt
        turn_bound := fun n hn => hc.turn_bound n (hsk.1 ▸ hn)
        deferred_clock := fun hm => Nat.le_trans (hc.deferred_clock hm) hnow
        row_now_le := fun j r hsl =>
          Nat.le_trans (hc.row_now_le j r ((hslotIff j r).mp hsl)) hnow
        row_ecn_hold_clock := fun j r hsl =>
          (hc.row_ecn_hold_clock j r ((hslotIff j r).mp hsl)).clock_mono hnow
        row_fresh_isn := fun j r hsl =>
          (hc.row_fresh_isn j r ((hslotIff j r).mp hsl)).clock_mono hnow }
  · obtain ⟨ost, ho', hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    obtain ⟨prs, hp', hpnd, hp1, hp2⟩ := hq.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [ho]; exact ho', hlen, hk1, hnd,
          fun nm entry hm => by
            obtain ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl, hid, hre, hm'⟩ := hab1 nm entry hm
            exact ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslotIff i r).mpr hsl, hid, hre, hm'⟩,
          fun i r ends seqNo tos hop ts_p ts_v ts_e hsl hre =>
            hab2 i r ends seqNo tos hop ts_p ts_v ts_e ((hslotIff i r).mp hsl) hre⟩
        deferred_rows_sync := fun ⟨i, r, hsl, hst, hcold⟩ =>
          hq.deferred_rows_sync ⟨i, r, (hslotIff i r).mp hsl, hst, hcold⟩
        deferred_row_logged := fun i r hsl hst hcold =>
          hsub _ _ (hq.deferred_row_logged i r ((hslotIff i r).mp hsl) hst hcold)
        deferred_tw_live := fun i r hsl hst hcold =>
          (hq.deferred_tw_live i r ((hslotIff i r).mp hsl) hst hcold)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun _ => hnoPend
        advice_owed_sound := fun hf i r hsl => hq.advice_owed_sound hf i r ((hslotIff i r).mp hsl)
        pending_reports_match := ⟨prs, by rw [hp]; exact hp', hpnd,
          fun i r hsl => hp1 i r ((hslotIff i r).mp hsl),
          fun nm rr => by
            rw [hp2]
            constructor
            · rintro ⟨i, r, hsl, hid, hin⟩
              exact ⟨i, r, (hslotIff i r).mpr hsl, hid, hin⟩
            · rintro ⟨i, r, hsl, hid, hin⟩
              exact ⟨i, r, (hslotIff i r).mp hsl, hid, hin⟩⟩ }
  · rw [hh]; exact hreads
  · refine
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hrows.count_ok
          exact ⟨n, hsk.1.trans hn, hle⟩
        gen_mono := fun i r g hsl hnm => by
          rw [hh] at hnm; exact hrows.gen_mono i r g ((hslotIff i r).mp hsl) hnm
        cold_mask_sound := fun i r hsl =>
          hrows.cold_mask_sound i r ((hslotIff i r).mp hsl)
        live_no_reset := fun i r hsl hst =>
          hrows.live_no_reset i r ((hslotIff i r).mp hsl) hst
        live_no_close_report := fun i r hsl hst =>
          hrows.live_no_close_report i r ((hslotIff i r).mp hsl) hst
        est_fin_none := fun i r hsl =>
          hrows.est_fin_none i r ((hslotIff i r).mp hsl)
        est_recv_fin := fun i r hsl =>
          hrows.est_recv_fin i r ((hslotIff i r).mp hsl)
        rx_shift_eq := fun i r hsl =>
          hrows.rx_shift_eq i r ((hslotIff i r).mp hsl)
        retrans_limits_wf := fun i r hsl =>
          hrows.retrans_limits_wf i r ((hslotIff i r).mp hsl)
        syn_una_iss_sync := fun i r hsl hft =>
          hrows.syn_una_iss_sync i r ((hslotIff i r).mp hsl) hft
        ts_offset_sync := fun i r hsl hft =>
          hrows.ts_offset_sync i r ((hslotIff i r).mp hsl) hft
        receive_shift_sync := fun i r hsl hft =>
          hrows.receive_shift_sync i r ((hslotIff i r).mp hsl) hft
        pre_sync_clean := fun i r hsl =>
          hrows.pre_sync_clean i r ((hslotIff i r).mp hsl)
        send_max_le_buf := fun i r hsl hft =>
          hrows.send_max_le_buf i r ((hslotIff i r).mp hsl) hft
        reopen_no_syn_data := by rw [hh]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hh]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hh]; exact hrows.listen_start_clean
        slot_wf := fun i r hsl =>
          slotWf_now laws config (hrows.slot_wf i r ((hslotIff i r).mp hsl)) hh (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hnot => by
          rw [hh] at hnm
          obtain ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, hack⟩ :=
            hrows.closed_inc_ended nm hnm inc hinc (by
              rintro ⟨i, r, hsl, hst, hid, hm⟩
              exact hnot ⟨i, r, (hslotIff i r).mpr hsl, hst, hid, rmi_now hm hh r.now (Nat.le_refl _)⟩)
          refine ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, fun hrec => ?_⟩
          obtain ⟨ha, hf⟩ := hack (hrecBack hrec)
          exact ⟨ackDeadlinesOkCalls_mono hsub ha, finishedAckOkCalls_mono hsub hf⟩
        unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
          hrows.unique_tcb i j r1 r2 hij ((hslotIff i r1).mp hs1) ((hslotIff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hij hs1 hs2 =>
          hrows.unique_listen i j r1 r2 hij ((hslotIff i r1).mp hs1) ((hslotIff j r2).mp hs2)
        reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hactIff i r inc).mp ha) }
  · refine
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hactIff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hactIff i r inc).mp ha)
        persist_at_una := fun i r inc ha =>
          (hnb.persist_at_una i r inc ((hactIff i r inc).mp ha)).clock_mono hnow
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hactIff i r inc).mp ha)
        time_wait_only := fun i r hsl => hnb.time_wait_only i r ((hslotIff i r).mp hsl)
        user_timeout_valid := fun i r hsl => hnb.user_timeout_valid i r ((hslotIff i r).mp hsl)
        idle_positive_and_eligible := fun i r hsl =>
          hnb.idle_positive_and_eligible i r ((hslotIff i r).mp hsl)
        idle_deadlines_exact := fun i r hsl =>
          hnb.idle_deadlines_exact i r ((hslotIff i r).mp hsl)
        rtt_min_floor := fun i r hsl =>
          hnb.rtt_min_floor i r ((hslotIff i r).mp hsl)
        timers_wake_eq := fun i r hsl => hnb.timers_wake_eq i r ((hslotIff i r).mp hsl) }
  · refine
      { owed_conn_replies := fun i r inc ha =>
          hdue.owed_conn_replies i r inc ((hactIff i r inc).mp ha)
        active_open_syn_due := fun i r inc ha hss hnx =>
          (hdue.active_open_syn_due i r inc ((hactIff i r inc).mp ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
        ack_deadline_armed := fun i r inc idx rx ha hrx hneed hnot => by
          obtain ⟨h1, h2, h3, h4⟩ :=
            hdue.ack_deadline_armed i r inc idx rx ((hactIff i r inc).mp ha) hrx hneed hnot
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
          · exact Or.inl h4
          · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hnow)⟩)
          · exact Or.inr (Or.inr h4)
        unacked_rto_armed := fun i r inc t0 ha ht0 => by
          obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed i r inc t0 ((hactIff i r inc).mp ha) ht0
          refine ⟨h1, ?_⟩
          rcases h2 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h2.clock_mono hnow))
        unacked_retransmit_armed := fun i r inc ha hlt => by
          rcases hdue.unacked_retransmit_armed i r inc ((hactIff i r inc).mp ha) hlt with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl (h2.clock_mono hnow))
          · exact Or.inr (Or.inr h2)
        zwp_armed := fun i r inc b ha hpw hbuf => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed i r inc b ((hactIff i r inc).mp ha) hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h1 he with h | h | hrt_zwp | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (h.clock_mono hnow)))
          · rcases h2 he with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hnow))
        fin_queued_ready := fun i r inc ha =>
          hdue.fin_queued_ready i r inc ((hactIff i r inc).mp ha)
        fin_queued_progress := fun i r inc ha hf => by
          rcases hdue.fin_queued_progress i r inc ((hactIff i r inc).mp ha) hf with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _))))
        unsent_progress := fun i r inc ha hft hne hbuf huna => by
          rcases hdue.unsent_progress i r inc ((hactIff i r inc).mp ha) hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _)))
        pending_reset_tracked := fun i r hsl =>
          hdue.pending_reset_tracked i r ((hslotIff i r).mp hsl)
        pending_report_pullable := fun i r inc ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-! ## `TcpTopRel` after `pull_report` hands up a report from slot `i` -/

theorem rel_pull_up {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {now1 : U64} {t' tr : Rw} {i : Usize} {r : conn.Conn Bf Rn}
    {rep : conn.Report} {rs : conn.Reports}
    {tr' : fictionet_interface_streams.tcp.TcpReport}
    (hnow : s.clock.val ≤ now1.val)
    (hsk : Skimmed mem s.rows tr 0 i.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some r))
    (hpend : r.reports.pending = true)
    (htake : conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (some rep, { r with reports := rs }))
    (hct : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count tr)
    (hrows' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row tr j)
    (htr : tcp_report_of rep = ok tr')
    (hsro : s.reports_owed = true)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes key).latest l ≤ tEv) :
    let rr : fictionet_interface_streams.tcp.TcpRowReport :=
      { «name» := { row := i, generation := r.generation }, report := tr' }
    ∃ prs prs', pendingReports l = some prs ∧ NoDupSlot prs ∧
      removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs' ∧
      TcpTopRel mem laws config key { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)])
        (h ++ [.up (.record (.Report rr))]) := by
  let rr : fictionet_interface_streams.tcp.TcpRowReport :=
    { «name» := { row := i, generation := r.generation }, report := tr' }
  let s' : Tcp M Bf Rn Rw Ow :=
    { s with clock := now1, rows := t', reports_owed := s.reports_owed }
  let l' : List (CallsEv Msg) :=
    l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)]
  have hcountEq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hct.trans hsk.1
  have htrEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row tr j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := skimmed_rows_eq hrel hsk
  have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j => by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _
    rw [hrows' j, htrEq j]
  obtain ⟨hen, hlist, hnotmem, hpendRs⟩ := take_report_pending
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r rep rs tr' hpend htake htr
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hrel.host_queue.pending_reports_match
  have hndSlot : NoDupSlot prs := noDupSlot_of_pending_match hpnd hp2
  have hslI : SlotSome mem s i r := slot_of_row hrel hrow
  have hmemPrs : (tcpNameId rr.name, tcpReportOf rr.report) ∈ prs := by
    rw [hp2]
    exact ⟨i, r, hslI, rfl, by rw [hlist]; exact List.mem_cons_self⟩
  obtain ⟨prs', hrem, -⟩ := removeReport_of_mem hmemPrs
  obtain ⟨hpnd', hprs'Mem⟩ := removeReport_nodup hpnd hrem
  refine ⟨prs, prs', hprs, hndSlot, hrem, ?_⟩
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = i ∧ r' = { r with reports := rs }) ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hr⟩
    rw [hrowEq j] at hr
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hr)).symm⟩
    · simp only [hji, ↓reduceIte] at hr
      exact Or.inr ⟨hji, n, by rw [← hcountEq]; exact hn, hj, hr⟩
  have hslotFwd : ∀ j r0, SlotSome mem s j r0 →
      (j = i ∧ r0 = r ∧ SlotSome mem s' i { r with reports := rs }) ∨
      (j ≠ i ∧ SlotSome mem s' j r0) := by
    rintro j r0 ⟨n, hn, hj, hr⟩
    by_cases hji : j = i
    · subst hji
      rw [hrow] at hr
      obtain rfl := Option.some.inj (Result.ok_injective hr)
      exact Or.inl ⟨rfl, rfl, n, by rw [hcountEq]; exact hn, hj, by rw [hrowEq j]; simp⟩
    · exact Or.inr ⟨hji, n, by rw [hcountEq]; exact hn, hj, by rw [hrowEq j]; simp [hji, hr]⟩
  have hhost : toHostLog l' = toHostLog l := by rw [toHostLog_append]; simp [toHostLog]
  have howed : owedState l' = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hpendL' : pendingReports l' = some prs' := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp [pendingReportsFrom, reportsStep, hrem]
  have hlatEq : s'.clock.val = (tcpHostForm config.receive_bytes key).latest l' := by
    show now1.val = _
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    change now1.val = max ((tcpHostForm config.receive_bytes key).latest l) tEv
    omega
  have hk := kept_pullReport config.receive_bytes key hprs rr hrem hlt hrel.kept
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l' :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    intro hrec
    have hle' : tEv ≤ (tcpHostForm config.receive_bytes key).latest l' := by
      rw [TcpLayerTopCloseLog.latest_append, latest_single]; exact Nat.le_max_right _ _
    exact recoverable_drop_pullReport config.receive_bytes key hlt hle' hrec
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hactBack : ∀ j r' inc, ActiveRowInc mem laws s' cs l' j r' inc →
      (j = i ∧ r' = { r with reports := rs } ∧ ActiveRowInc mem laws s cs l i r inc) ∨
      (j ≠ i ∧ ActiveRowInc mem laws s cs l j r' inc) := by
    rintro j r' inc ⟨hsl, hst, hlast, hm⟩
    rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hne, hsl0⟩
    · subst j; subst r'
      have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r) r inc :=
        rmi_reports (r := { r with reports := rs }) (rs := r.reports) hen.symm hm hhost.symm
      exact Or.inl ⟨rfl, rfl, hslI, hst, hlast, hm0⟩
    · exact Or.inr ⟨hne, hsl0, hst, hlast, rmi_now hm hhost.symm r'.now (Nat.le_refl _)⟩
  refine
    { kept := hk
      clock_inv := ?_
      host_queue := ?_
      witness := ⟨cs, ?_, ?_, ?_, ?_⟩
      no_wire_close := hhost.symm ▸ hrel.no_wire_close
      no_rtt_cleared := hhost.symm ▸ hrel.no_rtt_cleared
      open_first := hhost.symm ▸ hrel.open_first }
  · refine
      { key_eq := hc.key_eq
        non_decreasing := hk.allowed.2.2.2.1
        clock_eq := hlatEq
        host_time_le := by
          rw [hhost]; intro e he ta ht
          exact Nat.le_trans (hc.host_time_le e he ta ht) hnow
        owed_cap_pos := hc.owed_cap_pos
        owed_cap_ok := hc.owed_cap_ok
        owed_len_le := hc.owed_len_le
        owed_start_lt := hc.owed_start_lt
        turn_bound := fun n hn => hc.turn_bound n (hcountEq ▸ hn)
        deferred_clock := fun hm => Nat.le_trans (hc.deferred_clock hm) hnow
        row_now_le := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact Nat.le_trans (hc.row_now_le i r hslI) hnow
          · exact Nat.le_trans (hc.row_now_le j r' hsl0) hnow
        row_ecn_hold_clock := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
          · exact (hc.row_ecn_hold_clock _ r hslI).clock_mono hnow
          · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hnow
        row_fresh_isn := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
          · exact (hc.row_fresh_isn _ r hslI).clock_mono hnow
          · exact (hc.row_fresh_isn j r' previous).clock_mono hnow }
  · obtain ⟨ost, ho', hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    refine
      { owed_match := ⟨ost, by rw [howed]; exact ho', hlen, hk1, hnd,
          fun nm entry hm => by
            obtain ⟨j, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl, hid, hre, hm'⟩ := hab1 nm entry hm
            rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
            · subst j; subst r0
              exact ⟨i, { r with reports := rs }, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl', hid, hre, hm'⟩
            · exact ⟨j, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl', hid, hre, hm'⟩,
          fun j r' ends seqNo tos hop ts_p ts_v ts_e hsl hre => by
            rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
            · subst j; subst r'; exact hab2 i r ends seqNo tos hop ts_p ts_v ts_e hslI hre
            · exact hab2 j r' ends seqNo tos hop ts_p ts_v ts_e hsl0 hre⟩
        deferred_rows_sync := fun ⟨j, r', hsl, hst, hcold⟩ => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hq.deferred_rows_sync ⟨i, r, hslI, hst, hcold⟩
          · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst, hcold⟩
        deferred_row_logged := fun j r' hsl hst hcold => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hsub _ _ (hq.deferred_row_logged i r hslI hst hcold)
          · exact hsub _ _ (hq.deferred_row_logged j r' hsl0 hst hcold)
        deferred_tw_live := fun j r' hsl hst hcold => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact (hq.deferred_tw_live i r hslI hst hcold)
          · deferred_tw (hq.deferred_tw_live j r' hsl0 hst hcold)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun hfalse => by rw [hsro] at hfalse; cases hfalse
        advice_owed_sound := fun hf j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hq.advice_owed_sound hf i r hslI
          · exact hq.advice_owed_sound hf j r' hsl0
        pending_reports_match := ⟨prs', hpendL', hpnd', ?_, ?_⟩ }
    · intro j r' hsl
      rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
      · subst j; subst r'; exact hpendRs
      · exact hp1 j r' hsl0
    · intro nm rep0
      rw [hprs'Mem (nm, rep0), hp2]
      constructor
      · rintro ⟨⟨j, r0, hsl, hid, hin⟩, hne⟩
        rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
        · subst j; subst r0
          refine ⟨i, { r with reports := rs }, hsl', hid, ?_⟩
          rw [hlist, List.mem_cons] at hin
          rcases hin with rfl | hin
          · exact absurd (show (nm, tcpReportOf tr') = (tcpNameId rr.name, tcpReportOf rr.report)
              from Prod.ext hid.symm rfl) hne
          · exact hin
        · exact ⟨j, r0, hsl', hid, hin⟩
      · rintro ⟨j, r', hsl, hid, hin⟩
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hji, hsl0⟩
        · subst j; subst r'
          refine ⟨⟨i, r, hslI, hid, by rw [hlist]; exact List.mem_cons_of_mem _ hin⟩, ?_⟩
          intro heq
          obtain ⟨-, hrep⟩ := Prod.mk.inj heq
          subst hrep
          exact hnotmem hin
        · refine ⟨⟨j, r', hsl0, hid, hin⟩, ?_⟩
          intro heq
          obtain ⟨hnm, -⟩ := Prod.mk.inj heq
          have hname := tcpNameId_inj (hid.trans hnm)
          exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
  · rw [hhost]; exact hreads
  · refine
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hrows.count_ok
          exact ⟨n, hcountEq.trans hn, hle⟩
        gen_mono := fun j r' g hsl hnm => by
          rw [hhost] at hnm
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.gen_mono i r g hslI hnm
          · exact hrows.gen_mono j r' g hsl0 hnm
        cold_mask_sound := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.cold_mask_sound i r hslI
          · exact hrows.cold_mask_sound j r' hsl0
        live_no_reset := fun j r' hsl hst => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.live_no_reset i r hslI hst
          · exact hrows.live_no_reset j r' hsl0 hst
        live_no_close_report := fun j r' hsl hst => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'
            have hcl0 := hrows.live_no_close_report i r hslI hst
            unfold conn.Conn.take_report conn.Conn.refresh_has_report at htake
            cases hu : r.reports.urgent <;> cases hi : r.reports.icmp.active <;>
              cases hr : r.reports.r1 <;> by_cases ha : 0 < r.reports.abandoned.val <;>
              simp [hpend, hcl0, hu, hi, hr, ha] at htake
            all_goals (obtain ⟨-, hceq⟩ := htake; exact (congrArg (fun x => x.close) hceq).symm)
          · exact hrows.live_no_close_report j r' hsl0 hst
        est_fin_none := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.est_fin_none i r hslI
          · exact hrows.est_fin_none j r' hsl0
        est_recv_fin := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.est_recv_fin i r hslI
          · exact hrows.est_recv_fin j r' hsl0
        rx_shift_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.rx_shift_eq i r hslI
          · exact hrows.rx_shift_eq j r' hsl0
        retrans_limits_wf := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.retrans_limits_wf i r hslI
          · exact hrows.retrans_limits_wf j r' hsl0
        syn_una_iss_sync := fun j r' hsl hft => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.syn_una_iss_sync i r hslI hft
          · exact hrows.syn_una_iss_sync j r' hsl0 hft
        ts_offset_sync := fun j r' hsl hft => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.ts_offset_sync i r hslI hft
          · exact hrows.ts_offset_sync j r' hsl0 hft
        receive_shift_sync := fun j r' hsl hft => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.receive_shift_sync i r hslI hft
          · exact hrows.receive_shift_sync j r' hsl0 hft
        pre_sync_clean := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.pre_sync_clean i r hslI
          · exact hrows.pre_sync_clean j r' hsl0
        send_max_le_buf := fun j r' hsl hft => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hrows.send_max_le_buf i r hslI hft
          · exact hrows.send_max_le_buf j r' hsl0 hft
        reopen_no_syn_data := by rw [hhost]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hhost]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hhost]; exact hrows.listen_start_clean
        slot_wf := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact slotWf_reports hen (hrows.slot_wf i r hslI) hhost
          · exact slotWf_now laws config (hrows.slot_wf j r' hsl0) hhost (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hnot => by
          rw [hhost] at hnm
          obtain ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, hack⟩ :=
            hrows.closed_inc_ended nm hnm inc hinc (by
              rintro ⟨j, r0, hsl, hst, hid, hm⟩
              rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
              · subst j; subst r0
                exact hnot ⟨i, { r with reports := rs }, hsl', hst, hid,
                  rmi_reports hen hm hhost⟩
              · exact hnot ⟨j, r0, hsl', hst, hid, rmi_now hm hhost r0.now (Nat.le_refl _)⟩)
          refine ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, fun hrec => ?_⟩
          obtain ⟨ha, hf⟩ := hack (hrecBack hrec)
          exact ⟨ackDeadlinesOkCalls_mono hsub ha, finishedAckOkCalls_mono hsub hf⟩
        unique_tcb := fun j k r1 r2 hjk hs1 hs2 hf1 hf2 => by
          rcases hslotBack j r1 hs1 with ⟨hji, hr1⟩ | ⟨-, hs10⟩ <;>
          rcases hslotBack k r2 hs2 with ⟨hki, hr2⟩ | ⟨-, hs20⟩
          · subst j; subst k; exact absurd rfl hjk
          · subst j; subst r1; exact hrows.unique_tcb i k r r2 hjk hslI hs20 hf1 hf2
          · subst k; subst r2; exact hrows.unique_tcb j i r1 r hjk hs10 hslI hf1 hf2
          · exact hrows.unique_tcb j k r1 r2 hjk hs10 hs20 hf1 hf2
        unique_listen := fun j k r1 r2 hjk hs1 hs2 hl1 hl2 hp' => by
          rcases hslotBack j r1 hs1 with ⟨hji, hr1⟩ | ⟨-, hs10⟩ <;>
          rcases hslotBack k r2 hs2 with ⟨hki, hr2⟩ | ⟨-, hs20⟩
          · subst j; subst k; exact absurd rfl hjk
          · subst j; subst r1; exact hrows.unique_listen i k r r2 hjk hslI hs20 hl1 hl2 hp'
          · subst k; subst r2; exact hrows.unique_listen j i r1 r hjk hs10 hslI hl1 hl2 hp'
          · exact hrows.unique_listen j k r1 r2 hjk hs10 hs20 hl1 hl2 hp'
        reopen_saved_sync := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hrows.reopen_saved_sync i r inc ha0
          · exact hrows.reopen_saved_sync j r' inc ha0 }
  · refine
      { rto_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.rto_floor i r inc ha0
          · exact hnb.rto_floor j r' inc ha0
        persist_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.persist_floor i r inc ha0
          · exact hnb.persist_floor j r' inc ha0
        persist_at_una := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact (hnb.persist_at_una i r inc ha0).clock_mono hnow
          · exact (hnb.persist_at_una j r' inc ha0).clock_mono hnow
        time_wait_exact := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.time_wait_exact i r inc ha0
          · exact hnb.time_wait_exact j r' inc ha0
        time_wait_only := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.time_wait_only i r hslI
          · exact hnb.time_wait_only j r' hsl0
        user_timeout_valid := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.user_timeout_valid i r hslI
          · exact hnb.user_timeout_valid j r' hsl0
        idle_positive_and_eligible := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.idle_positive_and_eligible i r hslI
          · exact hnb.idle_positive_and_eligible j r' hsl0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.idle_deadlines_exact i r hslI
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.rtt_min_floor i r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.timers_wake_eq i r hslI
          · exact hnb.timers_wake_eq j r' hsl0 }
  · refine
      { owed_conn_replies := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hdue.owed_conn_replies i r inc ha0
          · exact hdue.owed_conn_replies j r' inc ha0
        active_open_syn_due := fun j r' inc ha hss hnx => by
          have h0 : RowReadyOrDeferred r' ∨ (r'.send.una.val < r'.send.max.val ∧
              (r'.timers.retransmit ≠ seq.FAR ∨
                seq.FAR.val ≤ s.clock.val + max 1000 r'.rtt.rto.val)) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.active_open_syn_due i r inc ha0 hss hnx
            · exact hdue.active_open_syn_due j r' inc ha0 hss hnx
          exact (h0).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
          have h4' : r'.state ≠ .Closed ∧ r'.state ≠ .Listen ∧ r'.state ≠ .SynSent ∧
              ((r'.ack_owed = true ∧ r'.owes = true) ∨
               (r'.ack_owed = true ∧ (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
                 (AckDeferredBelow l (slotRecordId j r') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
               (r'.timers.ack ≠ seq.FAR ∧ r'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.ack_deadline_armed i r inc idx rx ha0 hrx hneed hnot
            · exact hdue.ack_deadline_armed j r' inc idx rx ha0 hrx hneed hnot
          obtain ⟨h1, h2, h3, h4⟩ := h4'
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
          · exact Or.inl h4
          · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hnow)⟩)
          · exact Or.inr (Or.inr h4)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          have h0 : r'.send.una.val < r'.send.max.val ∧
              (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
                RtoProgressClock r' s.clock) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unacked_rto_armed i r inc t0 ha0 ht0
            · exact hdue.unacked_rto_armed j r' inc t0 ha0 ht0
          refine ⟨h0.1, ?_⟩
          rcases h0.2 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h2.clock_mono hnow))
        unacked_retransmit_armed := fun j r' inc ha hlt => by
          have h0 : r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s.clock ∨
              r'.state = .Listen := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unacked_retransmit_armed i r inc ha0 hlt
            · exact hdue.unacked_retransmit_armed j r' inc ha0 hlt
          rcases h0 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl (h2.clock_mono hnow))
          · exact Or.inr (Or.inr h2)
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          have h0 :
              (r'.send.una = r'.send.next →
                RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
                  (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
                  RtoProgressClock r' s.clock) ∧
              (r'.send.una.val < r'.send.next.val →
                RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
                  RtoProgressClock r' s.clock) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.zwp_armed i r inc b ha0 hpw hbuf
            · exact hdue.zwp_armed j r' inc b ha0 hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h0.1 he with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (h.clock_mono hnow)))
          · rcases h0.2 he with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hnow))
        fin_queued_ready := fun j r' inc ha h1 h2 h3 hfree => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hdue.fin_queued_ready i r inc ha0 h1 h2 h3 hfree
          · exact hdue.fin_queued_ready j r' inc ha0 h1 h2 h3 hfree
        fin_queued_progress := fun j r' inc ha hf => by
          have h0 : RowReadyOrDeferred r' ∨ r'.send.una.val < r'.send.max.val ∨
              TcpLayerTopInv.QueuedOutputTimer r' s.clock := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.fin_queued_progress i r inc ha0 hf
            · exact hdue.fin_queued_progress j r' inc ha0 hf
          rcases h0 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          have h0 : RowReadyOrDeferred r' ∨ TcpLayerTopInv.QueuedOutputTimer r' s.clock := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unsent_progress i r inc ha0 hft hne hbuf huna
            · exact hdue.unsent_progress j r' inc ha0 hft hne hbuf huna
          rcases h0 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _)))
        pending_reset_tracked := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hdue.pending_reset_tracked i r hslI
          · exact hdue.pending_reset_tracked j r' hsl0
        pending_report_pullable := fun j r' inc ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-! ## Master `pull_core` theorem -/

/-- A pending row report makes the actual pull return an upward item. -/
theorem pull_up_of_pending_report
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn} (now : U64)
    (slot : TcpLayerTopInv.SlotSome mem s i row) (owed : s.reports_owed = true)
    (pending : row.reports.pending = true) (report : firstReport row.reports ≠ none) :
    ∃ item after, (TcpLayerTopInv.tcpTakes mem).pull s now = ok (.Up item, after) := by
  obtain ⟨count, counted, bound, observed⟩ := slot
  let clocked : Tcp M Bf Rn Rw Ow := if s.clock.val < now.val then { s with clock := now } else s
  have table : clocked.rows = s.rows := by unfold clocked; split <;> rfl
  obtain ⟨result, updated, flag, pulled, outcome⟩ :=
    pull_report_spec mem rows clocked count (by rw [table]; exact counted)
  rcases outcome with ⟨_, _, skimmed⟩ |
    ⟨j, foundRow, _, _, _, _, _, _, _, _, _, _, _, _, _, translated, _, rfl⟩
  · obtain ⟨found, read, noReport, _⟩ := (skimmed.2 i).1 (Nat.zero_le _) bound
    rw [table, observed] at read
    exact (report (noReport row (TcpLayerScoreboard.ok_inj read).symm pending)).elim
  · refine ⟨.Report { «name» := { row := j, generation := foundRow.generation }, report := translated },
      { clocked with rows := updated, reports_owed := flag }, ?_⟩
    show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = _
    rw [takes_pull_spec, ite_eq_left owed]
    exact pulled

#print axioms pull_up_of_pending_report

theorem pull_core {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hrel : TcpTopRel mem laws config key s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  dsimp only
  have hspec := takes_pull_spec mem s now
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    refine ⟨.Nothing, s, [], hspec, ?_, ?_, fun hrec => by simpa using hrec⟩
    · simpa [pulled] using hrel
    · intro e he; cases he
  · obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
    obtain ⟨count, hcount, -⟩ := hrows.count_ok
    let now1 : U64 := if s.clock.val < now.val then now else s.clock
    have hnow1Val : now1.val = max s.clock.val now.val := by
      dsimp only [now1]; split <;> omega
    have hnow1Clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hnow1Val, hrel.clock_inv.clock_eq]
      change max ((tcpHostForm config.receive_bytes key).latest l) now.val =
        max now.val ((tcpHostForm config.receive_bytes key).latest l)
      omega
    have hnowLe : s.clock.val ≤ now1.val := by omega
    have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ now1.val := by
      rw [← hrel.clock_inv.clock_eq]; exact hnowLe
    have hs1 : (if s.clock.val < now.val then { s with clock := now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split <;> rfl
    rw [hs1] at hspec
    have hif : (if s.reports_owed = true then Tcp.pull_report mem { s with clock := now1 }
        else ok (.Nothing, s)) = Tcp.pull_report mem { s with clock := now1 } := by
      rw [hro]; rfl
    rw [hif] at hspec
    obtain ⟨p, t', b', hpr, hout⟩ := pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · -- Nothing left: clear `reports_owed`, log `clockTick`
      refine ⟨.Nothing, { s with clock := now1, rows := t', reports_owed := false },
        [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)],
        hspec, ?_, ?_, ?_⟩
      · simpa [pulled] using
          rel_pull_nothing hrel hnowLe hcount hsk _ hnow1Clk.symm (hnow1Clk ▸ hlt)
      · intro e he t' ht'
        rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact onTime_neutral config.receive_bytes key (neutral_clockTick _) rfl (hnow1Clk ▸ hlt)
    · -- Report found on row `i`: hand up and log `pullReport`
      let rr : fictionet_interface_streams.tcp.TcpRowReport :=
        { «name» := { row := i, generation := r0.generation }, report := tr' }
      obtain ⟨prs, prs', hprs, hndSlot, hrem, hrel'⟩ :=
        rel_pull_up hrel hnowLe hsk hrow hpend htake hct hrows' htr hro
          ((tcpHostForm config.receive_bytes key).clock l now) hnow1Clk.symm (hnow1Clk ▸ hlt)
      refine ⟨.Up (.Report rr), { s with clock := now1, rows := t', reports_owed := s.reports_owed },
        [.pullReport ((tcpHostForm config.receive_bytes key).clock l now)
          (tcpNameId rr.name) (tcpReportOf rr.report)],
        ?_, hrel', ?_, ?_⟩
      · simpa [hro] using hspec
      · intro e he t' ht'
        rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact onTime_pullReport config.receive_bytes key hprs hndSlot hrem (hnow1Clk ▸ hlt)

/-! ## Complete `Phase3Close.pull_step` (including `Takes.refused` via `CallsEv.upperRefusal`) -/

private theorem neutral_upperRefusal (t : Nat) : Neutral (.upperRefusal t) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

private theorem kept_upperRefusal (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (why : Ur) (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading (l ++ [.upperRefusal t]) (h ++ [.above (.refusal why)]) := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  refine ⟨allowed_neutral rb key (neutral_upperRefusal t) rfl hlt hal, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hbe, tookBelow_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow]
  · rw [List.flatMap_append, hab, tookAbove_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, tcpReading]
  · have hups : ups (h ++ [.above (.refusal why)]) = ups h := by
      simp [ups, List.filterMap_append, Ev.asUp]
    have hmade : (tcpHostForm rb key).madeUp (l ++ [.upperRefusal t]) =
        (tcpHostForm rb key).madeUp l := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.up]
    rw [hups, hmade]; exact hu
  · have hdowns : downs (h ++ [.above (.refusal why)]) = downs h := by
      simp [downs, List.filterMap_append, Ev.asDown]
    have hmade : (tcpHostForm rb key).madeDown (l ++ [.upperRefusal t]) =
        (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hdowns, hmade]; exact hd

private theorem step_refl {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) :
    Step mem s s where
  key := rfl
  owed := rfl
  owed_len := rfl
  owed_start := rfl
  turn := rfl
  deferred_mask := rfl
  deferred_at := rfl
  reports_owed := rfl
  advice_owed := rfl
  clock_le := Nat.le_refl _
  count := rfl
  back := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
    hrel.clock_inv.row_now_le j r (by
      obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
      obtain ⟨n, hn, -⟩ := hrows.count_ok
      refine ⟨n, hn, ?_, hr⟩
      by_contra hlt
      have h0 := laws.rows.2.2.1 s.rows n j hn (by omega)
      rw [hr] at h0
      exact absurd (Result.ok_injective h0) (by simp))⟩
  fwd := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
    hrel.clock_inv.row_now_le j r (by
      obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
      obtain ⟨n, hn, -⟩ := hrows.count_ok
      refine ⟨n, hn, ?_, hr⟩
      by_contra hlt
      have h0 := laws.rows.2.2.1 s.rows n j hn (by omega)
      rw [hr] at h0
      exact absurd (Result.ok_injective h0) (by simp))⟩

/-- **Phase 3, Field 1 (`pull_step`)**: complete `Takes.pull` + `Takes.refused`
proof for `TcpLayerTopAssembly.Phase3Close.pull_step`, over all valid configs,
arenas, memory, and keys. -/
theorem pull_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hrel : TcpTopRel mem laws config key s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨p, s', es, hpull, hrel', hat, hot⟩ := pull_core now hrel
  refine ⟨p, s', es, hpull, hrel', hat, hot, ?_⟩
  intro x hp why _
  subst hp
  let t' := (tcpHostForm config.receive_bytes key).clock (l ++ es) now
  have hlt : (tcpHostForm config.receive_bytes key).latest (l ++ es) ≤ t' := Nat.le_max_right _ _
  have hne := neutral_upperRefusal t'
  have hh := toHostLog_neutral hne (l ++ es) []
  have ho := owedState_neutral hne (l ++ es) []
  have hp' := pendingReports_neutral hne (l ++ es) []
  simp only [List.append_nil] at hh ho hp'
  have hlatle : (tcpHostForm config.receive_bytes key).latest (l ++ es) ≤
      (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [.upperRefusal t']) := by
    rw [TcpLayerTopCloseLog.latest_append _ _ (l ++ es) [.upperRefusal t']]
    exact Nat.le_max_left _ _
  have hclk_eq : s'.clock.val =
      (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [.upperRefusal t']) := by
    have hnow_le : now.val ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es) := by
      have hes_ne : es ≠ [] := by
        intro hnil
        have hku := hrel'.kept.up
        have hku0 := hrel.kept.up
        rw [hnil, List.append_nil] at hku
        have hlen1 := hku.length_eq
        have hlen0 := hku0.length_eq
        simp [pulled, ups, List.filterMap_append, Ev.asUp] at hlen0 hlen1
        omega
      cases hes : es with
      | nil => exact absurd hes hes_ne
      | cons e0 rest =>
        have hmem : e0 ∈ es := by rw [hes]; exact List.mem_cons_self ..
        have hsome : ∃ t0, e0.time = some t0 := by
          cases e0 with
          | host hev =>
            cases hev with
            | conn _ tx =>
              cases hx : tx.ev with
              | entry e => exact ⟨e.time, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
              | dropped t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
              | reset t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
            | _ => exact ⟨_, rfl⟩
          | _ => exact ⟨_, rfl⟩
        obtain ⟨t0, ht0⟩ := hsome
        have ht0eq : t0 = (tcpHostForm config.receive_bytes key).clock l now := hat e0 hmem t0 ht0
        have hle0 := time_le_latest config.receive_bytes key (l ++ es) e0
          (List.mem_append_right _ hmem) t0 ht0
        rw [ht0eq, hes] at hle0
        exact Nat.le_trans (Nat.le_max_left now.val _) hle0
    have ht'_eq : t' = (tcpHostForm config.receive_bytes key).latest (l ++ es) := by
      dsimp only [t', Machines.Rfc.clock]; omega
    rw [TcpLayerTopCloseLog.latest_append _ _ (l ++ es) [.upperRefusal t'], latest_single]
    change s'.clock.val = max ((tcpHostForm config.receive_bytes key).latest (l ++ es)) t'
    rw [hrel'.clock_inv.clock_eq, ht'_eq, Nat.max_self]
  have hk' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      (l ++ es ++ [.upperRefusal t']) (h ++ [.up (.record x), .above (.refusal why)]) := by
    have h1 := kept_upperRefusal config.receive_bytes key why hlt hrel'.kept
    simpa [pulled, List.append_assoc] using h1
  refine ⟨s', [.upperRefusal t'], rfl, ?_, ?_, ?_⟩
  · exact frame laws config hrel' (step_refl hrel')
      ⟨hh, ho, hp', fun _ _ hx => List.mem_append_left _ hx, hk'.allowed.2.2.2.1,
        fun hrec => recoverable_drop_neutral config.receive_bytes key hne
          (fun _ _ h => nomatch h) hlatle hrec⟩
      hclk_eq hk'
  · intro e he t0 ht0
    rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · exact onTime_neutral config.receive_bytes key hne rfl hlt

end TcpLayerTopClosePullStep

#print axioms TcpLayerTopClosePullStep.pull_core
#print axioms TcpLayerTopClosePullStep.pull_step
