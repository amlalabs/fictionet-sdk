import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopHandshakeHostLog
import TcpLayerDispatch
import TcpProtoSpec.WireRoundTrip

/-! # Phase 1 (`Handshake`) transport dispatch: `held` bridge, `Closed`, `Listen` non-SYN, and `Untaken`

Provides:
* Exact bijection between `HostForm.held cs (toHostLog l)` and `SlotSome` (`mem_held_tcbs_iff`,
  `mem_held_listening_iff`, `recordAt_listen`, `recordAt_tcb`).
* Reset reply encoder (`build_owed_reset_seg`, `build_closed_rst_ok`, `build_listen_rst_ok`)
  constructing `(r, bs)` via `WireRoundTrip.encode` + `encode_encodes` without invoking
  `Tcp.write_reset`.
* Shared `step_host_reply_owe` stepper for `.closedOwe` and `.listenOwe` against `Tcp.owe_with`.
* Complete `ArriveObl` proofs for:
  - `arrive_transport_closed` (unmatched segment when `s.owed_len < cap`),
  - `arrive_transport_listen_non_syn` (LISTEN row receiving RST, ACK, or non-SYN),
  - `arrive_transport_untaken` (`s.owed_len = cap`, unmatched or `row_would_owe_reset = true`,
    discharging `ArriveObl`'s right disjunct via `OwesPrepare` + `controlOnly` + `[.clockTick t]`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers (`current_snoc_end`, `recordAt_snoc_non_conn`, `latest_append_eq_clock`, `tcpRowsEquiv_trans`, `tcpTopRel_of_owed_view_eq`) -/

private theorem current_snoc_end {M : Type} (cs : List (Inc M)) (inc : Inc M) :
    current (cs ++ [inc]) (totalOwn (cs ++ [inc])) = some (inc, inc.log) := by
  rw [totalOwn_append, current_append_right cs [inc] (by simp) (Nat.le_add_right _ _)]
  simp [totalOwn, current, List.take_length, Conn.log]

private theorem recordAt_snoc_non_conn (cs : Nat → List (Inc Msg)) (pre : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) :
    HostForm.recordAt cs (pre ++ [he]) nm = HostForm.recordAt cs pre nm := by
  simpa using recordAt_insert_non_conn cs pre [] he hnc nm

private theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max now.val (r.latest l)) = max now.val (r.latest l)
  omega

private theorem tcpRowsEquiv_trans {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s1 s2 s3 : Tcp M Bf Rn Rw Ow}
    (h12 : TcpRowsEquiv mem s1 s2) (h23 : TcpRowsEquiv mem s2 s3) :
    TcpRowsEquiv mem s1 s3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h12
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h23
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12,
    fun j => (a13 j).trans (b13 j)⟩

private theorem tcpTopRel_of_owed_view_eq {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hview : (owedLaw laws).view s0.owed = (owedLaw laws).view s.owed)
    (hstart : s0.owed_start = s.owed_start) (hlen : s0.owed_len = s.owed_len)
    (hkey : s0.key = s.key) (hturn : s0.turn = s.turn)
    (hrep : s0.reports_owed = s.reports_owed)
    (hdm : s0.deferred_mask = s.deferred_mask) (hda : s0.deferred_at = s.deferred_at)
    (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hRel : TcpTopRel mem laws config key s l h) :
    TcpTopRel mem laws config key s0 l h := by
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := fun i r => by
    simp only [SlotSome, hcnt, hrow]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s0 cs l i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨(hslot_iff i row).mp h1, h2, h3, h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s0 l nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, h4⟩
  refine
    { kept := hRel.kept
      clock_inv :=
        { key_eq := by rw [hkey]; exact hRel.clock_inv.key_eq
          non_decreasing := hRel.clock_inv.non_decreasing
          clock_eq := by rw [hclk]; exact hRel.clock_inv.clock_eq
          host_time_le := by rw [hclk]; exact hRel.clock_inv.host_time_le
          owed_cap_pos := by rw [hview]; exact hRel.clock_inv.owed_cap_pos
          owed_cap_ok := by rw [hview]; exact hRel.clock_inv.owed_cap_ok
          owed_len_le := by rw [hlen, hview]; exact hRel.clock_inv.owed_len_le
          owed_start_lt := by rw [hstart, hview]; exact hRel.clock_inv.owed_start_lt
          turn_bound := fun n hn => by rw [hturn]; exact hRel.clock_inv.turn_bound n (by rwa [← hcnt])
          deferred_clock := by rw [hdm, hda, hclk]; exact hRel.clock_inv.deferred_clock
          row_now_le := fun i row hs => by rw [hclk]; exact hRel.clock_inv.row_now_le i row ((hslot_iff i row).mp hs) }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
            exact ⟨ost, host, by rw [hlen]; exact hl,
              fun k hk => by rw [hview, hstart]; exact hg k (by rwa [← hlen]),
              hnd,
              fun nm e hm => let ⟨i, r, en, sq, ts, hp, hs, hi, hr, hm'⟩ := hab1 nm e hm
                ⟨i, r, en, sq, ts, hp, (hslot_iff i r).mpr hs, hi, hr, hm'⟩,
              fun i r en sq ts hp hs hr => hab2 i r en sq ts hp ((hslot_iff i r).mp hs) hr⟩
          deferred_rows_sync := fun ⟨i, r, hs, hne, hcd⟩ => by
            rw [hdm]; exact hRel.host_queue.deferred_rows_sync ⟨i, r, (hslot_iff i r).mp hs, hne, hcd⟩
          deferred_row_logged := fun i r hs hne hcd => by
            rw [hda]; exact hRel.host_queue.deferred_row_logged i r ((hslot_iff i r).mp hs) hne hcd
          deferred_owed_imp := by rw [hdm, hlen]; exact hRel.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [hdm]; exact hRel.host_queue.deferred_mask_bits
          deferred_at_far := by rw [hdm, hda]; exact hRel.host_queue.deferred_at_far
          reports_owed_sound := fun hf i r hs =>
            hRel.host_queue.reports_owed_sound (by rwa [← hrep]) i r ((hslot_iff i r).mp hs)
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hRel.host_queue.pending_reports_match
            exact ⟨prs, hprs, hnd, fun i r hs => hi1 i r ((hslot_iff i r).mp hs),
              fun nm rep => (hi2 nm rep).trans ⟨fun ⟨i, r, hs, h2, h3⟩ => ⟨i, r, (hslot_iff i r).mpr hs, h2, h3⟩,
                fun ⟨i, r, hs, h2, h3⟩ => ⟨i, r, (hslot_iff i r).mp hs, h2, h3⟩⟩⟩ }
      witness := ⟨cs, hreads,
        { count_ok := by rw [hcnt]; exact hrows.count_ok
          gen_mono := fun i r g hs => hrows.gen_mono i r g ((hslot_iff i r).mp hs)
          cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
          live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
          live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
          rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
          pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
          send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
          reopen_no_syn_data := hrows.reopen_no_syn_data
          all_syns_ws := hrows.all_syns_ws
          slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
          closed_inc_ended := fun nm hnm inc hinc hna =>
            hrows.closed_inc_ended nm hnm inc hinc (fun h => hna (hown_mpr nm inc h))
          unique_tcb := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          unique_listen := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc (hact_mp i r inc ha) },
        { rto_floor := fun i r inc ha => hnb.rto_floor i r inc (hact_mp i r inc ha)
          persist_floor := fun i r inc ha => hnb.persist_floor i r inc (hact_mp i r inc ha)
          time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc (hact_mp i r inc ha)
          time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
          user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
          idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
          idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
          rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
          timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) },
        { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc (hact_mp i r inc ha)
          active_open_syn_due := fun i r inc ha => hdue.active_open_syn_due i r inc (hact_mp i r inc ha)
          ack_deadline_armed := fun i r inc idx rx ha => by
            rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx (hact_mp i r inc ha)
          unacked_rto_armed := fun i r inc t0 ha => by
            rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 (hact_mp i r inc ha)
          zwp_armed := fun i r inc b ha => by
            rw [hclk]; exact hdue.zwp_armed i r inc b (hact_mp i r inc ha)
          fin_queued_progress := fun i r inc ha => hdue.fin_queued_progress i r inc (hact_mp i r inc ha)
          pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
          pending_report_pullable := fun i r inc ha => by
            rw [hrep]; exact hdue.pending_report_pullable i r inc (hact_mp i r inc ha) }⟩ }

/-! ## Exact bridge between `HostForm.held` / `recordAt` and `SlotSome` -/

theorem current_of_active_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length =
      some (inc, inc.log) := by
  let nm := slotRecordId i row
  have hrec := hreads.1 nm hrm.in_names
  have htot : (subLog nm (toHostLog l)).length = totalOwn (cs nm) := by
    simpa [totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; cases hlast
  have hsplit : cs nm = (cs nm).dropLast ++ [inc] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    have h2 : (cs nm).getLast hne = inc := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rwa [h2] at h1
  rw [htot, hsplit, current_snoc_end]

theorem recordAt_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row) (hlis : row.state = .Listen) :
    recordAt cs (toHostLog l) (slotRecordId i row) =
      ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩ := by
  obtain ⟨-, inc, hlast, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
  have hcur := current_of_active_row hreads hlast hrm
  obtain ⟨hl_t, -, haw⟩ := hrm.listen_sync hlis
  have hph : phase inc.agreed inc.proto = .start := by
    rw [hrm.phase_eq, rowPhase, hlis]
  unfold recordAt stateOf
  rw [hcur, haw]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended, hph, hl_t]
  rfl

theorem recordAt_tcb {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state)
    (hnsyn : row.state = .SynSent → row.send.max ≠ row.send.iss) :
    recordAt cs (toHostLog l) (slotRecordId i row) = ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨inc, hlast, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcur := current_of_active_row hreads hlast hrm
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by
    rw [hrm.phase_eq]
    cases hst : row.state with
    | Closed | Listen => simp [HasFourTuple, hst] at hft
    | SynSent =>
      have hf := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
      have hlt : row.send.iss.val < row.send.max.val := by
        have hle : row.send.iss.val ≤ row.send.max.val := Nat.le_trans hf.2.1 (Nat.le_trans hf.2.2.1 hf.2.2.2.1)
        have hne : row.send.max.val ≠ row.send.iss.val := fun hv => hnsyn hst (UScalar.eq_of_val_eq hv)
        omega
      simp [rowPhase, hst, hlt]
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp [rowPhase, hst]
  have hpair : inc.pair = endsToPair row.ends := (hrm.pair_eq hft).symm
  unfold recordAt stateOf
  rw [hcur]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended]
  simp [hph_ne, hpair]

private theorem recordAt_of_mem_names {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) :
    (recordAt cs (toHostLog l) nm = ⟨[], []⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state = .Listen ∧
      recordAt cs (toHostLog l) nm =
        ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.state ∧
      (row.state = .SynSent → row.send.max ≠ row.send.iss) ∧
      recordAt cs (toHostLog l) nm = ⟨[endsToPair row.ends], []⟩) := by
  have hrec := hreads.1 nm hnm
  obtain ⟨c0, rest, hcs_eq, -, -⟩ := hrec.1
  have hne : cs nm ≠ [] := by rw [hcs_eq]; simp
  obtain ⟨inc, hlast⟩ : ∃ inc, (cs nm).getLast? = some inc :=
    ⟨(cs nm).getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hinc_mem : inc ∈ cs nm := List.mem_of_getLast? hlast
  have htot : (subLog nm (toHostLog l)).length = totalOwn (cs nm) := by
    simpa [totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  have hcur : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have hsplit : cs nm = (cs nm).dropLast ++ [inc] := by
      have h1 := (List.dropLast_append_getLast hne).symm
      have h2 : (cs nm).getLast hne = inc := by
        have := List.getLast?_eq_some_getLast hne
        rw [hlast] at this
        exact (Option.some.inj this).symm
      rwa [h2] at h1
    rw [htot, hsplit, current_snoc_end]
  by_cases hact : ActiveRowOwns mem laws s l nm inc
  · obtain ⟨i, row, hslot, hne_cl, hid, hrm⟩ := hact
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      right; left
      refine ⟨i, row, hslot, hid, hst, ?_⟩
      rw [← hid]; exact recordAt_listen hreads hrows hslot hst
    | SynSent =>
      by_cases hpre : row.send.max = row.send.iss
      · left
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
        have hph : phase inc.agreed inc.proto = .start := by
          rw [hrm.phase_eq, rowPhase, hst]; simp [hpre]
        have hnl : listens inc.log = false := (hrm.live_sync hft).2
        unfold recordAt stateOf
        rw [hcur]
        change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
        rw [hrm.not_ended, hph]
        cases awaitsAt nm (toHostLog l) <;> simp [hnl]
      · right; right
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
        refine ⟨i, row, hslot, hid, hft, fun _ => hpre, ?_⟩
        rw [← hid]; exact recordAt_tcb hreads hrows hslot hft (fun _ => hpre)
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      right; right
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      have hns : row.state = .SynSent → row.send.max ≠ row.send.iss := by simp [hst]
      refine ⟨i, row, hslot, hid, hft, hns, ?_⟩
      rw [← hid]; exact recordAt_tcb hreads hrows hslot hft hns
  · left
    have hend := (hrows.closed_inc_ended nm hnm inc hinc_mem hact).1
    unfold recordAt stateOf
    rw [hcur]
    change (if ended inc.proto then _ else _) = _
    rw [hend]
    rfl

theorem mem_held_tcbs_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (p : Lookup.Pair AddressesRoutes.Address) :
    p ∈ (held cs (toHostLog l)).tcbs ↔
      ∃ i row, SlotSome mem s i row ∧ HasFourTuple row.state ∧
        (row.state = .SynSent → row.send.max ≠ row.send.iss) ∧
        endsToPair row.ends = p := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hp⟩
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨_, _, _, _, _, h0⟩ | ⟨i, row, hslot, _, hft, hns, h0⟩
    · rw [h0] at hp; cases hp
    · rw [h0] at hp; cases hp
    · rw [h0] at hp
      simp only [List.mem_singleton] at hp
      exact ⟨i, row, hslot, hft, hns, hp.symm⟩
  · rintro ⟨i, row, hslot, hft, hns, hpeq⟩
    obtain ⟨inc, -, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
      |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_tcb hreads hrows hslot hft hns, hpeq]
    exact List.mem_singleton_self _

theorem mem_held_listening_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (w : Lookup.Awaits AddressesRoutes.Address) :
    w ∈ (held cs (toHostLog l)).listening ↔
      ∃ i row, SlotSome mem s i row ∧ row.state = .Listen ∧
        ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ = w := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hw⟩
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨i, row, hslot, _, hlis, h0⟩ | ⟨_, _, _, _, _, _, h0⟩
    · rw [h0] at hw; cases hw
    · rw [h0] at hw
      simp only [List.mem_singleton] at hw
      exact ⟨i, row, hslot, hlis, hw.symm⟩
    · rw [h0] at hw; cases hw
  · rintro ⟨i, row, hslot, hlis, hweq⟩
    obtain ⟨-, inc, -, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_listen hreads hrows hslot hlis, hweq]
    exact List.mem_singleton_self _

/-! ## Peer-match ↔ `Lookup` socket-pair / listener alignment -/

theorem matchesPeerConn_iff_endsToPair {B E : Type} (row : conn.Conn B E)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hnet_of : network_of srcA dstA = ok (some net)) :
    MatchesPeerConn row net sp dp ↔
      HasFourTuple row.state ∧
      (row.state = .SynSent → row.send.max ≠ row.send.iss) ∧
      endsToPair row.ends =
        ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ := by
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [network_of] at hnet_of
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hft, hns, hlp, hrp, hnet_m⟩
        refine ⟨hft, hns, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
        | V6 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
      · rintro ⟨hft, hns, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hns, hlp, hrp, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r =>
          simp only [endsToPair, hrn, tcpToAddr, AddressesRoutes.Address.v4.injEq] at hloc hrem
          exact ⟨(TcpLayerDispatch.bv32_inj _ _).mp hloc, (TcpLayerDispatch.bv32_inj _ _).mp hrem⟩
        | V6 l r => simp [endsToPair, hrn, tcpToAddr] at hloc
  | V6 a =>
    cases dstA with
    | V4 _ => simp [network_of] at hnet_of
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hft, hns, hlp, hrp, hnet_m⟩
        refine ⟨hft, hns, ?_⟩
        cases hrn : row.ends.network with
        | V4 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
        | V6 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
      · rintro ⟨hft, hns, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hns, hlp, hrp, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r => simp [endsToPair, hrn, tcpToAddr] at hloc
        | V6 l r =>
          simp only [endsToPair, hrn, tcpToAddr, AddressesRoutes.Address.v6.injEq] at hloc hrem
          exact ⟨(TcpLayerDispatch.bv128_inj _ _).mp hloc, (TcpLayerDispatch.bv128_inj _ _).mp hrem⟩

theorem matchesPeerListen_iff_takes {B E : Type} (row : conn.Conn B E)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hnet_of : network_of srcA dstA = ok (some net)) :
    MatchesPeerListen row net dp ↔
      row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes
        ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ := by
  unfold MatchesPeerListen Lookup.Awaits.takes
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [network_of] at hnet_of
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
        | V6 _ => rw [hrb] at hbd; exact False.elim hbd
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv32_inj _ _).mp (AddressesRoutes.Address.v4.inj h1)
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
  | V6 a =>
    cases dstA with
    | V4 _ => simp [network_of] at hnet_of
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 _ => rw [hrb] at hbd; exact False.elim hbd
        | V6 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv128_inj _ _).mp (AddressesRoutes.Address.v6.inj h1)

/-! ## Stateless reset reply construction (`WireRoundTrip.encode`) -/

theorem build_owed_reset_seg (arr : HostForm.Arriving) (net_r : TcpProtoSpec.Network)
    (item : Owed)
    (hnet : HostForm.network arr.pair = some net_r)
    (hitem_net : endsToPair item.ends = arr.pair)
    (hitem_tos : item.tos = 0#u8) (hitem_hop : item.hop_limit = none) :
    ∃ (r : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes),
      HostForm.ReplyOk arr (some (r, bs)) ∧
      OwedItemMatches item (.reply arr r bs) ∧
      r.header.srcPort = arr.seg.header.dstPort ∧
      r.header.dstPort = arr.seg.header.srcPort ∧
      r.header.seq = UInt32.ofNat item.seq.val ∧
      r.header.ack = UInt32.ofNat item.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val ∧
      r.data = [] ∧ r.options = [] := by
  let raw : TcpProtoSpec.Segment :=
    { header :=
        { srcPort := arr.seg.header.dstPort
          dstPort := arr.seg.header.srcPort
          seq := UInt32.ofNat item.seq.val
          ack := UInt32.ofNat item.ack.val
          dataOffset := 5
          reserved := 0
          flags := TcpProtoSpec.Flags.ofNat item.flags.val
          window := 0
          checksum := 0
          urgent := 0 }
      options := []
      data := [] }
  let r : TcpProtoSpec.Segment := TcpProtoSpec.WireRoundTrip.sent net_r raw
  let bs : TcpProtoSpec.Bytes := TcpProtoSpec.WireRoundTrip.encode net_r raw
  have hopt : TcpProtoSpec.WireRoundTrip.OptionsEncodable raw.options := by
    refine ⟨fun _ h => by simp [raw] at h, by simp [raw, TcpProtoSpec.WireRoundTrip.optionAreaOf,
      TcpProtoSpec.WireRoundTrip.optionBytes]⟩
  have hlen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf raw.options).length + raw.data.length ≤
      TcpProtoSpec.maxSegmentLen net_r := by
    cases net_r <;> simp [raw, TcpProtoSpec.WireRoundTrip.optionAreaOf,
      TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
  have henc : TcpProtoSpec.Encodes net_r r bs :=
    TcpProtoSpec.WireRoundTrip.encode_encodes net_r raw hopt hlen
  have hsp : arr.seg.header.dstPort = UInt16.ofNat item.ends.local_port.val :=
    (congrArg (fun p => p.localSocket.port) hitem_net).symm
  have hdp : arr.seg.header.srcPort = UInt16.ofNat item.ends.remote_port.val :=
    (congrArg (fun p => p.remoteSocket.port) hitem_net).symm
  have hsrc : (match item.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv) = arr.destination := by
    have h1 := congrArg (fun p => p.localSocket.address) hitem_net
    cases hn : item.ends.network <;> simpa [endsToPair, HostForm.Arriving.pair, hn] using h1
  have hdst : (match item.ends.network with
      | .V4 _ r0 => AddressesRoutes.Address.v4 r0.bv
      | .V6 _ r0 => AddressesRoutes.Address.v6 r0.bv) = arr.source := by
    have h1 := congrArg (fun p => p.remoteSocket.address) hitem_net
    cases hn : item.ends.network <;> simpa [endsToPair, HostForm.Arriving.pair, hn] using h1
  have hnet_item : (match item.ends.network with
      | .V4 l r0 => TcpProtoSpec.Network.ipv4 l.bv r0.bv
      | .V6 l r0 => TcpProtoSpec.Network.ipv6 l.bv r0.bv) = net_r := by
    unfold HostForm.network HostForm.Arriving.pair at hnet
    cases hn : item.ends.network with
    | V4 l r0 =>
      rw [hn] at hsrc hdst
      rw [← hsrc, ← hdst] at hnet
      exact Option.some.inj hnet
    | V6 l r0 =>
      rw [hn] at hsrc hdst
      rw [← hsrc, ← hdst] at hnet
      exact Option.some.inj hnet
  have hrep_ok : HostForm.ReplyOk arr (some (r, bs)) := ⟨net_r, hnet, henc⟩
  have hmatch : OwedItemMatches item (.reply arr r bs) := by
    unfold OwedItemMatches
    dsimp only
    refine ⟨hsrc.symm, hdst.symm, by simp [hitem_tos], hitem_hop, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw, hsp]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw, hdp]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · cases hn : item.ends.network <;> simp [hn] at hnet_item ⊢ <;> rw [hnet_item] <;> rfl
    · cases hn : item.ends.network <;> simp [hn] at hnet_item ⊢ <;> rwa [hnet_item]
  exact ⟨r, bs, hrep_ok, hmatch, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rstFormOk_of_reset_for (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (rep : arrive.Reply) (item : Owed) (r : TcpProtoSpec.Segment)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hitem : match rep with
      | .None => False
      | .Reset q => item.seq = q ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
      | .ResetAck a => item.seq = 0#u32 ∧ item.ack = a ∧ item.flags = (arrive.RST ||| arrive.ACK))
    (hsp : r.header.srcPort = s_in.header.dstPort)
    (hdp : r.header.dstPort = s_in.header.srcPort)
    (hsq : r.header.seq = UInt32.ofNat item.seq.val)
    (hak : r.header.ack = UInt32.ofNat item.ack.val)
    (hfl : r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val) :
    TcpProtoSpec.RstFormOk s_in r := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'; obtain rfl := ok_inj hrep'
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST, arrive.ACK, UScalar.val_or]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

theorem rstFormOk_of_listen_ack (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (item : Owed) (r : TcpProtoSpec.Segment)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hfa : s_in.header.flags.ack = true)
    (hitem_seq : item.seq = sg.ack) (hitem_fl : item.flags = arrive.RST)
    (hsp : r.header.srcPort = s_in.header.dstPort)
    (hdp : r.header.dstPort = s_in.header.srcPort)
    (hsq : r.header.seq = UInt32.ofNat item.seq.val)
    (hfl : r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val) :
    TcpProtoSpec.RstFormOk s_in r := by
  have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
    rw [hfl, hitem_fl]; simp [arrive.RST]
  unfold TcpProtoSpec.RstFormOk
  refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
    by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
  simp only [hfa, ↓reduceIte]
  exact ⟨by rw [hfl']; rfl, by rw [hsq, hitem_seq, hack]⟩

/-! ## Shared stepper for `.closedOwe` / `.listenOwe` against `Tcp.owe_with` -/

theorem step_host_reply_owe {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    -- `s'` vs `{ s with clock := eff }` after `owe_with`
    (hs'_rows : s'.rows = s.rows) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_dmask : s'.deferred_mask = s.deferred_mask) (hs'_dat : s'.deferred_at = s.deferred_at)
    (hs'_clk : s'.clock = eff)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length]? = some item)
    (hmatch : OwedItemMatches item (.reply arr r_seg bs)) :
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append, hthl_ev]
  have hnames : HostForm.names (toHostLog (l ++ [ev])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime_ev hle_lat
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now htime_ev
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi
        rw [List.take_left]
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩ hrows
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle
          have heq : i = (toHostLog l).length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle
          have heq : i = (toHostLog l).length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc nm₁, recordAt_snoc_non_conn cs _ he hnc nm₂]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne
        rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle
        have heq : i = (toHostLog l).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      rw [htime_he] at htb; cases htb
      exact hhost_le a ha ta hta
  obtain ⟨ost, host, host_len, host_get, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  have howed' : owedState (l ++ [ev]) = some { ost with replies := ost.replies ++ [.reply arr r_seg bs] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp [owedFrom, howed_ev]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, hrep_ev]
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, ⟨_, howed'⟩, by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd'⟩,
      ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]; simpa using hbelow
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]; simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]; exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]; exact forall₂_append hRel.kept.down (by simpa using hdown)
  have hslot_iff : ∀ j rj, SlotSome mem s' j rj ↔ SlotSome mem s j rj := fun j rj => by
    simp [SlotSome, hs'_rows]
  have hrow_match_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun nm row inc hrm =>
    { in_names := by rw [hnames]; exact hrm.in_names
      not_ended := hrm.not_ended
      not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort
      no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst
      no_pending_obl := hrm.no_pending_obl
      pair_eq := hrm.pair_eq
      phase_eq := hrm.phase_eq
      listening_eq := hrm.listening_eq
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, ?_⟩
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]
        exact h3
      live_sync := hrm.live_sync
      state_sync := hrm.state_sync
      fin_called_iff := hrm.fin_called_iff
      fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := hrm.fin_sent_iff
      snd_sync := hrm.snd_sync
      unsent_syn_no_syns := hrm.unsent_syn_no_syns
      rcv_sync := hrm.rcv_sync
      agreed_sync := hrm.agreed_sync
      our_syns_ws := hrm.our_syns_ws
      ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      ecn_sync := hrm.ecn_sync
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun nm row inc hrm =>
    { in_names := by rw [← hnames]; exact hrm.in_names
      not_ended := hrm.not_ended
      not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort
      no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst
      no_pending_obl := hrm.no_pending_obl
      pair_eq := hrm.pair_eq
      phase_eq := hrm.phase_eq
      listening_eq := hrm.listening_eq
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, ?_⟩
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h3
        exact h3
      live_sync := hrm.live_sync
      state_sync := hrm.state_sync
      fin_called_iff := hrm.fin_called_iff
      fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := hrm.fin_sent_iff
      snd_sync := hrm.snd_sync
      unsent_syn_no_syns := hrm.unsent_syn_no_syns
      rcv_sync := hrm.rcv_sync
      agreed_sync := hrm.agreed_sync
      our_syns_ws := hrm.our_syns_ws
      ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync
      cong_sync := hrm.cong_sync
      ecn_sync := hrm.ecn_sync
      karn_sync := hrm.karn_sync
      sent_before := hrm.sent_before
      written_eq := hrm.written_eq
      send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes
      recv_early_bytes := hrm.recv_early_bytes }
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨(hslot_iff i row).mp h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s' (l ++ [ev]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  -- For `closed_inc_ended`: recoverability of `l ++ [ev]` implies `l` is recoverable (Wait: we don't even
  -- need to drop `ev` from `owedState` because `closed_inc_ended`'s `AckDeadlinesOkCalls` is directly
  -- pulled from any `l ++ [ev] ++ tail` finishing `cs_t`, wait — `closed_inc_ended` takes `Recoverable l`
  -- so we drop `ev` using `hostReads_drop`? NO! `closed_inc_ended` only needs `AckDeadlinesOkCalls` and
  -- `FinishedAckOkCalls` for `inc` ALREADY finished in `l`! Let's check: `hrec hRel` gives `Recoverable l`!)
  have hrec_l : r.Recoverable l (r.latest l) := hrec hRel
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        clock_inv :=
          { key_eq := by rw [hs'_key]; exact hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hs'_clk]; exact hclk_eq
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · rw [hs'_clk]; exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime_he] at hta; cases hta
                rw [hs'_clk, hclk_eq, hlat_eq]
            owed_cap_pos := by rw [hs'_cap]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hs'_cap]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hs'_cap, hs'_len]; omega
            owed_start_lt := by rw [hs'_cap, hs'_start]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn => by rw [hs'_turn]; exact hRel.clock_inv.turn_bound n (by rwa [hs'_rows] at hn)
            deferred_clock := fun hne => by
              rw [hs'_dat, hs'_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [hs'_dmask] at hne)) hclk_le
            row_now_le := fun i row hslot => by
              rw [hs'_clk]
              exact Nat.le_trans (hRel.clock_inv.row_now_le i row ((hslot_iff i row).mp hslot)) hclk_le }
        host_queue :=
          { owed_match := by
              refine ⟨{ ost with replies := ost.replies ++ [.reply arr r_seg bs] }, howed',
                by simp [host_len, hs'_len], ?_, host_nd, ?_, ?_⟩
              · intro k hk
                rw [hs'_cap, hs'_start]
                by_cases hlt : k < s.owed_len.val
                · obtain ⟨it, ent, h1, h2, h3⟩ := host_get k hlt
                  refine ⟨it, ent, ?_, ?_, h3⟩
                  · rw [hs'_old k hlt]; exact h1
                  · rw [List.getElem?_append_left (by omega)]; exact h2
                · have hkeq : k = s.owed_len.val := by omega
                  subst hkeq
                  refine ⟨item, .reply arr r_seg bs, hs'_new, ?_, hmatch⟩
                  rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
              · intro nm entry hmem
                obtain ⟨i, row, ends0, sq0, tos0, hop0, hslot, hid, hrst, hm⟩ := host_ab1 nm entry hmem
                exact ⟨i, row, ends0, sq0, tos0, hop0, (hslot_iff i row).mpr hslot, hid, hrst, hm⟩
              · intro i row ends0 sq0 tos0 hop0 hslot hrst
                exact host_ab2 i row ends0 sq0 tos0 hop0 ((hslot_iff i row).mp hslot) hrst
            deferred_rows_sync := fun ⟨i, row, hslot, hne, hcd⟩ => by
              rw [hs'_dmask]
              exact hRel.host_queue.deferred_rows_sync ⟨i, row, (hslot_iff i row).mp hslot, hne, hcd⟩
            deferred_row_logged := fun i row hslot hne hcd => by
              rw [hs'_dat]
              exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row ((hslot_iff i row).mp hslot) hne hcd)
            deferred_owed_imp := fun _ => by rw [hs'_len]; omega
            deferred_mask_bits := by rw [hs'_dmask]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun h0 => by
              rw [hs'_dat]; exact hRel.host_queue.deferred_at_far (by rwa [hs'_dmask] at h0)
            reports_owed_sound := fun h0 i row hslot =>
              hRel.host_queue.reports_owed_sound (by rwa [hs'_rep] at h0) i row ((hslot_iff i row).mp hslot)
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, hprs, hnd, hiff1, hiff2⟩ := hRel.host_queue.pending_reports_match
              exact ⟨prs, hprs, hnd,
                fun i row hslot => hiff1 i row ((hslot_iff i row).mp hslot),
                fun nm rep => (hiff2 nm rep).trans ⟨fun ⟨i, row, h1, h2, h3⟩ =>
                  ⟨i, row, (hslot_iff i row).mpr h1, h2, h3⟩,
                  fun ⟨i, row, h1, h2, h3⟩ => ⟨i, row, (hslot_iff i row).mp h1, h2, h3⟩⟩⟩ }
        witness := ⟨cs, hreads', ?_, ?_, ?_⟩ }
    · exact
        { count_ok := by rw [hs'_rows]; exact hrows.count_ok
          gen_mono := fun i row g hslot hmem =>
            hrows.gen_mono i row g ((hslot_iff i row).mp hslot) (by rwa [hnames] at hmem)
          cold_mask_sound := fun i row hslot => hrows.cold_mask_sound i row ((hslot_iff i row).mp hslot)
          live_no_reset := fun i row hslot => hrows.live_no_reset i row ((hslot_iff i row).mp hslot)
          live_no_close_report := fun i row hslot => hrows.live_no_close_report i row ((hslot_iff i row).mp hslot)
          rx_shift_eq := fun i row hslot => hrows.rx_shift_eq i row ((hslot_iff i row).mp hslot)
          pre_sync_clean := fun i row hslot => hrows.pre_sync_clean i row ((hslot_iff i row).mp hslot)
          send_max_le_buf := fun i row hslot => hrows.send_max_le_buf i row ((hslot_iff i row).mp hslot)
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row ((hslot_iff i row).mp hslot)
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hlis
              obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
              exact ⟨hwk, inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
            · intro hft
              have hf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              obtain ⟨inc, hlast, hrm, hpos⟩ := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, hack⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, fun _ =>
              let ⟨h1, h2⟩ := hack hrec_l
              ⟨ackDeadlinesOkCalls_mono (fun e he' => List.mem_append_left _ he') h1,
               finishedAckOkCalls_mono (fun e he' => List.mem_append_left _ he') h2⟩⟩
          unique_tcb := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          unique_listen := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := fun i row hslot => hnb.time_wait_only i row ((hslot_iff i row).mp hslot)
          user_timeout_valid := fun i row hslot => hnb.user_timeout_valid i row ((hslot_iff i row).mp hslot)
          idle_positive_and_eligible := fun i row hslot =>
            hnb.idle_positive_and_eligible i row ((hslot_iff i row).mp hslot)
          idle_deadlines_exact := fun i row hslot =>
            hnb.idle_deadlines_exact i row ((hslot_iff i row).mp hslot)
          rtt_min_floor := fun i row hslot =>
            hnb.rtt_min_floor i row ((hslot_iff i row).mp hslot)
          timers_wake_eq := fun i row hslot =>
            hnb.timers_wake_eq i row ((hslot_iff i row).mp hslot) }
    · exact
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha => hdue.active_open_syn_due i row inc (hact_mp i row inc ha)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b,
                hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                  (fun hle => by rw [hs'_clk]; omega)⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
          fin_queued_progress := fun i row inc ha => hdue.fin_queued_progress i row inc (hact_mp i row inc ha)
          pending_reset_tracked := fun i row hslot =>
            hdue.pending_reset_tracked i row ((hslot_iff i row).mp hslot)
          pending_report_pullable := fun i row inc ha => by
            rw [hs'_rep]; exact hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [htime_ev] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [ev] t t := fun _ => by
    change r.Recoverable (l ++ [ev]) t; rw [← hlat_eq]; exact hrec hRel'
  exact ⟨hRel', hAt, hOT⟩

/-! ## Shared helper: step `.host he` (no deferred reply) using `hrec` -/

theorem step_host_non_conn_with_rec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : HostForm.names (toHostLog (l ++ [.host he])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing (by simpa [CallsEv.time] using htime) hle_lat
  have hlat_eq : r.latest (l ++ [.host he]) = t :=
    latest_append_eq_clock l (.host he) now (by simpa [CallsEv.time] using htime)
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, HostCalls.owedStep, hnorep]
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]; exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi; rw [List.take_left]
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩ hrows
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc nm₁, recordAt_snoc_non_conn cs _ he hnc nm₂]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne; rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle; have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; rw [htime] at htb; cases htb
      exact hhost_le a ha ta hta
  have hKept' : Kept r tcpReading (l ++ [CallsEv.host he]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd'⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]; simpa using hbelow
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]; simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]; exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]; exact forall₂_append hRel.kept.down (by simpa using hdown)
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun nm row inc hrm =>
    { in_names := by rw [hnames]; exact hrm.in_names
      not_ended := hrm.not_ended, not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort, no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst, no_pending_obl := hrm.no_pending_obl
      pair_eq := hrm.pair_eq, phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3⟩ := hrm.listen_sync hs
        exact ⟨h1, h2, by rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]; exact h3⟩
      live_sync := hrm.live_sync, state_sync := hrm.state_sync
      fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync
      unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync
      agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws, ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync, cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync
      karn_sync := hrm.karn_sync, sent_before := hrm.sent_before
      written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun nm row inc hrm =>
    { in_names := by rw [← hnames]; exact hrm.in_names
      not_ended := hrm.not_ended, not_awaiting_rst := hrm.not_awaiting_rst
      not_pending_abort := hrm.not_pending_abort, no_abort_call := hrm.no_abort_call
      no_owed_rst := hrm.no_owed_rst, no_pending_obl := hrm.no_pending_obl
      pair_eq := hrm.pair_eq, phase_eq := hrm.phase_eq, listening_eq := hrm.listening_eq
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3⟩ := hrm.listen_sync hs
        exact ⟨h1, h2, by rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h3; exact h3⟩
      live_sync := hrm.live_sync, state_sync := hrm.state_sync
      fin_called_iff := hrm.fin_called_iff, fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := hrm.fin_sent_iff, snd_sync := hrm.snd_sync
      unsent_syn_no_syns := hrm.unsent_syn_no_syns, rcv_sync := hrm.rcv_sync
      agreed_sync := hrm.agreed_sync, our_syns_ws := hrm.our_syns_ws, ts_sync := hrm.ts_sync
      settings_sync := hrm.settings_sync, cong_sync := hrm.cong_sync, ecn_sync := hrm.ecn_sync
      karn_sync := hrm.karn_sync, sent_before := hrm.sent_before
      written_eq := hrm.written_eq, send_buf_bytes := hrm.send_buf_bytes
      recv_buf_bytes := hrm.recv_buf_bytes, recv_early_bytes := hrm.recv_early_bytes }
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s1 cs (l ++ [.host he]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s1 (l ++ [.host he]) nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have hrec_l := hrec hRel
  have hRel1 : TcpTopRel mem laws config key s1 (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        clock_inv :=
          { key_eq := hRel.clock_inv.key_eq, non_decreasing := hnd', clock_eq := hclk_eq
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime] at hta; cases hta; dsimp only [s1]; rw [hclk_eq, hlat_eq]
            owed_cap_pos := hRel.clock_inv.owed_cap_pos, owed_cap_ok := hRel.clock_inv.owed_cap_ok
            owed_len_le := hRel.clock_inv.owed_len_le, owed_start_lt := hRel.clock_inv.owed_start_lt
            turn_bound := hRel.clock_inv.turn_bound
            deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
            row_now_le := fun i row hslot => Nat.le_trans (hRel.clock_inv.row_now_le i row hslot) hclk_le }
        host_queue :=
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i row hslot hne hcd =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcd)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', ?_, ?_, ?_⟩ }
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound, live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report, rx_shift_eq := hrows.rx_shift_eq
          pre_sync_clean := hrows.pre_sync_clean, send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row hslot
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hlis; obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
              exact ⟨hwk, inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
            · intro hft; have hf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              obtain ⟨inc, hlast, hrm, hpos⟩ := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, hack⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, fun _ =>
              let ⟨h1, h2⟩ := hack hrec_l
              ⟨ackDeadlinesOkCalls_mono (fun e he' => List.mem_append_left _ he') h1,
               finishedAckOkCalls_mono (fun e he' => List.mem_append_left _ he') h2⟩⟩
          unique_tcb := hrows.unique_tcb, unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha => hdue.active_open_syn_due i row inc (hact_mp i row inc ha)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b,
                hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                  (fun hle => by dsimp only [s1]; omega)⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          fin_queued_progress := fun i row inc ha => hdue.fin_queued_progress i row inc (hact_mp i row inc ha)
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hAt : r.At t [.host he] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'; rw [htime] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t := fun _ => by
    change r.Recoverable (l ++ [.host he]) t; rw [← hlat_eq]; exact hrec hRel1
  exact ⟨hRel1, hAt, hOT⟩

/-! ## Helper: decoded Phase 1 arrival always falls through `Tcp.take` to `Tcp.take_general` -/

theorem take_eq_take_general_of_phase1 {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp1 : IsPhase1Arrival mem s (.Upward (.Transport proto dg)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val }) :
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  cases ce with
  | true =>
    have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := by
      unfold Tcp.step_clock; simp [s1]
    refine ⟨eff, s1, hclk, tcpRowsEquiv_refl mem s1, ?_⟩
    simp only [↓reduceIte, Tcp.take_with_ce]
    unfold Tcp.take_general
    rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    rw [hclk_idem, bind_ok]; simp only [uncurry_apply_pair]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
        Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff by
      obtain ⟨s0, heq, htk⟩ := h
      exact ⟨eff, s0, hclk, heq, htk⟩
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    have h20_ports : 20 ≤ bytes.length →
        ∃ w0 i2, be32 bytes 0#usize = ok w0 ∧
          w0 >>> 16#i32 = ok i2 ∧
          UScalar.cast .U16 i2 = decoded.fields.source_port ∧
          UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port := by
      intro h20
      have hbe0 : be32 bytes 0#usize = fictionet_proto_tcp.segment.be32 bytes 0#usize := rfl
      obtain ⟨w0, hw0, hw0v⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes 0#usize (by simp [Slice.length] at h20 ⊢; omega))
      obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
      have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
      have hb_get : ∀ k, k < 4 → TcpProtoSpec.byteAt (tcpOcts bytes.val) k = bytes.val[k]!.val := fun k hk =>
        TcpSegmentRfc.byteAt_tb bytes.val k (by simp [Slice.length] at h20; omega)
      have hb_lt : ∀ k, k < 4 → bytes.val[k]!.val < 256 := fun k _ => by scalar_tac
      have hb0 := hb_lt 0 (by omega); have hb1 := hb_lt 1 (by omega)
      have hb2 := hb_lt 2 (by omega); have hb3 := hb_lt 3 (by omega)
      have hw0_eq : w0.val = ((bytes.val[0]!.val * 256 + bytes.val[1]!.val) * 256 +
          bytes.val[2]!.val) * 256 + bytes.val[3]!.val := by simpa using hw0v
      have hu16_nat : ∀ n, n < 65536 → (UInt16.ofNat n).toNat = n := fun n hn => by
        simp only [UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hn
      have hsp_nat : (UScalar.cast .U16 i2).val = decoded.fields.source_port.val := by
        have h1 := congrArg (fun x => x.srcPort.toNat) (hph.trans hseg_hdr)
        simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
        rw [hb_get 0 (by omega), hb_get 1 (by omega)] at h1
        have hsp_lt : decoded.fields.source_port.val < 65536 := by scalar_tac
        rw [hu16_nat _ hsp_lt, hu16_nat _ (by omega)] at h1
        rw [UScalar.cast_val_eq, hi2v, Nat.shiftRight_eq_div_pow]
        simp only [UScalarTy.numBits]
        have h16 : (16#i32 : I32).toNat = 16 := by decide
        rw [hw0_eq, h16]; simp only [Nat.reducePow]; omega
      have hdp_nat : (UScalar.cast .U16 (w0 &&& 65535#u32)).val = decoded.fields.destination_port.val := by
        have h1 := congrArg (fun x => x.dstPort.toNat) (hph.trans hseg_hdr)
        simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At] at h1
        rw [hb_get 2 (by omega), hb_get 3 (by omega)] at h1
        have hdp_lt : decoded.fields.destination_port.val < 65536 := by scalar_tac
        rw [hu16_nat _ hdp_lt, hu16_nat _ (by omega)] at h1
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have hm : (65535#u32 : U32).val = 2 ^ 16 - 1 := by decide
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        simp only [UScalarTy.numBits]
        rw [Nat.mod_mod, hw0_eq]; simp only [Nat.reducePow]; omega
      exact ⟨w0, i2, by rwa [hbe0], hi2, UScalar.eq_of_val_eq hsp_nat, UScalar.eq_of_val_eq hdp_nat⟩
    unfold Tcp.take
    rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    by_cases h20 : Slice.len bytes >= 20#usize
    · simp only [h20, ↓reduceIte]
      have hge : 20 ≤ bytes.length := by
        have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
      have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := fun at' hlt' => by
        have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
        rw [eq]; obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt'); exact ⟨w, hw⟩
      obtain ⟨w0, i2, hw0, hi2, hsp_eq, hdp_eq⟩ := h20_ports hge
      obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
      obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
      have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
        rw [usize_max_eq]
        have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
        have hi4_lt : i4.val < 16 := by rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
        have hcast : (UScalar.cast .Usize i4).val = i4.val := by
          rw [UScalar.cast_val_eq]
          rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
        rw [Usize.max_def]
        rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
      obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
        (by simpa using hi4_le))
      rw [hw0, bind_ok, hi2, bind_ok]
      simp only [lift, bind_ok]
      rw [hw1, bind_ok, hw2, bind_ok, hw3, bind_ok, hi4, bind_ok, hi5, bind_ok, hw4, bind_ok, hhlen, bind_ok]
      by_cases hfast : ((((UScalar.cast .Usize i4 = 5#usize) || (UScalar.cast .Usize i4 = 8#usize)) &&
          (hlen <= Slice.len bytes)) &&
          ((UScalar.cast .U8 (i5 &&& 255#u32) &&&
            ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) =
            arrive.ACK)) = true
      · simp only [hfast, ↓reduceIte, hsp_eq, hdp_eq]
        obtain ⟨o, hfind, -, -⟩ := find_for_spec laws.rows s1 n_cnt hcnt net decoded.fields.source_port decoded.fields.destination_port
        have hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok o := by
          simpa [Tcp.find_for, s1] using hfind
        rw [hfind, bind_ok]
        cases o with
        | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
        | some at_ =>
          dsimp only
          obtain ⟨o1, back, ho1, hmut1⟩ := laws.rows.1 s1.rows at_
          rw [hmut1, bind_ok]; simp only [uncurry_apply_pair]
          cases o1 with
          | none =>
            have hb := laws.rows.2.2.2 s1.rows at_ back hmut1
            rw [hb]; exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
          | some row =>
            dsimp only
            have hat_lt : at_.val < n_cnt.val := by
              by_contra hge2
              have hn := laws.rows.2.2.1 s1.rows n_cnt at_ hcnt (Nat.le_of_not_lt hge2)
              rw [ho1] at hn; cases ok_inj hn
            have hslot : SlotSome mem s at_ row := ⟨n_cnt, hcnt, hat_lt, ho1⟩
            have hne_est : row.state ≠ .Established := by
              intro hest
              have htgt : TargetsRow mem s (.Upward (.Transport proto dg)) at_ row
                  ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
                ⟨proto, dg, srcA, dstA, net, bytes, decoded, syns, rfl, haddr, hnet_of, hbytes,
                  hdec, hsyns, hign, hfind_s, hslot, rfl⟩
              cases hfin_b : ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) with
              | false =>
                rw [hfin_b] at htgt
                exact hp1.1 ⟨at_, row, htgt, by simp [IsOpenDataState, hest]⟩
              | true =>
                rw [hfin_b] at htgt
                exact hp1.2 ⟨at_, row, true, htgt, Or.inr ⟨by simp [IsOpenDataState, hest], rfl⟩⟩
            obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
              unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
            obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
              unfold seq.reached; exact ⟨_, rfl⟩
            obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows at_ row back hmut1 row
            have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
              rw [hrow' j]
              by_cases hja : j = at_
              · subst hja; simp [ho1]
              · simp [hja]
            refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
            cases hst : row.state with
            | Established => exact absurd hst hne_est
            | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
              simp only [hst, bind_ok, uncurry_apply_pair, hwire]
              cases hfin : row.send.fin <;> (
                simp only [hfin, bind_ok, uncurry_apply_pair]
                cases hidl : row.idle <;> (
                  simp only [hidl, bind_ok, uncurry_apply_pair, hb_rch,
                    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, ← hfin, ← hidl]))
      · simp only [hfast, ↓reduceIte]
        exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
    · simp only [h20, ↓reduceIte]
      exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩

/-! ## Complete `ArriveObl` for `Closed` (unmatched port, `s.owed_len < cap`) -/

theorem arrive_transport_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (hp1 : IsPhase1Arrival mem s (.Upward (.Transport proto dg)))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now proto dg srcA dstA net bytes syns ce
    decoded seg hRel hp1 haddr hnet_of hbytes hdec hsyns hign hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hclk0_eq]
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_data_len : sg.text.val = seg.data.length := by
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader] at hph
    rw [List.length_drop, hph]
    simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : sg.text.val < 4294967296 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map, Slice.length] at hmax
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gfl])
      hseg_data_len hseg_txt_lt
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, hsj, hm⟩ := hsome j rfl
      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      have hno := hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩
      rcases hm with hc | ⟨hl, -⟩
      · exact hno.1 hc
      · exact hno.2 hl
  have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
    intro heq
    have hv := congrArg UScalar.val heq
    rw [Slice.len_val, hol0, ho0] at hv
    omega
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Closed, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind0, bind_ok]; dsimp only
    rw [(owedLaw laws).as_ref, bind_ok]
    simp only [howed_len_ne, ↓reduceIte]
    rw [hends, bind_ok, hrep, bind_ok]
    unfold Tcp.owe
    rw [howe, bind_ok]
  have harr := htake_arr .Closed s2 htake_ok
  -- Build `Arriving` and prove `Dispatch = .closed`
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hno_match : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      arr.pair ∉ (held cs (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs hreads hrows
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hns, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hns, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  let t := (tcpHostForm config.receive_bytes key).clock l now
  cases hrst : seg.header.flags.rst with
  | true =>
    have hrep_none : rep = .None := hrf_rst hrst
    subst hrep_none
    obtain ⟨hs2_len, hs2_view⟩ := hs2_none rfl
    have hs2_clk : s2.clock = eff := by
      have hclk2 : s2.clock = s0.clock := by
        unfold Tcp.owe_with at howe
        obtain ⟨back, hmut, -⟩ := (owedLaw laws).as_mut s0.owed
        rw [hmut, bind_ok] at howe; simp only [uncurry] at howe
        have hnf : ¬ (s0.owed_len >= Slice.len ((owedLaw laws).view s0.owed)) := by
          intro hge; have : (Slice.len ((owedLaw laws).view s0.owed)).val ≤ s0.owed_len.val := hge
          rw [Slice.len_val, ho0, hol0] at this; omega
        simp only [hnf, ↓reduceIte] at howe
        rw [← ok_inj howe]
      exact hclk2.trans hclk0_eq
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, HostForm.Arriving.arrival, arr, hdisc_false, hrst]
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel hrec heff hhost_le
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hnt, hnl⟩ := hno_match cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := tcpTopRel_of_owed_view_eq (s := s1) (by rw [hs2_view, ho0]) (hs2_st.trans hos0) (hs2_len.trans hol0)
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk (by rw [hs2_rows]; exact hcnt0) (fun j => by rw [hs2_rows]; exact hrow0_eq j) hRel1
    exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[.host he], hRel2, hAt, hOT,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, hitem_rep⟩ := hs2_some hrep_ne
    have hitem_pair : endsToPair item.ends = arr.pair := by
      rw [hitem_ends, hpair_eq]
      cases srcA with
      | V4 a =>
        cases dstA with
        | V4 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
        | V6 _ => simp [network_of] at hnet_of
      | V6 a =>
        cases dstA with
        | V4 _ => simp [network_of] at hnet_of
        | V6 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
    have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
      rw [hpair_eq]; exact hnet_pair _ _
    obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
      build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
    have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
      rstFormOk_of_reset_for sg seg rep item r_seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gack])
        (by rw [hseg_hdr, gfl]) hseg_data_len hseg_txt_lt hrst hrep
        (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
    have hs2_clk : s2.clock = eff := by
      have hclk2 : s2.clock = s0.clock := by
        unfold Tcp.owe_with at howe
        obtain ⟨back, hmut, -⟩ := (owedLaw laws).as_mut s0.owed
        rw [hmut, bind_ok] at howe; simp only [uncurry] at howe
        have hnf : ¬ (s0.owed_len >= Slice.len ((owedLaw laws).view s0.owed)) := by
          intro hge; have : (Slice.len ((owedLaw laws).view s0.owed)).val ≤ s0.owed_len.val := hge
          rw [Slice.len_val, ho0, hol0] at this; omega
        simp only [hnf, ↓reduceIte] at howe
        cases rep with
        | None => exact absurd rfl hrep_ne
        | Reset sq =>
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          rw [← ok_inj howe]
        | ResetAck ak =>
          simp only [lift, bind_ok] at howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          rw [← ok_inj howe]
      exact hclk2.trans hclk0_eq
    let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
    have heq2 : TcpRowsEquiv mem s2 s2_base :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hs2_rows]; exact hcnt0,
       fun j => by rw [hs2_rows]; exact hrow0_eq j⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel hrec heff hhost_le
      rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ hc => by simp [ev] at hc)
      (fun cs hreads hrows => by
        obtain ⟨hnt, hnl⟩ := hno_match cs hreads hrows
        exact ⟨hloc_eq, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
      (by simp [ev, CallsEv.above, tookAbove, answer])
      (by simp [ev, CallsEv.up, ups, answer])
      (by simp [ev, CallsEv.down, downs, answer])
      rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
      (hs2_rep.trans hrep0) (hs2_dm.trans hdm0)
      (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
      (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
      (fun k hk => by
        have h1 := hs2_old k (by rw [hol0]; exact hk)
        rwa [ho0, hos0] at h1)
      (by rwa [ho0, hos0, hol0] at hs2_new)
      hmatch
    have hRel2 := tcpTopRel_of_rowsEquiv heq2 hRel_base
    exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[ev], hRel2, hAt, hOT,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## Complete `ArriveObl` for `Listen` non-SYN (`RST`, `ACK`, or non-`SYN`) -/

private theorem has_ok (flags flag : U8) :
    ∃ b : Bool, arrive.has flags flag = ok b ∧
      (b = true ↔ (flags &&& flag) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& flag) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨((flags &&& flag) != 0#u8), rfl, ?_, ?_⟩ <;> simp

private theorem flag_test_iff (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

private def listenHeardOn {B E : Type} (row : conn.Conn B E) (eff : U64) : conn.Conn B E :=
  { row with
    now := eff
    keep_alive_owed := conn.KeepAlive.No
    probes_unanswered := 0#u8
    last_heard := eff
    keep_alive_from := eff
    keep_alive_at := seq.FAR
    user_timeout_at := seq.FAR }

private theorem heard_listen_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (eff : U64)
    (hlis : row.state = .Listen)
    (hidle_far : row.timers.idle = seq.FAR)
    (hwk_eq : row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val))))
    (hide_off : row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧ row.keep_alive_owed = conn.KeepAlive.No) :
    ∃ row2 : conn.Conn B E,
      alive.Conn.heard bR bM eR eM { row with now := eff } eff = ok row2 ∧
      (row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff) ∧
      row2.keep_alive_owed = conn.KeepAlive.No ∧
      row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR := by
  unfold alive.Conn.heard alive.Conn.idle_on
  cases hid : row.idle with
  | Off =>
    obtain ⟨hka_off, hut_off, hkow_off⟩ := hide_off hid
    have hoff : ({ row with now := eff, idle := conn.Idle.Off } : conn.Conn B E) = { row with now := eff } := by
      cases row; simp at hid; simp [hid]
    exact ⟨{ row with now := eff }, by simp [hid, hoff], Or.inl hoff.symm, hkow_off, hka_off, hut_off⟩
  | On =>
    simp only [hid, bind_ok, ↓reduceIte]
    let row_in : conn.Conn B E :=
      { row with
        now := eff
        idle := .On
        keep_alive_owed := conn.KeepAlive.No
        probes_unanswered := 0#u8
        last_heard := eff
        keep_alive_from := eff }
    obtain ⟨ka, ut, idle1, w, harm, -, hwv, hcl, -, -⟩ := arm_idle_spec bR bM eR eM row_in
    obtain ⟨hka_far, hut_far', hi1_far⟩ := hcl (Or.inr hlis)
    have hw_far' : w = row.timers.wake := by
      apply UScalar.eq_of_val_eq
      dsimp only [row_in] at hwv
      rw [hwv, hi1_far, ← hidle_far, hwk_eq]; omega
    have htm_eq : ({ row.timers with idle := idle1, wake := w } : conn.Timers) = row.timers := by
      cases hrt : row.timers; simp [hrt] at hi1_far hidle_far hw_far' ⊢
      exact ⟨hi1_far.trans hidle_far.symm, hw_far'⟩
    have hrow_eq :
        ({ row_in with timers := { row_in.timers with idle := idle1, wake := w },
                       keep_alive_at := ka, user_timeout_at := ut } : conn.Conn B E) =
        listenHeardOn row eff := by
      dsimp only [row_in, listenHeardOn]
      rw [htm_eq, hka_far, hut_far']
      cases row; simp at hid; simp [hid]
    rw [hrow_eq] at harm
    exact ⟨listenHeardOn row eff, harm, Or.inr rfl, rfl, rfl, rfl⟩

private theorem replace_listen_row2_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_a s_b : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (at_ : Usize) (eff : U64) (row row2 : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (htw_far : row.timers.time_wait = seq.FAR)
    (hret_far : row.timers.retransmit = seq.FAR)
    (hper_far : row.timers.persist = seq.FAR)
    (hidle_far : row.timers.idle = seq.FAR)
    (htw_at_far : row.reopen.tw_at_far = false)
    (hr2_eq : row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff)
    (hr2_kow : row2.keep_alive_owed = conn.KeepAlive.No)
    (hr2_kaa : row2.keep_alive_at = seq.FAR)
    (hr2_uta : row2.user_timeout_at = seq.FAR)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start) (h_ol : s_a.owed_len = s_b.owed_len)
    (h_k : s_a.key = s_b.key) (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ = ok (some row2))
    (h_rat_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows at_ = ok (some row))
    (hR : TcpTopRel mem laws config key s_b l' h') :
    TcpTopRel mem laws config key s_a l' h' := by
  have hr2_st : row2.state = .Listen := by rcases hr2_eq with rfl | rfl <;> exact hlis
  have hr2_ends : row2.ends = row.ends := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_bd : row2.bound = row.bound := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_gen : row2.generation = row.generation := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_now : row2.now = eff := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_owes : row2.owes = row.owes := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rst : row2.reset = row.reset := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rep : row2.reports = row.reports := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_cm : row2.cold_mask = row.cold_mask := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_tm : row2.timers = row.timers := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_snd : row2.send = row.send := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rcv : row2.recv = row.recv := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ag : row2.agreed = row.agreed := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_sk : row2.sacked = row.sacked := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ad : row2.ack_delay_ms = row.ack_delay_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ch : row2.challenge = row.challenge := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ka : row2.keep_alive_ms = row.keep_alive_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ut : row2.user_timeout_ms = row.user_timeout_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_idl : row2.idle = row.idle := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_nag : row2.nagle = row.nagle := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_tos : row2.tos = row.tos := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_hop : row2.hop_limit = row.hop_limit := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_op : row2.opened = row.opened := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ecn : row2.ecn = row.ecn := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_cc : row2.cc = row.cc := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_sc : row2.send_cold = row.send_cold := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rc : row2.recv_cold = row.recv_cold := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ro : row2.reopen = row.reopen := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rt : row2.retrans = row.retrans := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ao : row2.ack_owed = row.ack_owed := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rtt : row2.rtt = row.rtt := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rcfg : row2.rtt_config = row.rtt_config := by rcases hr2_eq with rfl | rfl <;> rfl
  have hcnt_ab : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows := h_cnta.trans h_cntb.symm
  have hslot_cases : ∀ j r, SlotSome mem s_a j r →
      (j = at_ ∧ r = row2 ∧ SlotSome mem s_b at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s_b j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_a] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.symm.trans hn1, hlt1, h_rat_b⟩
    · rw [h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.symm.trans hn1, hlt1, hr1⟩
  have hslot_b_to_a : ∀ j r, SlotSome mem s_b j r →
      (j = at_ ∧ r = row ∧ SlotSome mem s_a at_ row2) ∨ (j ≠ at_ ∧ SlotSome mem s_a j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_b] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.trans hn1, hlt1, h_rat_a⟩
    · rw [← h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.trans hn1, hlt1, hr1⟩
  have hrid : slotRecordId at_ row2 = slotRecordId at_ row := by simp [slotRecordId, hr2_gen]
  have hr2_st_eq : row2.state = row.state := hr2_st.trans hlis.symm
  have hrp_eq : rowPendingReports row2 = rowPendingReports row := by simp [rowPendingReports, hr2_rep]
  have hctx : coldTx row2 = coldTx row := by
    simp [coldTx, hr2_tos, hr2_hop, hr2_ecn, hr2_ag, hr2_sc, hr2_rcv, hr2_cc]
  have hcrx : coldRx row2 = coldRx row := by
    simp [coldRx, hr2_sc, hr2_sk, hr2_ro, hr2_rt, hr2_ag, hr2_cc, hr2_rc]
  have hrm_iff : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row2) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc; rw [hrid]
    constructor <;> intro hrm
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended, not_awaiting_rst := hrm.not_awaiting_rst
          not_pending_abort := hrm.not_pending_abort, no_abort_call := hrm.no_abort_call
          no_owed_rst := hrm.no_owed_rst, no_pending_obl := hrm.no_pending_obl
          pair_eq := fun hf => by simp [HasFourTuple, hlis] at hf
          phase_eq := by rw [hrm.phase_eq, rowPhase, rowPhase, hr2_st, hlis]
          listening_eq := by rw [hrm.listening_eq, hr2_st, hlis]
          listen_sync := fun _ => by simpa [hr2_bd, hr2_ends] using hrm.listen_sync hr2_st
          live_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          state_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          fin_called_iff := fun hf => by simp [HasFourTuple, hlis] at hf
          fin_in_closing := fun hc => by simp [hlis] at hc
          fin_sent_iff := fun hf => by simp [HasFourTuple, hlis] at hf
          snd_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          unsent_syn_no_syns := fun hf => by simp [HasFourTuple, hlis] at hf
          rcv_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          agreed_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          our_syns_ws := hrm.our_syns_ws
          ts_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          settings_sync := by simpa [hr2_nag, hr2_cc, hr2_rt, hr2_ut, hr2_ka, hr2_rep, hr2_tos, hr2_hop, hr2_op] using hrm.settings_sync
          cong_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          ecn_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          karn_sync := fun hf => by simp [HasFourTuple, hlis] at hf
          sent_before := fun hf => by simp [HasFourTuple, hlis] at hf
          written_eq := fun hf => by simp [HasFourTuple, hlis] at hf
          send_buf_bytes := fun hf => by simp [HasFourTuple, hlis] at hf
          recv_buf_bytes := fun hf => by simp [HasFourTuple, hlis] at hf
          recv_early_bytes := fun hf => by simp [HasFourTuple, hlis] at hf }
    · exact
        { in_names := hrm.in_names, not_ended := hrm.not_ended, not_awaiting_rst := hrm.not_awaiting_rst
          not_pending_abort := hrm.not_pending_abort, no_abort_call := hrm.no_abort_call
          no_owed_rst := hrm.no_owed_rst, no_pending_obl := hrm.no_pending_obl
          pair_eq := fun hf => by simp [HasFourTuple, hr2_st] at hf
          phase_eq := by rw [hrm.phase_eq, rowPhase, rowPhase, hr2_st, hlis]
          listening_eq := by rw [hrm.listening_eq, hr2_st, hlis]
          listen_sync := fun _ => by simpa [hr2_bd, hr2_ends] using hrm.listen_sync hlis
          live_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          state_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          fin_called_iff := fun hf => by simp [HasFourTuple, hr2_st] at hf
          fin_in_closing := fun hc => by simp [hr2_st] at hc
          fin_sent_iff := fun hf => by simp [HasFourTuple, hr2_st] at hf
          snd_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          unsent_syn_no_syns := fun hf => by simp [HasFourTuple, hr2_st] at hf
          rcv_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          agreed_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          our_syns_ws := hrm.our_syns_ws
          ts_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          settings_sync := by simpa [hr2_nag, hr2_cc, hr2_rt, hr2_ut, hr2_ka, hr2_rep, hr2_tos, hr2_hop, hr2_op] using hrm.settings_sync
          cong_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          ecn_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          karn_sync := fun hf => by simp [HasFourTuple, hr2_st] at hf
          sent_before := fun hf => by simp [HasFourTuple, hr2_st] at hf
          written_eq := fun hf => by simp [HasFourTuple, hr2_st] at hf
          send_buf_bytes := fun hf => by simp [HasFourTuple, hr2_st] at hf
          recv_buf_bytes := fun hf => by simp [HasFourTuple, hr2_st] at hf
          recv_early_bytes := fun hf => by simp [HasFourTuple, hr2_st] at hf }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hR.witness
  refine
    { kept := hR.kept
      clock_inv :=
        { key_eq := by rw [h_k]; exact hR.clock_inv.key_eq
          non_decreasing := hR.clock_inv.non_decreasing
          clock_eq := by rw [h_ca, ← h_cb]; exact hR.clock_inv.clock_eq
          host_time_le := by rw [h_ca, ← h_cb]; exact hR.clock_inv.host_time_le
          owed_cap_pos := by rw [h_o]; exact hR.clock_inv.owed_cap_pos
          owed_cap_ok := by rw [h_o]; exact hR.clock_inv.owed_cap_ok
          owed_len_le := by rw [h_ol, h_o]; exact hR.clock_inv.owed_len_le
          owed_start_lt := by rw [h_os, h_o]; exact hR.clock_inv.owed_start_lt
          turn_bound := fun n hn => by rw [h_t]; exact hR.clock_inv.turn_bound n (by rwa [← hcnt_ab])
          deferred_clock := by rw [h_dm, h_da, h_ca, ← h_cb]; exact hR.clock_inv.deferred_clock
          row_now_le := fun j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
            · subst j; subst r; rw [hr2_now, h_ca]
            · rw [h_ca, ← h_cb]; exact hR.clock_inv.row_now_le j r hsb }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hR.host_queue.owed_match
            refine ⟨ost, host, by rw [h_ol]; exact hl, fun k hk => by rw [h_o, h_os]; exact hg k (by rwa [← h_ol]), hnd, ?_, ?_⟩
            · intro nm e hm
              obtain ⟨j, r, en, sq, ts, hp, hs, hi, hr, hm'⟩ := hab1 nm e hm
              rcases hslot_b_to_a j r hs with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, en, sq, ts, hp, hsa, by rw [hrid]; exact hi, by rw [hr2_rst]; exact hr, hm'⟩
              · exact ⟨j, r, en, sq, ts, hp, hsa, hi, hr, hm'⟩
            · intro j r en sq ts hp hs hr
              rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; rw [hrid]; exact hab2 at_ row en sq ts hp hsb (by rwa [← hr2_rst])
              · exact hab2 j r en sq ts hp hsb hr
          deferred_rows_sync := fun ⟨j, r, hs, hne, hcd⟩ => by
            rw [h_dm]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_rows_sync ⟨at_, row, hsb, by rwa [← hr2_st_eq], by rwa [← hr2_cm]⟩
            · exact hR.host_queue.deferred_rows_sync ⟨j, r, hsb, hne, hcd⟩
          deferred_row_logged := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; rw [hrid]
              exact hR.host_queue.deferred_row_logged at_ row hsb (by rwa [← hr2_st_eq]) (by rwa [← hr2_cm])
            · exact hR.host_queue.deferred_row_logged j r hsb hne hcd
          deferred_owed_imp := by rw [h_dm, h_ol]; exact hR.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [h_dm]; exact hR.host_queue.deferred_mask_bits
          deferred_at_far := by rw [h_dm, h_da]; exact hR.host_queue.deferred_at_far
          reports_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; rw [hr2_rep]; exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) at_ row hsb
            · exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) j r hsb
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hR.host_queue.pending_reports_match
            refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rep => (hi2 nm rep).trans ⟨?_, ?_⟩⟩
            · rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; rw [hr2_rep, hrp_eq]; exact hi1 at_ row hsb
              · exact hi1 j r hsb
            · rintro ⟨j, r, hsb, hid, hmem⟩
              rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, hsa, by rw [hrid]; exact hid, by rw [hrp_eq]; exact hmem⟩
              · exact ⟨j, r, hsa, hid, hmem⟩
            · rintro ⟨j, r, hsa, hid, hmem⟩
              rcases hslot_cases j r hsa with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact ⟨at_, row, hsb, by rw [← hrid]; exact hid, by rw [← hrp_eq]; exact hmem⟩
              · exact ⟨j, r, hsb, hid, hmem⟩ }
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩ }
  · exact
      { count_ok := by rw [hcnt_ab]; exact hrows.count_ok
        gen_mono := fun j r g hs hmem => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_gen]; exact hrows.gen_mono at_ row g hsb hmem
          · exact hrows.gen_mono j r g hsb hmem
        cold_mask_sound := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hc := hrows.cold_mask_sound at_ row hsb
            exact ⟨fun ht => by rw [hr2_cm]; exact hc.1 (by rwa [← hctx]),
              fun hr => by rw [hr2_cm]; exact hc.2 (by rwa [← hcrx])⟩
          · exact hrows.cold_mask_sound j r hsb
        live_no_reset := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_rst]; exact hrows.live_no_reset at_ row hsb (by rwa [← hr2_st_eq])
          · exact hrows.live_no_reset j r hsb hne
        live_no_close_report := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_rep]; exact hrows.live_no_close_report at_ row hsb (by rwa [← hr2_st_eq])
          · exact hrows.live_no_close_report j r hsb hne
        rx_shift_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_rcv]; exact hrows.rx_shift_eq at_ row hsb
          · exact hrows.rx_shift_eq j r hsb
        pre_sync_clean := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_st_eq, hr2_snd, hr2_rcv, hr2_ag]; exact hrows.pre_sync_clean at_ row hsb
          · exact hrows.pre_sync_clean j r hsb
        send_max_le_buf := fun j r hs hft => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; simp [HasFourTuple, hr2_st] at hft
          · exact hrows.send_max_le_buf j r hsb hft
        reopen_no_syn_data := hrows.reopen_no_syn_data
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hwf := hrows.slot_wf at_ row hsb
            refine ⟨by rw [hr2_rcv]; exact hwf.1, by rw [hr2_snd]; exact hwf.2.1,
              by rw [hr2_rcv]; exact hwf.2.2.1, by rw [hr2_snd]; exact hwf.2.2.2.1,
              by rw [hr2_rcv]; exact hwf.2.2.2.2.1, by rw [hr2_sk]; exact hwf.2.2.2.2.2.1,
              by unfold TcpLayerSackInv.SackBoardInv; rw [hr2_sk, hr2_snd]; exact hwf.2.2.2.2.2.2.1,
              by rw [hr2_rcv]; exact hwf.2.2.2.2.2.2.2.1, by rw [hr2_ad]; exact hwf.2.2.2.2.2.2.2.2.1,
              by rw [hr2_ch]; exact hwf.2.2.2.2.2.2.2.2.2.1, by rw [hr2_ka]; exact hwf.2.2.2.2.2.2.2.2.2.2.1,
              by rw [hr2_ut]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.1,
              by rw [hr2_idl, hr2_ka, hr2_ut]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (fun hc => by rw [hr2_st] at hc; cases hc),
              (fun _ => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                exact ⟨by rw [hr2_tm]; exact hwk, inc, by rw [hrid]; exact hlast,
                  (hrm_iff inc).mpr hrm, by rw [hr2_gen]; exact hpos⟩),
              (fun hf => by simp [HasFourTuple, hr2_st] at hf)⟩
          · exact hrows.slot_wf j r hsb
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r, hsb, hne, hid, hrm⟩ => by
            apply hna
            rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
            · subst j; subst r; exact ⟨at_, row2, hsa, by rw [hr2_st_eq]; exact hne, by rw [hrid]; exact hid,
                by rw [← hid] at hrm ⊢; rw [← hrid]; exact (hrm_iff inc).mpr hrm⟩
            · exact ⟨j, r, hsa, hne, hid, hrm⟩)
        unique_tcb := fun i1 i2 r1 r2 hne h1 h2 hf1 hf2 => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, -⟩ | ⟨-, hb1⟩
          · subst r1; simp [HasFourTuple, hr2_st] at hf1
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · subst r2; simp [HasFourTuple, hr2_st] at hf2
            · exact hrows.unique_tcb i1 i2 r1 r2 hne hb1 hb2 hf1 hf2
        unique_listen := fun i1 i2 r1 r2 hne h1 h2 hl1 hl2 hlp => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · rw [hr2_bd]; exact hrows.unique_listen at_ i2 row r2 hne hb1 hb2 hlis hl2 (by rwa [← hr2_ends])
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; rw [hr2_bd]; exact hrows.unique_listen i1 at_ r1 row hne hb1 hb2 hl1 hlis (by rwa [← hr2_ends])
            · exact hrows.unique_listen i1 i2 r1 r2 hne hb1 hb2 hl1 hl2 hlp
        reopen_saved_sync := fun j r inc ⟨hs, hne, hlast, hrm⟩ hftw => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            have h0 := hrows.reopen_saved_sync at_ row inc
              ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩ (hr2_ro ▸ hftw)
            rw [hlis] at h0; cases h0.1
          · exact hrows.reopen_saved_sync j r inc ⟨hsb, hne, hlast, hrm⟩ hftw }
  · exact
      { rto_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_tm]; intro hne'; exact absurd hret_far hne'
          · exact hnb.rto_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        persist_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_tm]; intro hne'; exact absurd hper_far hne'
          · exact hnb.persist_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_exact := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; intro htw; rw [hr2_st] at htw; cases htw
          · exact hnb.time_wait_exact j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_only := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_tm, hr2_ro]; exact ⟨htw_far, htw_at_far⟩
          · exact hnb.time_wait_only j r hsb hne
        user_timeout_valid := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact absurd hr2_uta hne
          · exact hnb.user_timeout_valid j r hsb hne
        idle_positive_and_eligible := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_tm]; intro hne; exact absurd hidle_far hne
          · exact hnb.idle_positive_and_eligible j r hsb
        idle_deadlines_exact := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            refine ⟨by rw [hr2_tm, hidle_far, hr2_kaa, hr2_uta]; simp,
              fun _ => ⟨hr2_kaa, hr2_uta, hr2_kow⟩,
              fun _ => ⟨by rw [hr2_kaa]; simp [keepAliveDeadline, hr2_st],
                        by rw [hr2_uta]; simp [userTimeoutDeadline, hr2_st]⟩⟩
          · exact hnb.idle_deadlines_exact j r hsb
        rtt_min_floor := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_rcfg]; exact hnb.rtt_min_floor at_ row hsb
          · exact hnb.rtt_min_floor j r hsb
        timers_wake_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_tm]; exact hnb.timers_wake_eq at_ row hsb
          · exact hnb.timers_wake_eq j r hsb }
  · exact
      { owed_conn_replies := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_owes, hr2_cm] using
              hdue.owed_conn_replies at_ row inc ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · exact hdue.owed_conn_replies j r inc ⟨hsb, hne, hlast, hrm⟩
        active_open_syn_due := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_st_eq, hr2_snd, hr2_owes, hr2_cm] using
              hdue.active_open_syn_due at_ row inc ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · exact hdue.active_open_syn_due j r inc ⟨hsb, hne, hlast, hrm⟩
        ack_deadline_armed := fun j r inc idx rx ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_st_eq, hr2_ao, hr2_tm, hr2_owes, hr2_cm, hrid, h_ca, ← h_cb] using
              hdue.ack_deadline_armed at_ row inc idx rx ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · rw [h_ca, ← h_cb]; exact hdue.ack_deadline_armed j r inc idx rx ⟨hsb, hne, hlast, hrm⟩
        unacked_rto_armed := fun j r inc t0 ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_snd, hr2_rtt, hr2_tm, hr2_owes, hr2_cm, h_ca, ← h_cb] using
              hdue.unacked_rto_armed at_ row inc t0 ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · rw [h_ca, ← h_cb]; exact hdue.unacked_rto_armed j r inc t0 ⟨hsb, hne, hlast, hrm⟩
        zwp_armed := fun j r inc b ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_snd, hr2_rtt, hr2_tm, hr2_owes, hr2_cm, h_ca, ← h_cb] using
              hdue.zwp_armed at_ row inc b ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · rw [h_ca, ← h_cb]; exact hdue.zwp_armed j r inc b ⟨hsb, hne, hlast, hrm⟩
        fin_queued_progress := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_snd, hr2_owes, hr2_cm] using
              hdue.fin_queued_progress at_ row inc ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · exact hdue.fin_queued_progress j r inc ⟨hsb, hne, hlast, hrm⟩
        pending_reset_tracked := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            simpa only [RowReadyOrDeferred, hr2_rst, hr2_owes, hr2_cm] using
              hdue.pending_reset_tracked at_ row hsb
          · exact hdue.pending_reset_tracked j r hsb
        pending_report_pullable := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; rw [hr2_rep, h_rep]
            exact hdue.pending_report_pullable at_ row inc ⟨hsb, by rwa [← hr2_st_eq], by rwa [← hrid], (hrm_iff inc).mp hrm⟩
          · rw [h_rep]; exact hdue.pending_report_pullable j r inc ⟨hsb, hne, hlast, hrm⟩ }

theorem arrive_transport_listen_non_syn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (hp1 : IsPhase1Arrival mem s (.Upward (.Transport proto dg)))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨ seg.header.flags.syn = false)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now proto dg srcA dstA net bytes syns ce
    decoded seg hRel hp1 haddr hnet_of hbytes hdec hsyns hign hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hclk0_eq]
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  -- `s0` has the same `find_for = some at_` and `row` at `at_`
  obtain ⟨cs_w, hreads_w, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨res, hres, hsome, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res0 with
    | none =>
      exfalso
      exact (hnone0 rfl at_ row ⟨n_cnt, hcnt0.trans hcnt, by
        obtain ⟨n1, hn1, hlt1, -⟩ := hslot; rw [hcnt] at hn1; obtain rfl := ok_inj hn1; exact hlt1, hrow0⟩).2 hml.1
    | some j =>
      obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
      have hsj : SlotSome mem s j rj := by
        obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
        rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
        exact ⟨n2, hn2, hj_lt, hrj⟩
      rcases hmj with hc | ⟨hlj, -⟩
      · exact False.elim (hml.2 j rj hsj hc)
      · by_cases hja : j = at_
        · subst hja; exact hres0
        · exfalso
          have hnov := hrows_w.unique_listen j at_ rj row hja hsj hslot hlj.1 hlis (hlj.2.1.trans hml.1.2.1.symm)
          have hbd1 := hlj.2.2; have hbd2 := hml.1.2.2
          cases hrb1 : rj.bound <;> cases hrb2 : row.bound <;> cases hnn : net <;>
            simp [hrb1, hrb2, hnn, bounds_overlap] at hbd1 hbd2 hnov
          all_goals (subst hbd1; simp [hbd2] at hnov)
  -- `row.timers.wake = FAR` (from `slot_wf` for `Listen`) → all 5 timers in `row.timers` equal `FAR`
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis |>.1
  have hwk_eq := hnb_w.timers_wake_eq at_ row hslot
  have hfar_max : ∀ x : U64, x.val ≤ seq.FAR.val := fun x => by
    have hf : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
    rw [hf]; scalar_tac
  have htw_far : row.timers.time_wait = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.time_wait; rw [hwk_far] at hwk_eq; omega
  have hret_far : row.timers.retransmit = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.retransmit; rw [hwk_far] at hwk_eq; omega
  have hper_far : row.timers.persist = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.persist; rw [hwk_far] at hwk_eq; omega
  have hidle_far : row.timers.idle = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.idle; rw [hwk_far] at hwk_eq; omega
  have hut_far : row.user_timeout_at = seq.FAR := by
    by_contra hne
    have hft := (hnb_w.user_timeout_valid at_ row hslot hne).2.1
    simp [HasFourTuple, hlis] at hft
  have htw_at_far : row.reopen.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hide_row := hnb_w.idle_deadlines_exact at_ row hslot
  -- `arrive_row_with` advances `row.now := eff`, skips `tick` (`wake = FAR`), runs `heard`, then calls `listen`!
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  -- Compute `row2` from `alive.Conn.heard` on `row1` (in `.Listen`, `timers` stays `row.timers`!)
  obtain ⟨row2, hheard, hr2_eq, hr2_kow, hr2_kaa, hr2_uta⟩ :=
    heard_listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff hlis hidle_far hwk_eq hide_row.2.1
  have hr2_st : row2.state = .Listen := by rcases hr2_eq with rfl | rfl <;> exact hlis
  have hr2_rep : row2.reports = row.reports := by rcases hr2_eq with rfl | rfl <;> rfl
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row2
  have hcnt_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row2)) =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) j =
      if j = at_ then ok (some row2) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  -- Replacing `.Listen` row `row` at slot `at_` with `row2` preserves `TcpTopRel`!
  have hrel_replace_row2 : ∀ (s_a s_b : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv),
      s_a.owed = s_b.owed → s_a.owed_start = s_b.owed_start → s_a.owed_len = s_b.owed_len →
      s_a.key = s_b.key → s_a.turn = s_b.turn → s_a.reports_owed = s_b.reports_owed →
      s_a.deferred_mask = s_b.deferred_mask → s_a.deferred_at = s_b.deferred_at →
      s_a.clock = eff → s_b.clock = eff →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ = ok (some row2) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows at_ = ok (some row) →
      TcpTopRel mem laws config key s_b l' h' →
      TcpTopRel mem laws config key s_a l' h' :=
    fun _ _ _ _ h_o h_os h_ol h_k h_t h_rep h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR =>
      replace_listen_row2_rel at_ eff row row2 hlis htw_far hret_far hper_far hidle_far htw_at_far
        hr2_eq hr2_kow hr2_kaa hr2_uta
        h_o h_os h_ol h_k h_t h_rep h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR
  -- `Arriving` & `Dispatch = .listen w`
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      Lookup.Dispatch (held cs (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs (toHostLog l) nm (.listen w) := by
    intro cs hreads hrows
    obtain ⟨n2, hn2, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hns, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hns, hpeq⟩)
    have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
      (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨hnt, hw_mem, hwtk⟩, congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)⟩
  -- `arrive_row_with` reduces to `listen` on `row2`!
  have harr_row_listen : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    unfold arrive_row_with
    rw [hi_eq, bind_ok, hwk_rch, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [show ({ row with now := eff } : conn.Conn Bf Rn) = row1 from rfl, hheard, bind_ok, hr2_st]
    simp only [hends, bind_ok, hl_ok]
  -- Check `reported` flag: `row2.reports.pending = row.reports.pending`, so `reports_owed` is unchanged!
  have hrep_idem : (if row2.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    rw [hr2_rep]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    unfold Tcp.tick_row_for_take
    rw [hmut, bind_ok, uncurry_apply_pair]; dsimp only
    rw [hi_eq, bind_ok, hwk_rch, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, htw_at_far, Bool.and_false, bind_ok, hlis, uncurry_apply_pair]
    cases hp : row.reports.pending with
    | false => simp [hp, s0_ticked, row1, hlis]
    | true =>
      have hro_t : s0.reports_owed = true := by
        cases hro : s0.reports_owed with
        | true => rfl
        | false =>
          exfalso
          have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
          rw [hp] at this; cases this
      simp only [hp, ↓reduceIte, s0_ticked, row1, hlis]
      congr 2; cases s0; simp at hro_t; simp [hro_t]
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    rw [hr1_id, hheard, bind_ok, hr2_st]
    simp only [hends, bind_ok, hl_ok]
  -- Flag bit bridges
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes key).clock l now
  -- Helper when `listen` returns `(.None, row2)` (RST = true, or RST = false ∧ ACK = false ∧ SYN = false)
  have hfinish_none : (seg.header.flags.rst = true ∨ (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧ seg.header.flags.syn = false)) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row2) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
    have hrwor_false : Tcp.row_would_owe_reset mem s0 at_ sg eff = ok false := by
      unfold Tcp.row_would_owe_reset
      rw [hrow0, bind_ok]; dsimp only
      obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
      rw [hbr, bind_ok]
      rcases hcase with hr | ⟨hr, ha, -⟩
      · have hbt : br = true := by
          cases br with
          | true => rfl
          | false => exact absurd (hrst_iff.mpr hr) (by simp [hbr_f.mp rfl])
        simp [hbt]
      · have hbf : br = false := by
          cases br with
          | false => rfl
          | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hr] at this; cases this
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have htw_f : conn.Conn.time_wait_due
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row eff = ok false := by
          unfold conn.Conn.time_wait_due; rw [hlis]; simp
        have hret_f : seq.reached row.timers.retransmit eff = ok false := by
          unfold seq.reached; rw [hret_far]; simp
        have hut_f : seq.reached row.user_timeout_at eff = ok false := by
          unfold seq.reached; rw [hut_far]; simp
        rw [htw_f, bind_ok, hret_f, bind_ok, hut_f, bind_ok]
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hlis]
        obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
        rw [hba]
        cases ba with
        | false => rfl
        | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [ha] at this; cases this
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row2), reports_owed := s0.reports_owed }
    have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
      rw [htk_eq]
      unfold Tcp.take_general
      rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
      rw [hdec, bind_ok]; dsimp only
      rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]
      by_cases hfull : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed)
      · simp only [hfull, ↓reduceIte, hrwor_false, bind_ok, Bool.false_eq_true, htick_take, uncurry_apply_pair,
          hmut2, harr_row_listen1 .None row2 hl_ok, hr2_st]
        dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
      · simp only [hfull, ↓reduceIte, htick_take, bind_ok, Bool.false_eq_true, uncurry_apply_pair,
          hmut2, harr_row_listen1 .None row2 hl_ok, hr2_st]
        dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
    have harr := htake_arr (.Row at_) s2 htake_ok
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok : TcpProtoSpec.ListenOk arr.arrival .ignore := by
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr, ha, hs⟩)
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel hrec heff hhost_le
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := hrel_replace_row2 s2 s1 _ _ ho0 hos0 hol0 hk0 ht0 hrep0 hdm0 hda0 hclk0_eq rfl
      (hcnt_b.trans hcnt0) rfl
      (fun j hne => by dsimp only [s2, s1]; rw [hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
      (by dsimp only [s2]; rw [hrow_b at_]; simp) hrow_at hRel1
    exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[.host he], hRel2, hAt, hOT,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hsyn : seg.header.flags.syn = false := by
        rcases hnon_syn with h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hsyn⟩)
    | true =>
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row2) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row2), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, hitem_rep⟩ :=
        hs2_some (by simp)
      have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
        rw [htk_eq]
        unfold Tcp.take_general
        rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
        rw [hdec, bind_ok]; dsimp only
        rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfind0, bind_ok]; dsimp only
        rw [(owedLaw laws).as_ref, bind_ok]
        simp only [howed_len_ne, ↓reduceIte, htick_take, bind_ok, Bool.false_eq_true, uncurry_apply_pair,
          hmut2, harr_row_listen1 (.Reset sg.ack) row2 hl_ok, hr2_st, hends]
        dsimp only [s0_row, s0_ticked] at howe ⊢
        rw [hrep_idem, bind_ok, howe, bind_ok]
      have harr := htake_arr (.Row at_) s2 htake_ok
      have hitem_pair : endsToPair item.ends = arr.pair := by
        rw [hitem_ends, hpair_eq]
        cases srcA with
        | V4 a =>
          cases dstA with
          | V4 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
          | V6 _ => simp [network_of] at hnet_of
        | V6 a =>
          cases dstA with
          | V4 _ => simp [network_of] at hnet_of
          | V6 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
        rw [hpair_eq]; exact hnet_pair _ _
      obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
        build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      have hs2_clk : s2.clock = eff := by
        have hclk2 : s2.clock = s0_row.clock := by
          unfold Tcp.owe_with at howe
          obtain ⟨back_o, hmut_o, -⟩ := (owedLaw laws).as_mut s0_row.owed
          rw [hmut_o, bind_ok] at howe; simp only [uncurry] at howe
          have hnf : ¬ (s0_row.owed_len >= Slice.len ((owedLaw laws).view s0_row.owed)) := by
            intro hge; have : (Slice.len ((owedLaw laws).view s0_row.owed)).val ≤ s0_row.owed_len.val := hge
            rw [Slice.len_val, ho0, hol0] at this; omega
          simp only [hnf, ↓reduceIte] at howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          obtain ⟨_, _, howe⟩ := bind_ok_inv howe
          rw [← ok_inj howe]
        exact hclk2.trans hclk0_eq
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel hrec heff hhost_le
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs hreads hrows => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
          exact ⟨hloc_eq, hacc, hrep_ok, w, hd, hh, ⟨hdisc_false, hrst, hack, hrst_ok⟩⟩)
        (fun _ _ _ hc => by simp [he] at hc)
        (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
        (by simp [ev, CallsEv.above, tookAbove, answer])
        (by simp [ev, CallsEv.up, ups, answer])
        (by simp [ev, CallsEv.down, downs, answer])
        rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
        (hs2_rep.trans hrep0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch
      have hRel2 := hrel_replace_row2 s2 s2_base _ _ rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        (by rw [hs2_rows]; exact hcnt_b.trans hcnt0) rfl
        (fun j hne => by dsimp only [s2_base]; rw [hs2_rows, hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
        (by rw [hs2_rows, hrow_b at_]; simp) hrow_at hRel_base
      exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[ev], hRel2, hAt, hOT,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## Complete `ArriveObl` for `Untaken` (`s.owed_len = cap`, right disjunct of `ArriveObl`) -/

theorem arrive_transport_untaken {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hp1 : IsPhase1Arrival mem s (.Upward (.Transport proto dg)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hunt : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none ∨
      ∃ at_ sg eff,
        Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) ∧
        Tcp.row_would_owe_reset mem s at_ sg eff = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now proto dg srcA dstA net bytes syns ce
    decoded seg hRel hp1 haddr hnet_of hbytes hdec hsyns hign hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have heq0_full : TcpRowsEquiv mem s0 s1 :=
    ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hclk0_eq]
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hfull0 : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hol0, ho0]; exact hfull
  have howes_prep : OwesPrepare (tcpTakes mem) s now :=
    hprep (by rw [hfull]; exact hRel.clock_inv.owed_cap_pos)
  -- Extract `cs` via `Classical.choose hRel.witness` so `hut_valid` matches directly!
  let cs := Classical.choose hRel.witness
  have hwit := Classical.choose_spec hRel.witness
  have hreads := hwit.1
  have hrows := hwit.2.1
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  -- Prove both `htake_ok` (`ok (.Untaken, s0)`) and `controlOnly`!
  have hboth :
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Untaken, s0) ∧
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    rcases hunt with hfind | ⟨at_, sg', eff2, hclk2, hsg', hfind, hrwor⟩
    · -- Case 1: `find_for = none`
      have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
        obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
          decoded.fields.source_port decoded.fields.destination_port
        cases res with
        | none => exact hres
        | some j =>
          exfalso
          obtain ⟨rj, hsj, hm⟩ := hsome j rfl
          obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
          rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
          obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
            decoded.fields.source_port decoded.fields.destination_port
          rw [hfind] at hres1; obtain rfl := ok_inj hres1
          rcases hm with hc | ⟨hl, -⟩
          · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).1 hc
          · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).2 hl
      have htk : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Untaken, s0) := by
        rw [htk_eq]; unfold Tcp.take_general
        rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
        rw [hdec, bind_ok]; dsimp only
        rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfind0, bind_ok]; dsimp only
        rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull0, ↓reduceIte]
      refine ⟨htk, cs, hreads, Or.inl ?_⟩
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      constructor
      · intro p hp heqs
        obtain ⟨j, rj, hsj, hft, hns, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
        have hp_pair : endsToPair rj.ends =
            ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
             ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
          rw [hpeq]
          obtain ⟨h1, h2, h3, h4⟩ := heqs
          rw [hph_hdr, hseg_hdr] at h3 h4
          cases p with
          | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
        exact (hnone1 rfl j rj hsj).1
          ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hns, hp_pair⟩)
      · intro w hw heqs
        obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
        obtain ⟨hp_w, ha_w⟩ := heqs
        rw [hph_hdr, hseg_hdr] at hp_w
        have htk_w : (⟨boundToAddr rj.bound, UInt16.ofNat rj.ends.local_port.val, none⟩ :
            Lookup.Awaits AddressesRoutes.Address).takes
            ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
             ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
          unfold Lookup.Awaits.takes
          rw [hweq]
          refine ⟨hp_w, fun a ha => ?_, fun _ h => by rw [← hweq] at h; cases h⟩
          rcases ha_w with hnone_w | hsome_w
          · rw [hnone_w] at ha; cases ha
          · rw [hsome_w] at ha; exact (Option.some.inj ha).symm
        exact (hnone1 rfl j rj hsj).2
          ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk_w⟩)
    · -- Case 2: `find_for = some at_` and `row_would_owe_reset = ok true`
      rw [hclk] at hclk2; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk2)
      rw [hsg] at hsg'; obtain rfl := ok_inj hsg'
      obtain ⟨res1, hres1, hsome1, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      obtain ⟨row, hslot, hmatch⟩ := hsome1 at_ rfl
      have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
        obtain ⟨_, _, _, hr⟩ := hslot; exact hr
      have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
        obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
          decoded.fields.source_port decoded.fields.destination_port
        have hslot0 : SlotSome mem s0 at_ row := by
          obtain ⟨n1, hn1, hlt1, hr1⟩ := hslot
          exact ⟨n1, hcnt0.trans hn1, hlt1, (hrow0_eq at_).trans hr1⟩
        cases res0 with
        | none =>
          exfalso
          rcases hmatch with hc | ⟨hl, -⟩
          · exact (hnone0 rfl at_ row hslot0).1 hc
          · exact (hnone0 rfl at_ row hslot0).2 hl
        | some j =>
          obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
          have hsj : SlotSome mem s j rj := by
            obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
            rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
            exact ⟨n2, hn2, hj_lt, hrj⟩
          by_cases hja : j = at_
          · subst hja; exact hres0
          · exfalso
            rcases hmatch with hc | ⟨hl, hnoc⟩
            · rcases hmj with hcj | ⟨-, hnocj⟩
              · have hne := hrows.unique_tcb j at_ rj row hja hsj hslot hcj.1 hc.1
                apply hne
                have hp1_e := (matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mp hcj
                have hp2_e := (matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hc
                have heq_p : endsToPair rj.ends = endsToPair row.ends := hp1_e.2.2.trans hp2_e.2.2.symm
                -- `endsToPair` is injective!
                have hlp : rj.ends.local_port = row.ends.local_port :=
                  (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun p => p.localSocket.port) heq_p)
                have hrp : rj.ends.remote_port = row.ends.remote_port :=
                  (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun p => p.remoteSocket.port) heq_p)
                have hloc := congrArg (fun p => p.localSocket.address) heq_p
                have hrem := congrArg (fun p => p.remoteSocket.address) heq_p
                cases hn1 : rj.ends.network <;> cases hn2 : row.ends.network <;>
                  simp only [endsToPair, hn1, hn2] at hloc hrem
                · have h1 := (TcpLayerDispatch.bv32_inj _ _).mp (AddressesRoutes.Address.v4.inj hloc)
                  have h2 := (TcpLayerDispatch.bv32_inj _ _).mp (AddressesRoutes.Address.v4.inj hrem)
                  have hnet_eq : rj.ends.network = row.ends.network := by rw [hn1, hn2, h1, h2]
                  cases he1 : rj.ends; cases he2 : row.ends
                  rw [he1, he2] at hlp hrp hnet_eq; simp only at hlp hrp hnet_eq; subst hlp hrp hnet_eq; rfl
                · cases hloc
                · cases hloc
                · have h1 := (TcpLayerDispatch.bv128_inj _ _).mp (AddressesRoutes.Address.v6.inj hloc)
                  have h2 := (TcpLayerDispatch.bv128_inj _ _).mp (AddressesRoutes.Address.v6.inj hrem)
                  have hnet_eq : rj.ends.network = row.ends.network := by rw [hn1, hn2, h1, h2]
                  cases he1 : rj.ends; cases he2 : row.ends
                  rw [he1, he2] at hlp hrp hnet_eq; simp only at hlp hrp hnet_eq; subst hlp hrp hnet_eq; rfl
              · exact hnocj at_ row hslot0 hc
            · rcases hmj with hcj | ⟨hlj, -⟩
              · exact hnoc j rj hsj hcj
              · have hnov := hrows.unique_listen j at_ rj row hja hsj hslot hlj.1 hl.1 (hlj.2.1.trans hl.2.1.symm)
                have hbd1 := hlj.2.2; have hbd2 := hl.2.2
                cases hrb1 : rj.bound <;> cases hrb2 : row.bound <;> cases hnn : net <;>
                  simp [hrb1, hrb2, hnn, bounds_overlap] at hbd1 hbd2 hnov
                all_goals (subst hbd1; simp [hbd2] at hnov)
      have hrwor0 : Tcp.row_would_owe_reset mem s0 at_ sg eff = ok true := by
        unfold Tcp.row_would_owe_reset at hrwor ⊢
        rw [hrow0_eq at_]; exact hrwor
      have htk : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Untaken, s0) := by
        rw [htk_eq]; unfold Tcp.take_general
        rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
        rw [hdec, bind_ok]; dsimp only
        rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfind0, bind_ok]; dsimp only
        rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull0, ↓reduceIte]
        rw [hrwor0, bind_ok]; simp only [↓reduceIte]
      -- Split directly on `hmatch`: `MatchesPeerConn` (HasFourTuple) vs `MatchesPeerListen` (`row.state = .Listen`)!
      rcases hmatch with hconn | ⟨hlis_m, hnoc⟩
      · -- TCB match (`HasFourTuple row.state`)
        have hf := (hrows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hconn.1
        obtain ⟨inc, hlast, hrm, -⟩ := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have huna_ok : ∀ r', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r') →
            r'.send.una.val < 2 ^ 62 := fun r' hr' => by
          rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
          have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
          have hmax_lt := hf.2.2.2.2.1
          have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hf.2.2.1 hf.2.2.2.1
          omega
        obtain ⟨b, hb, hb_t, -⟩ := row_would_owe_reset_spec mem s at_ sg eff huna_ok ⟨some row, hrow_at⟩
        rw [hrwor] at hb; obtain rfl := ok_inj hb
        obtain ⟨hrst0, hdisj⟩ := hb_t row hrow_at rfl
        have hrst_f : seg.header.flags.rst = false := by
          cases h1 : seg.header.flags.rst with
          | false => rfl
          | true => exfalso; have := hrst_iff.mpr h1; simp [hrst0] at this
        have hft_row : HasFourTuple row.state := hconn.1
        have hact_row : ActiveRowInc mem laws s cs l at_ row inc :=
          ⟨hslot, (by intro hc; simp [HasFourTuple, hc] at hft_row), hlast, hrm⟩
        have hcur := current_of_active_row hreads hlast hrm
        have hpair_c := ((matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hconn).2.2
        have hinc_pair : inc.pair =
            ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
             ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
          rw [← hrm.pair_eq hconn.1, hpair_c]
        have huna_lt_eo : row.send.una.val < row.send.max.val →
            (TcpProtoSpec.earliestOutstanding inc.agreed inc.proto).isSome = true := by
          intro hlt_um
          have hiss_lt_max : row.send.iss.val < row.send.max.val := Nat.lt_of_le_of_lt hf.2.1 hlt_um
          obtain ⟨hiss_s, huna_s, hnxt_s, -⟩ := hrm.snd_sync hconn.1 hiss_lt_max
          unfold TcpProtoSpec.earliestOutstanding
          have hne_un : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val := by
            intro heq
            have hd := congrArg UInt32.toNat heq
            simp only [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat] at hd
            have hdiff := hf.2.2.2.2.2.1
            omega
          simp [hiss_s, huna_s, hnxt_s, hne_un]
        refine ⟨htk, cs, hreads, Or.inr (Or.inr ⟨by rw [hph_hdr]; exact hrst_f,
          slotRecordId at_ row, hrm.in_names, inc, inc.log, hcur, hrm.not_ended,
          by rw [hinc_pair], by rw [hinc_pair],
          by rw [hinc_pair, hph_hdr, hseg_hdr], by rw [hinc_pair, hph_hdr, hseg_hdr], ?_⟩)⟩
        rcases hdisj with htw_st | ⟨-, hlt_um⟩ | hut_r | hcl | ⟨hlis, -⟩ | ⟨hss, hack_ne⟩ | ⟨hsr, hack_ne⟩
        · -- `time_wait_due = ok true` → `row.state = .TimeWait`
          have := (hrm.state_sync hconn.1).1
          rw [htw_st] at this; exact Or.inr (Or.inl this)
        · exact Or.inr (Or.inr (Or.inl (huna_lt_eo hlt_um)))
        · -- `seq.reached user_timeout_at eff = ok true` → `user_timeout_at ≠ FAR`
          have hut_ne : row.user_timeout_at ≠ seq.FAR := by
            intro heq; unfold seq.reached at hut_r; rw [heq] at hut_r; simp at hut_r
          obtain ⟨hut_ms_ne, -, hlt_or_ka⟩ := hwit.2.2.1.user_timeout_valid at_ row hslot hut_ne
          rcases hlt_or_ka with hlt_um | ⟨hka_ms_ne, -⟩
          · exact Or.inr (Or.inr (Or.inl (huna_lt_eo hlt_um)))
          · have hut_is : (userTimeoutNow (entries inc.log)).isSome = true := by
              rw [hrm.settings_sync.2.2.2.1]; simp [hut_ms_ne]
            have hka_is : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true := by
              rw [hrm.settings_sync.2.2.2.2.1]; simp [hka_ms_ne]
            exact Or.inr (Or.inr (Or.inr ⟨hut_is, hka_is⟩))
        · exact False.elim (by simp [HasFourTuple, hcl] at hft_row)
        · exact False.elim (by simp [HasFourTuple, hlis] at hft_row)
        · have hph : phase inc.agreed inc.proto = .synSent := by
            have hlt : row.send.iss.val < row.send.max.val := by
              have hle : row.send.iss.val ≤ row.send.max.val := Nat.le_trans hf.2.1 (Nat.le_trans hf.2.2.1 hf.2.2.2.1)
              have hne : row.send.max.val ≠ row.send.iss.val := fun hv => hconn.2.1 hss (UScalar.eq_of_val_eq hv)
              omega
            rw [hrm.phase_eq, rowPhase, hss]; simp [hlt]
          have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
          exact Or.inl ⟨Or.inl hph, by rw [hph_hdr]; exact hack_t⟩
        · have hph : phase inc.agreed inc.proto = .synReceived := by
            rw [hrm.phase_eq, rowPhase, hsr]
          have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
          exact Or.inl ⟨Or.inr hph, by rw [hph_hdr]; exact hack_t⟩
      · -- Listener match (`row.state = .Listen`)
        have hlis := hlis_m.1
        have hwk_far : row.timers.wake = seq.FAR := (hrows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis |>.1
        have hwk_eq := hwit.2.2.1.timers_wake_eq at_ row hslot
        have hfar_max : ∀ x : U64, x.val ≤ seq.FAR.val := fun x => by
          have hf : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
          rw [hf]; scalar_tac
        have hret_far : row.timers.retransmit = seq.FAR := by
          apply UScalar.eq_of_val_eq; have := hfar_max row.timers.retransmit; rw [hwk_far] at hwk_eq; omega
        have hut_far : row.user_timeout_at = seq.FAR := by
          by_contra hne
          have hft := (hwit.2.2.1.user_timeout_valid at_ row hslot hne).2.1
          simp [HasFourTuple, hlis] at hft
        -- Unfold `hrwor` on `Listen` to get `RST = false` and `ACK = true`!
        unfold Tcp.row_would_owe_reset at hrwor
        rw [hrow_at, bind_ok] at hrwor; dsimp only at hrwor
        obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
        rw [hbr, bind_ok] at hrwor
        have hbr_false : br = false := by
          cases br with
          | false => rfl
          | true => simp at hrwor
        have hrst_f : seg.header.flags.rst = false := by
          have hr0 := hbr_f.mp hbr_false
          cases h1 : seg.header.flags.rst with
          | false => rfl
          | true => exfalso; have := hrst_iff.mpr h1; simp [hr0] at this
        rw [hbr_false] at hrwor; simp only [Bool.false_eq_true, ↓reduceIte] at hrwor
        have htw_f : conn.Conn.time_wait_due
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row eff = ok false := by
          unfold conn.Conn.time_wait_due; rw [hlis]; simp
        have hret_f : seq.reached row.timers.retransmit eff = ok false := by unfold seq.reached; rw [hret_far]; simp
        have hut_f : seq.reached row.user_timeout_at eff = ok false := by unfold seq.reached; rw [hut_far]; simp
        rw [htw_f, bind_ok, hret_f, bind_ok, hut_f, bind_ok] at hrwor
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hlis] at hrwor
        obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
        rw [hba] at hrwor; obtain rfl := ok_inj hrwor
        have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hba_t.mp rfl])
        refine ⟨htk, cs, hreads, Or.inr (Or.inl ⟨by rw [hph_hdr]; exact hrst_f,
          by rw [hph_hdr]; exact hack_t, ?_, ?_⟩)⟩
        · intro p hp heqs
          obtain ⟨j, rj, hsj, hft, hns, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
          have hp_pair : endsToPair rj.ends =
              ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
               ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
            rw [hpeq]
            obtain ⟨h1, h2, h3, h4⟩ := heqs
            rw [hph_hdr, hseg_hdr] at h3 h4
            cases p with
            | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
          exact hnoc j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hns, hp_pair⟩)
        · let w : Lookup.Awaits AddressesRoutes.Address :=
            ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
          refine ⟨w, (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩, ?_, ?_⟩
          · dsimp only [w]; rw [hph_hdr, hseg_hdr, hlis_m.2.1]
          · have htk_w := ((matchesPeerListen_iff_takes row srcA dstA net
              decoded.fields.source_port decoded.fields.destination_port hnet_of).mp hlis_m).2
            unfold Lookup.Awaits.takes at htk_w
            cases ha_w : w.address with
            | none => exact Or.inl rfl
            | some a => exact Or.inr (congrArg some (htk_w.2.1 a ha_w))
  obtain ⟨htk, hctrl⟩ := hboth
  have harr := htake_arr .Untaken s0 htk
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .clockTick t
  obtain ⟨hRel1, hAt, hOT⟩ := step_noop_event
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
  exact ⟨.Done, s0, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    tcpTopRel_of_rowsEquiv heq0_full hRel1, hAt, hOT⟩⟩

end TcpLayerTopHandshakeArriveDispatch
