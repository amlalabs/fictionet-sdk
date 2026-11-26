import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopHandshakeHostLog
import TcpLayerTopHandshakeTakeRow
import TcpLayerDispatch
import TcpLayerCalls
import TcpLayerTopHandshakeRecovery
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

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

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
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h12
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h23
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12,
    a13.trans b13, fun j => (a14 j).trans (b14 j)⟩

/-- A `RowMatchesInc` reads `l` only through `names`, `awaitsAt nm` and `subLog nm`. -/
private theorem rowMatchesInc_of_log_agree {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hn : names (toHostLog l') = names (toHostLog l))
    (ha : awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l))
    (hs : subLog nm (toHostLog l') = subLog nm (toHostLog l))
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l' nm row inc :=
  { h with
    in_names := by rw [hn]; exact h.in_names
    listen_sync := fun hst => by rw [ha, hs]; exact h.listen_sync hst
    syn_recv_listen_carried := fun h1 h2 h3 => by
      rw [ha]; exact h.syn_recv_listen_carried h1 h2 h3 }

/-- `RowMatchesInc` is unchanged by appending an event whose host image is one non-`.conn` event. -/
theorem rowMatchesInc_snoc_non_conn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {he : HostEv Msg}
    (hthl : toHostLog l' = toHostLog l ++ [he]) (hnc : ∀ n x, he ≠ .conn n x)
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} :
    RowMatchesInc lwB lwE l' nm row inc ↔ RowMatchesInc lwB lwE l nm row inc := by
  have hn : names (toHostLog l') = names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have ha : awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l) := by
    rw [hthl]; exact awaitsAt_snoc_non_conn nm _ he hnc
  have hs : subLog nm (toHostLog l') = subLog nm (toHostLog l) := by
    rw [hthl]; exact subLog_snoc_non_conn nm _ he hnc
  exact ⟨rowMatchesInc_of_log_agree hn.symm ha.symm hs.symm, rowMatchesInc_of_log_agree hn ha hs⟩

/-- The live incarnation of a row that holds a 4-tuple (`RowsInv.slot_wf`, last clause). -/
theorem slot_tcb_inc {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
      row.generation.val > 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    inc, hlast, hrm, hpos⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  exact ⟨inc, hlast, hrm, hpos⟩

/-- An unended log whose last OPEN is not passive, but which has an OPEN, was opened actively. -/
private theorem activeOpen_of_open_not_listens (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

private theorem tcpTopRel_of_owed_view_eq {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hview : (owedLaw laws).view s0.owed = (owedLaw laws).view s.owed)
    (hstart : s0.owed_start = s.owed_start) (hlen : s0.owed_len = s.owed_len)
    (hkey : s0.key = s.key) (hturn : s0.turn = s.turn)
    (hrep : s0.reports_owed = s.reports_owed) (hadv : s0.advice_owed = s.advice_owed)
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
      no_wire_close := hRel.no_wire_close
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
              fun nm e hm => let ⟨i, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
                ⟨i, r, en, sq, ts, hp, tp, tv, te, (hslot_iff i r).mpr hs, hi, hr, hm'⟩,
              fun i r en sq ts hp tp tv te hs hr =>
                hab2 i r en sq ts hp tp tv te ((hslot_iff i r).mp hs) hr⟩
          deferred_rows_sync := fun ⟨i, r, hs, hne, hcd⟩ => by
            rw [hdm]; exact hRel.host_queue.deferred_rows_sync ⟨i, r, (hslot_iff i r).mp hs, hne, hcd⟩
          deferred_row_logged := fun i r hs hne hcd => by
            rw [hda]; exact hRel.host_queue.deferred_row_logged i r ((hslot_iff i r).mp hs) hne hcd
          deferred_owed_imp := by rw [hdm, hlen]; exact hRel.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [hdm]; exact hRel.host_queue.deferred_mask_bits
          deferred_at_far := by rw [hdm, hda]; exact hRel.host_queue.deferred_at_far
          reports_owed_sound := fun hf i r hs =>
            hRel.host_queue.reports_owed_sound (by rwa [← hrep]) i r ((hslot_iff i r).mp hs)
          advice_owed_sound := fun hf i r hs =>
            hRel.host_queue.advice_owed_sound (by rwa [← hadv]) i r ((hslot_iff i r).mp hs)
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
          est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
          echo_negotiated := fun i r hs => hrows.echo_negotiated i r ((hslot_iff i r).mp hs)
          rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
          retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
          syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
          ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
          receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
          pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
          send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
          listen_start_clean := hrows.listen_start_clean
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
          persist_at_una := fun i r inc ha => by
            rw [hclk]
            exact hnb.persist_at_una i r inc (hact_mp i r inc ha)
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
          fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc (hact_mp i r inc ha)
          fin_queued_progress := fun i r inc ha => by
            rw [hclk]; exact hdue.fin_queued_progress i r inc (hact_mp i r inc ha)
          unsent_progress := fun i r inc ha => by
            rw [hclk]; exact hdue.unsent_progress i r inc (hact_mp i r inc ha)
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
  obtain ⟨hl_t, -, -, haw, -⟩ := hrm.listen_sync hlis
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
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    recordAt cs (toHostLog l) (slotRecordId i row) = ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨inc, hlast, hrm, -⟩ := slot_tcb_inc hrows hslot hft
  have hcur := current_of_active_row hreads hlast hrm
  have hpair : inc.pair = endsToPair row.ends := (hrm.pair_eq hft).symm
  unfold recordAt stateOf
  rw [hcur]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens inc.log hany hnl
    simp [hph, hnl, hao, hpair]
  · simp [hph, hpair]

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
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      right; right
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      refine ⟨i, row, hslot, hid, hft, ?_⟩
      rw [← hid]; exact recordAt_tcb hreads hrows hslot hft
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
        endsToPair row.ends = p := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hp⟩
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨_, _, _, _, _, h0⟩ | ⟨i, row, hslot, _, hft, h0⟩
    · rw [h0] at hp; cases hp
    · rw [h0] at hp; cases hp
    · rw [h0] at hp
      simp only [List.mem_singleton] at hp
      exact ⟨i, row, hslot, hft, hp.symm⟩
  · rintro ⟨i, row, hslot, hft, hpeq⟩
    obtain ⟨inc, -, hrm, -⟩ := slot_tcb_inc hrows hslot hft
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_tcb hreads hrows hslot hft, hpeq]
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
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨i, row, hslot, _, hlis, h0⟩ | ⟨_, _, _, _, _, h0⟩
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
      · rintro ⟨hft, hlp, hrp, hnet_m⟩
        refine ⟨hft, ?_⟩
        cases hrn : row.ends.network with
        | V4 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
        | V6 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
      · rintro ⟨hft, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hlp, hrp, ?_⟩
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
      · rintro ⟨hft, hlp, hrp, hnet_m⟩
        refine ⟨hft, ?_⟩
        cases hrn : row.ends.network with
        | V4 _ _ => rw [hrn] at hnet_m; exact False.elim hnet_m
        | V6 l r =>
          rw [hrn] at hnet_m; obtain ⟨rfl, rfl⟩ := hnet_m
          simp only [endsToPair, hrn, hlp, hrp, tcpToAddr]
      · rintro ⟨hft, heq⟩
        have hlp : row.ends.local_port = dp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.localSocket.port) heq)
        have hrp : row.ends.remote_port = sp :=
          (TcpLayerDispatch.u16_ofNat_inj _ _).mp (congrArg (fun x => x.remoteSocket.port) heq)
        have hloc := congrArg (fun x => x.localSocket.address) heq
        have hrem := congrArg (fun x => x.remoteSocket.address) heq
        refine ⟨hft, hlp, hrp, ?_⟩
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
      r.data = [] ∧
      r.options = (if item.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat item.ts_val.val) (UInt32.ofNat item.ts_ecr.val)]
      else []) := by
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
      options := if item.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat item.ts_val.val) (UInt32.ofNat item.ts_ecr.val)]
      else []
      data := [] }
  let r : TcpProtoSpec.Segment := TcpProtoSpec.WireRoundTrip.sent net_r raw
  let bs : TcpProtoSpec.Bytes := TcpProtoSpec.WireRoundTrip.encode net_r raw
  have hopt : TcpProtoSpec.WireRoundTrip.OptionsEncodable raw.options := by
    cases htp : item.ts_present with
    | false =>
      refine ⟨fun _ h => by simp [raw, htp] at h, by simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes]⟩
    | true =>
      refine ⟨fun o h => by simp [raw, htp] at h; subst h; trivial,
        by simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4]⟩
  have hlen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf raw.options).length + raw.data.length ≤
      TcpProtoSpec.maxSegmentLen net_r := by
    cases htp : item.ts_present <;> cases net_r <;>
      simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
        TcpProtoSpec.WireRoundTrip.be4, TcpProtoSpec.maxSegmentLen]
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
    (heff : eff.val = max s.clock.val now.val)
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
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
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
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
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
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ hrows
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
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc n1, recordAt_snoc_non_conn cs _ he hnc n2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne
        rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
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
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨(hslot_iff i row).mp h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s' (l ++ [ev]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key s' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs (l ++ [ev]) ∧ DueInv mem laws s' cs (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        { count_ok := by rw [hs'_rows]; exact hrows.count_ok
          gen_mono := fun i row g hslot hmem =>
            hrows.gen_mono i row g ((hslot_iff i row).mp hslot) (by rwa [hnames] at hmem)
          cold_mask_sound := fun i row hslot => hrows.cold_mask_sound i row ((hslot_iff i row).mp hslot)
          live_no_reset := fun i row hslot => hrows.live_no_reset i row ((hslot_iff i row).mp hslot)
          live_no_close_report := fun i row hslot => hrows.live_no_close_report i row ((hslot_iff i row).mp hslot)
          est_fin_none := fun i row hslot => hrows.est_fin_none i row ((hslot_iff i row).mp hslot)
          echo_negotiated := fun i row hslot => hrows.echo_negotiated i row ((hslot_iff i row).mp hslot)
          rx_shift_eq := fun i row hslot => hrows.rx_shift_eq i row ((hslot_iff i row).mp hslot)
          retrans_limits_wf := fun i row hslot => hrows.retrans_limits_wf i row ((hslot_iff i row).mp hslot)
          syn_una_iss_sync := fun i row hslot => hrows.syn_una_iss_sync i row ((hslot_iff i row).mp hslot)
          ts_offset_sync := fun i row hslot => hrows.ts_offset_sync i row ((hslot_iff i row).mp hslot)
          receive_shift_sync := fun i row hslot => hrows.receive_shift_sync i row ((hslot_iff i row).mp hslot)
          pre_sync_clean := fun i row hslot => hrows.pre_sync_clean i row ((hslot_iff i row).mp hslot)
          send_max_le_buf := fun i row hslot => hrows.send_max_le_buf i row ((hslot_iff i row).mp hslot)
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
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
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, -⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
              hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
          unique_tcb := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          unique_listen := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono
              (by rw [hs'_clk]; exact hclk_le)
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
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hq => by
            rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl a3))
            · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
          unsent_progress := fun i row inc ha hft hns hlen hum => by
            rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
          pending_reset_tracked := fun i row hslot =>
            hdue.pending_reset_tracked i row ((hslot_iff i row).mp hslot)
          pending_report_pullable := fun i row inc ha => by
            rw [hs'_rep]; exact hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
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
                obtain ⟨i, row, ends0, sq0, tos0, hop0, tp0, tv0, te0, hslot, hid, hrst, hm⟩ :=
                  host_ab1 nm entry hmem
                exact ⟨i, row, ends0, sq0, tos0, hop0, tp0, tv0, te0, (hslot_iff i row).mpr hslot, hid, hrst, hm⟩
              · intro i row ends0 sq0 tos0 hop0 tp0 tv0 te0 hslot hrst
                exact host_ab2 i row ends0 sq0 tos0 hop0 tp0 tv0 te0 ((hslot_iff i row).mp hslot) hrst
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
            advice_owed_sound := fun h0 i row hslot =>
              hRel.host_queue.advice_owed_sound (by rwa [hs'_adv] at h0) i row ((hslot_iff i row).mp hslot)
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, hprs, hnd, hiff1, hiff2⟩ := hRel.host_queue.pending_reports_match
              exact ⟨prs, hprs, hnd,
                fun i row hslot => hiff1 i row ((hslot_iff i row).mp hslot),
                fun nm rep => (hiff2 nm rep).trans ⟨fun ⟨i, row, h1, h2, h3⟩ =>
                  ⟨i, row, (hslot_iff i row).mpr h1, h2, h3⟩,
                  fun ⟨i, row, h1, h2, h3⟩ => ⟨i, row, (hslot_iff i row).mp h1, h2, h3⟩⟩⟩ }
        witness := ⟨cs, hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [htime_ev] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [ev] t t :=
    TcpLayerTopHandshakeRecovery.onTime_of_rel_names hRel.clock_inv hRel'.clock_inv hRel'.host_queue
      hreads hreads' hrows assembled.1 hnames
      (by rw [hRel.clock_inv.clock_eq]; exact hle_lat) (by rw [hs'_clk, hclk_eq, hlat_eq])
  exact ⟨hRel', hAt, hOT⟩

/-! ## Shared helper: step `.host he` (no deferred reply) -/

theorem step_host_non_conn_with_rec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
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
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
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
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        exact hevok cs ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ hrows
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
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]
        exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        rw [htake, recordAt_snoc_non_conn cs _ he hnc n1, recordAt_snoc_non_conn cs _ he hnc n2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne
        rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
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
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s1 cs (l ++ [.host he]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s1 (l ++ [.host he]) nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have assembled : RowsInv mem laws config key s1 cs (l ++ [.host he]) ∧
      NotBeforeInv mem laws s1 cs (l ++ [.host he]) ∧ DueInv mem laws s1 cs (l ++ [.host he]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound, live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report, est_fin_none := hrows.est_fin_none, echo_negotiated := hrows.echo_negotiated, rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf, syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync, receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean, send_max_le_buf := hrows.send_max_le_buf
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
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
            · intro hft
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, hrest, -⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
              hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
          unique_tcb := hrows.unique_tcb, unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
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
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hq => by
            rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl a3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
          unsent_progress := fun i row inc ha hft hns hlen hum => by
            rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel1 : TcpTopRel mem laws config key s1 (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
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
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have hAt : r.At t [.host he] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'; rw [htime] at ht'; exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t :=
    TcpLayerTopHandshakeRecovery.onTime_of_rel_names hRel.clock_inv hRel1.clock_inv hRel1.host_queue
      hreads hreads' hrows assembled.1 hnames
      (by rw [hRel.clock_inv.clock_eq]; exact hle_lat) (by show eff.val ≤ t; rw [hclk_eq, hlat_eq])
  exact ⟨hRel1, hAt, hOT⟩

/-! ## Helper: decoded Phase 1 arrival always falls through `Tcp.take` to `Tcp.take_general` -/

private theorem take_eq_take_general_of_phase1_with_unmatched {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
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
      ((if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) =
        Tcp.take_general mem s0 net bytes syns ce eff) ∧
      (Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none →
        s0 = { s with clock := eff }) := by
  obtain ⟨eff, hclk, -, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  cases ce with
  | true =>
    have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := by
      unfold Tcp.step_clock; simp [s1]
    refine ⟨eff, s1, hclk, tcpRowsEquiv_refl mem s1, ?_, fun _ => rfl⟩
    simp only [↓reduceIte, Tcp.take_with_ce]
    unfold Tcp.take_general
    rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
    rw [hclk_idem, bind_ok]; simp only [uncurry_apply_pair]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
        (Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff) ∧
        (Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none →
          s0 = s1) by
      obtain ⟨s0, heq, htk, unmatched⟩ := h
      exact ⟨eff, s0, hclk, heq, htk, unmatched⟩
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
        | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl, fun _ => rfl⟩
        | some at_ =>
          dsimp only
          obtain ⟨o1, back, ho1, hmut1⟩ := laws.rows.1 s1.rows at_
          rw [hmut1, bind_ok]; simp only [uncurry_apply_pair]
          cases o1 with
          | none =>
            have hb := laws.rows.2.2.2 s1.rows at_ back hmut1
            rw [hb]; exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl, fun _ => rfl⟩
          | some row =>
            dsimp only
            have hat_lt : at_.val < n_cnt.val := by
              by_contra hge2
              have hn := laws.rows.2.2.1 s1.rows n_cnt at_ hcnt (Nat.le_of_not_lt hge2)
              rw [ho1] at hn; cases ok_inj hn
            have hslot : SlotSome mem s at_ row := ⟨n_cnt, hcnt, hat_lt, ho1⟩
            have hne_est : row.state ≠ .Established := hnot_est at_ row hfind_s hslot
            obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
              unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
            obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
              unfold seq.reached; exact ⟨_, rfl⟩
            obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows at_ row back hmut1 row
            have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
              rw [hrow' j]
              by_cases hja : j = at_
              · subst hja; simp [ho1]
              · simp [hja]
            refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_, ?_⟩
            swap
            · intro unmatched
              rw [hfind_s] at unmatched
              cases Result.ok_injective unmatched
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
        exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl, fun _ => rfl⟩
    · simp only [h20, ↓reduceIte]
      exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl, fun _ => rfl⟩

theorem take_eq_take_general_of_phase1 {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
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
  obtain ⟨eff, start, clock, same, run, _⟩ :=
    take_eq_take_general_of_phase1_with_unmatched now net bytes syns ce decoded seg
      hRel hnot_est hrec_raw hseg_hdr
  exact ⟨eff, start, clock, same, run⟩

/-- A decoded segment with no matching row uses the same native receive
state on the public and general paths at the stored clock. -/
theorem take_with_ce_unmatched_at_clock {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (rel : TcpTopRel mem laws config key s l h)
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unmatched : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok none) :
    Tcp.take_with_ce mem s net bytes syns ce s.clock =
      Tcp.take_general mem s net bytes syns ce s.clock := by
  obtain ⟨seg, wire, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have received : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact wire
  obtain ⟨clock, start, tick, _, run, same⟩ :=
    take_eq_take_general_of_phase1_with_unmatched s.clock net bytes syns ce decoded seg rel
      (by intro slot row find _; rw [unmatched] at find; cases Result.ok_injective find)
      received header
  have atClock : Tcp.step_clock mem s s.clock = ok (s.clock, s) := by simp [Tcp.step_clock]
  rw [atClock] at tick
  obtain rfl : clock = s.clock := (Prod.mk.inj (Result.ok_injective tick)).1.symm
  have startEq : start = s := by simpa using same unmatched
  subst start
  cases ce <;> exact run

#print axioms take_with_ce_unmatched_at_clock

private theorem owe_with_ts_clock {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  unfold Tcp.owe_with_ts at howe
  obtain ⟨⟨places, back⟩, -, howe⟩ := bind_ok_inv howe
  change (if s.owed_len >= Slice.len places then _ else _) = ok s' at howe
  split at howe
  · rw [← ok_inj howe]
  · cases reply with
    | None => rw [← ok_inj howe]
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

/-! ## Complete `ArriveObl` for `Closed` (unmatched port, `s.owed_len < cap`) -/

theorem arrive_transport_closed_taken {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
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
    ∃ final evs,
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ evs) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) evs ∧
      OnTime (tcpHostForm config.receive_bytes key) l evs
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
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
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_ts_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
  have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Closed, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    rw [hsg, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (sg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : sg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]
      simp only [howed_len_ne, ↓reduceIte]
      rw [hends, bind_ok]
      have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
      rw [hsg_eta, hrep, bind_ok, howe, bind_ok]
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
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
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
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, HostForm.Arriving.arrival, arr, hdisc_false, hrst]
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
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
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_adv.trans hadv0)
      (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk (by rw [hs2_rows]; exact hcnt0) (fun j => by rw [hs2_rows]; exact hrow0_eq j) hRel1
    exact ⟨s2, [.host he], harr, hRel2, hAt, hOT⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ := hs2_some hrep_ne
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
    let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
    have heq2 : TcpRowsEquiv mem s2 s2_base :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hs2_rows]; exact hcnt0,
       fun j => by rw [hs2_rows]; exact hrow0_eq j⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel heff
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
      (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
      (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
      (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
      (fun k hk => by
        have h1 := hs2_old k (by rw [hol0]; exact hk)
        rwa [ho0, hos0] at h1)
      (by rwa [ho0, hos0, hol0] at hs2_new)
      hmatch
    have hRel2 := tcpTopRel_of_rowsEquiv heq2 hRel_base
    exact ⟨s2, [ev], harr, hRel2, hAt, hOT⟩

theorem arrive_transport_closed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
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
  obtain ⟨final, evs, run, related, atEvents, onTime⟩ :=
    arrive_transport_closed_taken now proto dg srcA dstA net bytes syns ce segIn decoded seg
      hRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq
      hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr
  exact ⟨.Done, final, run, trivial, Or.inl ⟨evs, related, atEvents, onTime,
    (by intro impossible; cases impossible), (by intro _ impossible; cases impossible)⟩⟩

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

private theorem replace_listen_row_now_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_a s_b : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (at_ : Usize) (eff : U64) (row : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start) (h_ol : s_a.owed_len = s_b.owed_len)
    (h_k : s_a.key = s_b.key) (h_t : s_a.turn = s_b.turn)
    (h_rep : s_a.reports_owed = s_b.reports_owed) (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ = ok (some { row with now := eff }))
    (h_rat_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows at_ = ok (some row))
    (hR : TcpTopRel mem laws config key s_b l' h') :
    TcpTopRel mem laws config key s_a l' h' := by
  let row2 : conn.Conn Bf Rn := { row with now := eff }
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
  have hrm_iff : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row2) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := fun inc =>
    ⟨fun hrm => { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => by simp [HasFourTuple, hlis] at hf },
     fun hrm => { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => by simp [HasFourTuple, row2, hlis] at hf }⟩
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hR.witness
  have hact_to_b : ∀ j r inc, ActiveRowInc mem laws s_a cs l' j r inc →
      (j = at_ ∧ r = row2 ∧ ActiveRowInc mem laws s_b cs l' at_ row inc) ∨
      (j ≠ at_ ∧ ActiveRowInc mem laws s_b cs l' j r inc) := by
    rintro j r inc ⟨hs, hne, hlast, hrm⟩
    rcases hslot_cases j r hs with ⟨rfl, rfl, hsb⟩ | ⟨hne_j, hsb⟩
    · exact Or.inl ⟨rfl, rfl, hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
    · exact Or.inr ⟨hne_j, hsb, hne, hlast, hrm⟩
  refine
    { kept := hR.kept
      no_wire_close := hR.no_wire_close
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
            · subst j; subst r; rw [h_ca]
            · rw [h_ca, ← h_cb]; exact hR.clock_inv.row_now_le j r hsb }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hR.host_queue.owed_match
            refine ⟨ost, host, by rw [h_ol]; exact hl, fun k hk => by rw [h_o, h_os]; exact hg k (by rwa [← h_ol]), hnd, ?_, ?_⟩
            · intro nm e hm
              obtain ⟨j, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
              rcases hslot_b_to_a j r hs with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
              · exact ⟨j, r, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
            · intro j r en sq ts hp tp tv te hs hr
              rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hab2 at_ row en sq ts hp tp tv te hsb hr
              · exact hab2 j r en sq ts hp tp tv te hsb hr
          deferred_rows_sync := fun ⟨j, r, hs, hne, hcd⟩ => by
            rw [h_dm]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_rows_sync ⟨at_, row, hsb, hne, hcd⟩
            · exact hR.host_queue.deferred_rows_sync ⟨j, r, hsb, hne, hcd⟩
          deferred_row_logged := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_row_logged at_ row hsb hne hcd
            · exact hR.host_queue.deferred_row_logged j r hsb hne hcd
          deferred_owed_imp := by rw [h_dm, h_ol]; exact hR.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [h_dm]; exact hR.host_queue.deferred_mask_bits
          deferred_at_far := by rw [h_dm, h_da]; exact hR.host_queue.deferred_at_far
          reports_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) at_ row hsb
            · exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) j r hsb
          advice_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) at_ row hsb
            · exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) j r hsb
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hR.host_queue.pending_reports_match
            refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rep => (hi2 nm rep).trans ⟨?_, ?_⟩⟩
            · rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hi1 at_ row hsb
              · exact hi1 j r hsb
            · rintro ⟨j, r, hsb, hid, hmem⟩
              rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, hsa, hid, hmem⟩
              · exact ⟨j, r, hsa, hid, hmem⟩
            · rintro ⟨j, r, hsa, hid, hmem⟩
              rcases hslot_cases j r hsa with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact ⟨at_, row, hsb, hid, hmem⟩
              · exact ⟨j, r, hsb, hid, hmem⟩ }
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩ }
  · exact
      { count_ok := by rw [hcnt_ab]; exact hrows.count_ok
        gen_mono := fun j r g hs hmem => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.gen_mono at_ row g hsb hmem
          · exact hrows.gen_mono j r g hsb hmem
        cold_mask_sound := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.cold_mask_sound at_ row hsb
          · exact hrows.cold_mask_sound j r hsb
        live_no_reset := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_reset at_ row hsb hne
          · exact hrows.live_no_reset j r hsb hne
        live_no_close_report := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_close_report at_ row hsb hne
          · exact hrows.live_no_close_report j r hsb hne
        est_fin_none := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_fin_none at_ row hsb established
          · exact hrows.est_fin_none j r hsb established
        echo_negotiated := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.echo_negotiated at_ row hsb
          · exact hrows.echo_negotiated j r hsb
        rx_shift_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.rx_shift_eq at_ row hsb
          · exact hrows.rx_shift_eq j r hsb
        retrans_limits_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.retrans_limits_wf at_ row hsb
          · exact hrows.retrans_limits_wf j r hsb
        syn_una_iss_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.syn_una_iss_sync at_ row hsb
          · exact hrows.syn_una_iss_sync j r hsb
        ts_offset_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.ts_offset_sync at_ row hsb
          · exact hrows.ts_offset_sync j r hsb
        receive_shift_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.receive_shift_sync at_ row hsb
          · exact hrows.receive_shift_sync j r hsb
        pre_sync_clean := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.pre_sync_clean at_ row hsb
          · exact hrows.pre_sync_clean j r hsb
        send_max_le_buf := fun j r hs hft => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
          · subst j; subst r; simp [HasFourTuple, row2, hlis] at hft
          · exact hrows.send_max_le_buf j r hsb hft
        listen_start_clean := hrows.listen_start_clean
        reopen_no_syn_data := hrows.reopen_no_syn_data
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hwf := hrows.slot_wf at_ row hsb
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (fun hc => by change row.state = .Closed at hc; rw [hlis] at hc; cases hc),
              (fun _ => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩),
              (fun hf => by simp [HasFourTuple, row2, hlis] at hf)⟩
          · exact hrows.slot_wf j r hsb
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r, hsb, hne, hid, hrm⟩ => by
            apply hna
            rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
            · subst j; subst r; exact ⟨at_, row2, hsa, hne, hid, by rw [← hid] at hrm ⊢; exact (hrm_iff inc).mpr hrm⟩
            · exact ⟨j, r, hsa, hne, hid, hrm⟩)
        unique_tcb := fun i1 i2 r1 r2 hne h1 h2 hf1 hf2 => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, -⟩ | ⟨-, hb1⟩
          · subst i1; subst r1; simp [HasFourTuple, row2, hlis] at hf1
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; simp [HasFourTuple, row2, hlis] at hf2
            · exact hrows.unique_tcb i1 i2 r1 r2 hne hb1 hb2 hf1 hf2
        unique_listen := fun i1 i2 r1 r2 hne h1 h2 hl1 hl2 hlp => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, -, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_listen at_ i2 row r2 hne hb1 hb2 hlis hl2 hlp
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_listen i1 at_ r1 row hne hb1 hb2 hl1 hlis hlp
            · exact hrows.unique_listen i1 i2 r1 r2 hne hb1 hb2 hl1 hl2 hlp
        reopen_saved_sync := fun j r inc ha hftw => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; have h0 := hrows.reopen_saved_sync at_ row inc hab hftw; rw [hlis] at h0; cases h0.1
          · exact hrows.reopen_saved_sync j r inc hab hftw }
  · exact
      { rto_floor := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; intro hne
            obtain ⟨t_arm, ht1, ht2⟩ := hnb.rto_floor at_ row inc hab hne
            have hle := hR.clock_inv.row_now_le at_ row hab.1
            exact ⟨t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.rto_floor j r inc hab
        persist_at_una := fun j r inc ha => (hact_to_b j r inc ha).elim
          (fun ⟨hja, hr2e, hab⟩ => by
            subst j; subst r
            exact (hnb.persist_at_una at_ row inc hab).clock_mono
              (by simpa only [h_ca, h_cb] using Nat.le_refl eff.val))
          (fun ⟨_, hab⟩ => (hnb.persist_at_una j r inc hab).clock_mono
            (by simpa only [h_ca, h_cb] using Nat.le_refl eff.val))
        persist_floor := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; intro hne
            obtain ⟨t_arm, ht1, ht2⟩ := hnb.persist_floor at_ row inc hab hne
            have hle := hR.clock_inv.row_now_le at_ row hab.1
            exact ⟨t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.persist_floor j r inc hab
        time_wait_exact := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, -⟩ | ⟨-, hab⟩
          · subst j; subst r; intro htw; change row.state = .TimeWait at htw; rw [hlis] at htw; cases htw
          · exact hnb.time_wait_exact j r inc hab
        time_wait_only := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_only at_ row hsb hne
          · exact hnb.time_wait_only j r hsb hne
        user_timeout_valid := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.user_timeout_valid at_ row hsb hne
          · exact hnb.user_timeout_valid j r hsb hne
        idle_positive_and_eligible := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            obtain ⟨helig, t_arm, ht1, ht2⟩ := hnb.idle_positive_and_eligible at_ row hsb hne
            have hle := hR.clock_inv.row_now_le at_ row hsb
            exact ⟨helig, t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.idle_positive_and_eligible j r hsb hne
        idle_deadlines_exact := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.idle_deadlines_exact at_ row hsb
          · exact hnb.idle_deadlines_exact j r hsb
        rtt_min_floor := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rtt_min_floor at_ row hsb
          · exact hnb.rtt_min_floor j r hsb
        timers_wake_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.timers_wake_eq at_ row hsb
          · exact hnb.timers_wake_eq j r hsb }
  · exact
      { owed_conn_replies := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.owed_conn_replies at_ row inc hab
          · exact hdue.owed_conn_replies j r inc hab
        active_open_syn_due := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.active_open_syn_due at_ row inc hab
          · exact hdue.active_open_syn_due j r inc hab
        ack_deadline_armed := fun j r inc idx rx ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.ack_deadline_armed at_ row inc idx rx hab
          · exact hdue.ack_deadline_armed j r inc idx rx hab
        unacked_rto_armed := fun j r inc t0 ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.unacked_rto_armed at_ row inc t0 hab
          · exact hdue.unacked_rto_armed j r inc t0 hab
        zwp_armed := fun j r inc b ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.zwp_armed at_ row inc b hab
          · exact hdue.zwp_armed j r inc b hab
        fin_queued_ready := fun j r inc ha => (hact_to_b j r inc ha).elim
          (fun ⟨hja, hr2e, hab⟩ => by subst j; subst r; exact hdue.fin_queued_ready at_ row inc hab)
          (fun ⟨_, hab⟩ => hdue.fin_queued_ready j r inc hab)
        fin_queued_progress := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.fin_queued_progress at_ row inc hab
          · exact hdue.fin_queued_progress j r inc hab
        unsent_progress := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.unsent_progress at_ row inc hab
          · exact hdue.unsent_progress j r inc hab
        pending_reset_tracked := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_reset_tracked at_ row hsb
          · exact hdue.pending_reset_tracked j r hsb
        pending_report_pullable := fun j r inc ha => by
          rw [h_rep]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.pending_report_pullable at_ row inc hab
          · exact hdue.pending_report_pullable j r inc hab }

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
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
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
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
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
  -- `row.timers.wake = FAR` (from `slot_wf` for `Listen`) → `tick_row_for_take` only bumps `row.now := eff`
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis |>.1
  have htw_at_far : row.reopen.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row1
  have hcnt_b : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row1)) =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row1)) j =
      if j = at_ then ok (some row1) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  -- Replacing `.Listen` row `row` at slot `at_` with `row1 = { row with now := eff }` preserves `TcpTopRel`!
  have hrel_replace_row1 : ∀ (s_a s_b : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv),
      s_a.owed = s_b.owed → s_a.owed_start = s_b.owed_start → s_a.owed_len = s_b.owed_len →
      s_a.key = s_b.key → s_a.turn = s_b.turn →
      s_a.reports_owed = s_b.reports_owed → s_a.advice_owed = s_b.advice_owed →
      s_a.deferred_mask = s_b.deferred_mask → s_a.deferred_at = s_b.deferred_at →
      s_a.clock = eff → s_b.clock = eff →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_a.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_b.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_a.rows at_ = ok (some row1) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_b.rows at_ = ok (some row) →
      TcpTopRel mem laws config key s_b l' h' →
      TcpTopRel mem laws config key s_a l' h' :=
    fun _ _ _ _ h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR =>
      replace_listen_row_now_rel at_ eff row hlis
        h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR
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
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
      (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨hdisc_false, hnt, hw_mem, hwtk⟩, congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)⟩
  -- `reports_owed` and `advice_owed` are unchanged by ticking `row`
  have hrep_idem : (if row1.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    dsimp only [row1]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  -- The row's report and advice flags are already the host's.
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      have h1 := hrep_idem
      simp only [row1, hp, ↓reduceIte] at h1
      rw [Bool.true_or]; exact ok_inj h1
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha_adv : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha_adv] at this; cases this
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    have hr1_st : row1.state = .Listen := hlis
    rw [hr1_id, hr1_st]; dsimp only
    rw [← hr1_st, hends, bind_ok, hl_ok]
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
  -- What `TcpLayerTopHandshakeTakeRow.take_general_listen_spec` reads.
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  have hclk0' : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by
    rw [hs0eta]; exact hclk0
  have hfind0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by
    rw [hs0eta]; exact hfind0
  have htick_take' : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s0_ticked) := by
    rw [hs0eta]; exact htick_take
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  -- Flag bit bridges
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes key).clock l now
  -- Helper when `listen` returns `(.None, row1)` (RST = true, or RST = false ∧ ACK = false ∧ SYN = false)
  have hfinish_none : (seg.header.flags.rst = true ∨ (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧ seg.header.flags.syn = false)) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      unfold Tcp.row_would_owe_reset
      have hrow_t : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rw [hrow_t, bind_ok]; dsimp only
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
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, row1, hlis]
        obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
        rw [hba]
        cases ba with
        | false => rfl
        | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [ha] at this; cases this
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
      rw [htk_eq]
      have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
        eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
        hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends (fun _ => hrwor_false)).2
        (fun h0 => by cases h0.2) .None row1 0#u8 none (harr_row_listen1 .None row1 hl_ok)
        ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 htake_ok
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok : TcpProtoSpec.ListenOk arr.arrival .ignore := by
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr, ha, hs⟩)
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := hrel_replace_row1 s2 s1 _ _ ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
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
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv
        rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
        rw [htk_eq]
        have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
          eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
          hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends
          (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1 0#u8 none
          (harr_row_listen1 (.Reset sg.ack) row1 hl_ok)
          ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
        exact hgo.2 s2 (fun h0 => by cases h0) (by rw [hrep_row1]; exact howe)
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
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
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
        (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch
      have hRel2 := hrel_replace_row1 s2 s2_base _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        (by rw [hs2_rows]; exact hcnt_b.trans hcnt0) rfl
        (fun j hne => by dsimp only [s2_base]; rw [hs2_rows, hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
        (by rw [hs2_rows, hrow_b at_]; simp) hrow_at hRel_base
      exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[ev], hRel2, hAt, hOT,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## `controlOnly` from `row_would_owe_reset = true` and `ArriveObl` for `Untaken` -/

theorem controlOnly_of_row_would_owe_reset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (sg : arrive.Seg)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hrwor : Tcp.row_would_owe_reset mem s at_ sg = ok true)
    (hsyn_started : ∀ r, SlotSome mem s at_ r → r.state = .SynSent → r.send.iss.val < r.send.max.val)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (.host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)) := by
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg', hsg', -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  rw [hsg] at hsg'; obtain rfl := ok_inj hsg'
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
  obtain ⟨res1, hres1, hsome1, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres1; obtain rfl := ok_inj hres1
  obtain ⟨row, hslot, hmatch⟩ := hsome1 at_ rfl
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  rcases hmatch with hconn | ⟨hlis_m, hnoc⟩
  · have hf := (hrows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hconn.1
    obtain ⟨inc, hlast, hrm, -⟩ := slot_tcb_inc hrows hslot hconn.1
    have huna_ok : ∀ r', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r') →
        r'.send.una.val < 2 ^ 62 := fun r' hr' => by
      rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hf.2.2.2.2.1
      have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hf.2.2.1 hf.2.2.2.1
      omega
    obtain ⟨b, hb, hb_t, -⟩ := row_would_owe_reset_spec mem s at_ sg huna_ok ⟨some row, hrow_at⟩
    rw [hrwor] at hb; obtain rfl := ok_inj hb
    obtain ⟨hrst0, hdisj⟩ := hb_t row hrow_at rfl
    have hrst_f : seg.header.flags.rst = false := by
      cases h1 : seg.header.flags.rst with
      | false => rfl
      | true => exfalso; have := hrst_iff.mpr h1; simp [hrst0] at this
    have hft_row : HasFourTuple row.state := hconn.1
    have hcur := current_of_active_row hreads hlast hrm
    have hpair_c := ((matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hconn).2
    have hinc_pair : inc.pair =
        ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
         ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
      rw [← hrm.pair_eq hconn.1, hpair_c]
    refine ⟨cs, hreads, Or.inr (Or.inr ⟨by rw [hph_hdr]; exact hrst_f,
      slotRecordId at_ row, hrm.in_names, inc, inc.log, hcur, hrm.not_ended,
      by rw [hinc_pair], by rw [hinc_pair],
      by rw [hinc_pair, hph_hdr, hseg_hdr], by rw [hinc_pair, hph_hdr, hseg_hdr], ?_⟩)⟩
    rcases hdisj with hcl | ⟨hlis, -⟩ | ⟨hss, hack_ne⟩ | ⟨hsr, hack_ne⟩
    · exact False.elim (by simp [HasFourTuple, hcl] at hft_row)
    · exact False.elim (by simp [HasFourTuple, hlis] at hft_row)
    · have hlt := hsyn_started row hslot hss
      have hph : phase inc.agreed inc.proto = .synSent := by
        rw [hrm.phase_eq, rowPhase, hss]; simp [hlt]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inl hph, by rw [hph_hdr]; exact hack_t⟩
    · have hph : phase inc.agreed inc.proto = .synReceived := by
        rw [hrm.phase_eq, rowPhase, hsr]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inr (Or.inl hph), by rw [hph_hdr]; exact hack_t⟩
  · have hlis := hlis_m.1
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
    rw [hbr_false] at hrwor; simp only [Bool.false_eq_true, ↓reduceIte, hlis] at hrwor
    obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
    rw [hba] at hrwor; obtain rfl := ok_inj hrwor
    have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hba_t.mp rfl])
    refine ⟨cs, hreads, Or.inr (Or.inl ⟨by rw [hph_hdr]; exact hrst_f,
      by rw [hph_hdr]; exact hack_t, ?_, ?_⟩)⟩
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact hnoc j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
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
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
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
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have heq0_full : TcpRowsEquiv mem s0 s1 :=
    ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩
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
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hfull0 : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hol0, ho0]; exact hfull
  have howes_prep : OwesPrepare (tcpTakes mem) s now :=
    hprep (by rw [hfull]; exact hRel.clock_inv.owed_cap_pos)
  let cs := Classical.choose hRel.witness
  have hwit := Classical.choose_spec hRel.witness
  have hreads := hwit.1
  have hrows := hwit.2.1
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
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
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    rw [hsg, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (sg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : sg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull0, ↓reduceIte]
  have hctrl : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    refine ⟨cs, hreads, Or.inl ?_⟩
    obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres1; obtain rfl := ok_inj hres1
    constructor
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact (hnone1 rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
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
