import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.SendHeld
import TcpLayer.Inv.TopInv.RowsInvKeep

/-! # The TCP invariant across a write in a send room

`RowsHeld mem laws s rows₁`: the host `{ s with rows := rows₁ }` has the slot
count of `s`, and each of its slots holds the row of `s` up to `SendHeld`
(the storage of the send ring written in its free room). That is the host after
a caller wrote in a send room (`Tcp::send_room`). `tcpTopRel_of_rowsHeld` and
`witness_of_rowsHeld` carry `TcpTopRel`, `RowsInv`, `NotBeforeInv` and
`DueInv` to it at the same call log and witness.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrameSendHeld

variable {M Bf Rn Rw Ow : Type}

/-- The rows `rows₁` against the rows of `s`: the same count, and every slot
the same up to `SendHeld`. -/
structure RowsHeld (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows₁ : Rw) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows₁ =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  back : ∀ i r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows₁ i = ok (some r₁) →
    ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) ∧
      SendHeld (bufLaw laws) r r₁
  fwd : ∀ i r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) →
    ∃ r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows₁ i = ok (some r₁) ∧
      SendHeld (bufLaw laws) r r₁

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {rows₁ : Rw}

theorem RowsHeld.slot_back (H : RowsHeld mem laws s rows₁) {i : Usize} {r₁ : conn.Conn Bf Rn}
    (hs : SlotSome mem { s with rows := rows₁ } i r₁) :
    ∃ r, SlotSome mem s i r ∧ SendHeld (bufLaw laws) r r₁ := by
  obtain ⟨n, hn, hi, hr⟩ := hs
  obtain ⟨r, hr0, hh⟩ := H.back i r₁ hr
  exact ⟨r, ⟨n, by rw [← H.count]; exact hn, hi, hr0⟩, hh⟩

theorem RowsHeld.slot_fwd (H : RowsHeld mem laws s rows₁) {i : Usize} {r : conn.Conn Bf Rn}
    (hs : SlotSome mem s i r) :
    ∃ r₁, SlotSome mem { s with rows := rows₁ } i r₁ ∧ SendHeld (bufLaw laws) r r₁ := by
  obtain ⟨n, hn, hi, hr⟩ := hs
  obtain ⟨r₁, hr1, hh⟩ := H.fwd i r hr
  exact ⟨r₁, ⟨n, H.count.trans hn, hi, hr1⟩, hh⟩

theorem RowsHeld.active_back (H : RowsHeld mem laws s rows₁) {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {r₁ : conn.Conn Bf Rn} {inc : Inc Msg}
    (ha : ActiveRowInc mem laws { s with rows := rows₁ } cs l i r₁ inc) :
    ∃ r, ActiveRowInc mem laws s cs l i r inc ∧ SendHeld (bufLaw laws) r r₁ := by
  obtain ⟨hs, hcl, hgl, hm⟩ := ha
  obtain ⟨r, hs0, hh⟩ := H.slot_back hs
  have hm0 := rowMatchesInc_of_sendHeld hh.symm hm
  refine ⟨r, ⟨hs0, ?_, ?_, ?_⟩, hh⟩ <;> obtain ⟨t, rfl, -, -⟩ := hh
  · exact hcl
  · exact hgl
  · exact hm0

theorem RowsHeld.owns_fwd (H : RowsHeld mem laws s rows₁) {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} (ha : ActiveRowOwns mem laws s l nm inc) :
    ActiveRowOwns mem laws { s with rows := rows₁ } l nm inc := by
  obtain ⟨i, r, hs, hcl, hid, hm⟩ := ha
  obtain ⟨r₁, hs1, hh⟩ := H.slot_fwd hs
  have hm1 := rowMatchesInc_of_sendHeld hh hm
  obtain ⟨t, rfl, -, -⟩ := hh
  exact ⟨i, _, hs1, hcl, hid, hm1⟩

/-- `RowsInv`, `NotBeforeInv` and `DueInv` at the same witness after a write in a send room. -/
theorem witness_of_rowsHeld {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (H : RowsHeld mem laws s rows₁)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    RowsInv mem laws config key { s with rows := rows₁ } cs l ∧
      NotBeforeInv mem laws { s with rows := rows₁ } cs l ∧
      DueInv mem laws { s with rows := rows₁ } cs l := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      (hrows.keep (fun i g hn => by
          exact hn)
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, H.count.trans h1, h2⟩
        cold_mask_sound := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.cold_mask_sound i r hs0
        live_no_reset := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.live_no_reset i r hs0
        live_no_close_report := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.live_no_close_report i r hs0
        est_fin_none := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.est_fin_none i r hs0
        est_recv_fin := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.est_recv_fin i r hs0
        rx_shift_eq := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.rx_shift_eq i r hs0
        retrans_limits_wf := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.retrans_limits_wf i r hs0
        syn_una_iss_sync := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.syn_una_iss_sync i r hs0
        ts_offset_sync := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.ts_offset_sync i r hs0
        receive_shift_sync := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.receive_shift_sync i r hs0
        pre_sync_clean := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.pre_sync_clean i r hs0
        send_max_le_buf := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hrows.send_max_le_buf i r hs0
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i r₁ hs => by
          obtain ⟨r, hs0, hh⟩ := H.slot_back hs
          have w := hrows.slot_wf i r hs0
          have w1 := rowSlotWfWith_of_sendHeld hh w (lastIncMatched_of_sendHeld hh)
          obtain ⟨t, rfl, -, -⟩ := hh
          exact w1
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun h => hna (H.owns_fwd h))
        unique_tcb := fun i j r1 r2 hne hs1 hs2 => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs1
          obtain ⟨r', hs0', t', rfl, -, -⟩ := H.slot_back hs2
          exact hrows.unique_tcb i j r r' hne hs0 hs0'
        unique_listen := fun i j r1 r2 hne hs1 hs2 => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs1
          obtain ⟨r', hs0', t', rfl, -, -⟩ := H.slot_back hs2
          exact hrows.unique_listen i j r r' hne hs0 hs0'
        reopen_saved_sync := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hrows.reopen_saved_sync i r inc ha0 })
  · exact
      { rto_floor := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hnb.rto_floor i r inc ha0
        persist_floor := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hnb.persist_floor i r inc ha0
        persist_at_una := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hnb.persist_at_una i r inc ha0
        time_wait_exact := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hnb.time_wait_exact i r inc ha0
        time_wait_only := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.time_wait_only i r hs0
        user_timeout_valid := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.user_timeout_valid i r hs0
        idle_positive_and_eligible := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.idle_positive_and_eligible i r hs0
        idle_deadlines_exact := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.idle_deadlines_exact i r hs0
        rtt_min_floor := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.rtt_min_floor i r hs0
        timers_wake_eq := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hnb.timers_wake_eq i r hs0 }
  · exact
      { owed_conn_replies := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.owed_conn_replies i r inc ha0
        active_open_syn_due := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.active_open_syn_due i r inc ha0
        ack_deadline_armed := fun i r₁ inc idx rx ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.ack_deadline_armed i r inc idx rx ha0
        unacked_rto_armed := fun i r₁ inc t0 ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.unacked_rto_armed i r inc t0 ha0
        unacked_retransmit_armed := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.unacked_retransmit_armed i r inc ha0
        zwp_armed := fun i r₁ inc b ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.zwp_armed i r inc b ha0
        fin_queued_progress := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.fin_queued_progress i r inc ha0
        fin_queued_ready := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.fin_queued_ready i r inc ha0
        unsent_progress := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.unsent_progress i r inc ha0
        pending_reset_tracked := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hdue.pending_reset_tracked i r hs0
        pending_report_pullable := fun i r₁ inc ha => by
          obtain ⟨r, ha0, t, rfl, -, -⟩ := H.active_back ha
          exact hdue.pending_report_pullable i r inc ha0 }

/-- `TcpTopRel` after a write in a send room, with `RowsInv`, `NotBeforeInv` and
`DueInv` at the witness `cs`. -/
theorem tcpTopRel_of_rowsHeld {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (H : RowsHeld mem laws s rows₁)
    (hRel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with rows := rows₁ } l h ∧
      RowsInv mem laws config key { s with rows := rows₁ } cs l ∧
      NotBeforeInv mem laws { s with rows := rows₁ } cs l ∧
      DueInv mem laws { s with rows := rows₁ } cs l := by
  obtain ⟨hrows', hnb', hdue'⟩ := witness_of_rowsHeld H hrows hnb hdue
  refine ⟨{ hRel with
    clock_inv := { hRel.clock_inv with
      turn_bound := fun n hn => hRel.clock_inv.turn_bound n (by rw [← H.count]; exact hn)
      row_now_le := fun i r₁ hs => by
        obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
        exact hRel.clock_inv.row_now_le i r hs0
      row_ecn_hold_clock := fun i r₁ hs => by
        obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
        exact hRel.clock_inv.row_ecn_hold_clock i r hs0
      row_fresh_isn := fun i r₁ hs => by
        obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
        exact hRel.clock_inv.row_fresh_isn i r hs0 }
    host_queue :=
      { owed_match := by
          obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
          refine ⟨ost, h1, h2, h3, h4, fun nm entry hmem => ?_,
            fun i r₁ ends seqNo tos hop ts_p ts_v ts_e hs hr => ?_⟩
          · obtain ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, rest⟩ := h5 nm entry hmem
            obtain ⟨r₁, hs1, t, rfl, -, -⟩ := H.slot_fwd hs
            exact ⟨i, _, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs1, rest⟩
          · obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
            exact h6 i r ends seqNo tos hop ts_p ts_v ts_e hs0 hr
        deferred_rows_sync := fun ⟨i, r₁, hs, hr⟩ => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hRel.host_queue.deferred_rows_sync ⟨i, r, hs0, hr⟩
        deferred_row_logged := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hRel.host_queue.deferred_row_logged i r hs0
        deferred_tw_live := fun i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hRel.host_queue.deferred_tw_live i r hs0
        deferred_owed_imp := hRel.host_queue.deferred_owed_imp
        deferred_mask_bits := hRel.host_queue.deferred_mask_bits
        deferred_at_far := hRel.host_queue.deferred_at_far
        reports_owed_sound := fun hf i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hRel.host_queue.reports_owed_sound hf i r hs0
        advice_owed_sound := fun hf i r₁ hs => by
          obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
          exact hRel.host_queue.advice_owed_sound hf i r hs0
        pending_reports_match := by
          obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
          refine ⟨prs, h1, hnd_p, fun i r₁ hs => ?_, fun nm rp => ?_⟩
          · obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
            exact h2 i r hs0
          · rw [h3 nm rp]
            constructor
            · rintro ⟨i, r, hs, rest⟩
              obtain ⟨r₁, hs1, t, rfl, -, -⟩ := H.slot_fwd hs
              exact ⟨i, _, hs1, rest⟩
            · rintro ⟨i, r₁, hs, rest⟩
              obtain ⟨r, hs0, t, rfl, -, -⟩ := H.slot_back hs
              exact ⟨i, r, hs0, rest⟩ }
    witness := ⟨cs, hreads, hrows', hnb', hdue'⟩ }, hrows', hnb', hdue'⟩

end

end TcpLayerTopFrameSendHeld
