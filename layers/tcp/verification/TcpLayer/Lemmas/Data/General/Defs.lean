import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

/-! # Phase 2 general path: the route and observational host equality (`TcpLayerTopDataGeneralDefs`)

* `TcpObsEq mem a b`: hosts `a` and `b` agree on every field but `rows`, and
  their row tables read the same (`count` and every `row`). The row table
  type is abstract, so two write-backs of the same rows need not give the same
  table value; every invariant reads rows only through `count` and `row`.
* `tcpTopRel_of_obsEq`: `TcpTopRel` moves from `b` to `a` when `TcpObsEq a b`.
* `GeneralTake mem s b now`: the arrival `b` at `now` is a `Transport`
  datagram over a network, and either its IP header carries CE (then
  `take_with_ce` runs `take_general`), or, from some host observationally
  equal to the clock-stepped one, whatever `Tcp.take_general` answers is
  also what `Tcp.take` answers, ending in a host observationally equal to
  `take_general`'s end.
  The fast-path module proves `GeneralTake` for every Phase 2 arrival.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralDefs

variable {M Bf Rn Rw Ow : Type}

/-- `a` and `b` agree on every field but `rows`, and their row tables read
the same. -/
def TcpObsEq (mem : memory.Memory M Bf Rn Rw Ow)
    (a b : Tcp M Bf Rn Rw Ow) : Prop :=
  { a with rows := b.rows } = b ∧
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count a.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.rows ∧
  ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j

theorem TcpObsEq.refl (mem : memory.Memory M Bf Rn Rw Ow)
    (a : Tcp M Bf Rn Rw Ow) : TcpObsEq mem a a :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The arrival `b` at `now` goes through `Tcp::take_general`. -/
def GeneralTake (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) (now : U64) : Prop :=
  ∃ proto dg src dst net bytes sy,
    b = .Upward (.Transport proto dg) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
    network_of src dst = ok (some net) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
    syns_of dg = ok sy ∧
    (ce_of net dg = ok true ∨
      (ce_of net dg = ok false ∧
        ∃ s0, TcpObsEq mem s0 (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
          ∀ arr sg, Tcp.take_general mem s0 net bytes sy false
              (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = ok (arr, sg) →
            ∃ sf, Tcp.take mem s net bytes sy now = ok (arr, sf) ∧ TcpObsEq mem sf sg))

set_option hygiene false in
/-- Moves one invariant field across `TcpObsEq` (rewriting `SlotSome`,
`ActiveRowInc`, `ActiveRowOwns` of the observed host). -/
local macro "xfer " f:term : tactic =>
  `(tactic| first
    | exact $f
    | (have hx := $f; simp only [hS, hA, hO] at hx; exact hx))

/-- Row observation preserves the host relation and the supplied incarnation
records. A writeback of the same row need only preserve the table's reads. -/
theorem tcpTopRel_of_obsEq_with_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {a b : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (hobs : TcpObsEq mem a b) (hrel : TcpTopRel mem laws config key b l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key b cs l)
    (hNB : NotBeforeInv mem laws b cs l) (hDue : DueInv mem laws b cs l) :
    TcpTopRel mem laws config key a l h ∧ RowsInv mem laws config key a cs l ∧
      NotBeforeInv mem laws a cs l ∧ DueInv mem laws a cs l := by
  obtain ⟨heq, hcnt, hrow⟩ := hobs
  generalize hRw : b.rows = R at heq hcnt hrow
  subst heq
  have hS : SlotSome mem { a with rows := R } = SlotSome mem a := by
    funext i row
    apply propext
    unfold SlotSome
    show (∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count R = ok n ∧ i.val < n.val ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row R i = ok (some row)) ↔ _
    rw [← hcnt, ← hrow i]
  have hA : ∀ cs l', ActiveRowInc mem laws { a with rows := R } cs l' =
      ActiveRowInc mem laws a cs l' := by
    intro cs l'
    funext i row inc
    unfold ActiveRowInc
    rw [hS]
  have hO : ∀ l', ActiveRowOwns mem laws { a with rows := R } l' = ActiveRowOwns mem laws a l' := by
    intro l'
    funext nm inc
    unfold ActiveRowOwns
    rw [hS]
  obtain ⟨hkept, hclk, hq, _, noWireClose, noRttCleared, openFirst⟩ := hrel
  have nextClock : ClockInv mem laws config.receive_bytes key a l := by
    refine hclk.frame [.rows] ?_ ?_
    · clock_same
    · clock_rest
      case row_now_le => xfer hclk.row_now_le
      case row_ecn_hold_clock => xfer hclk.row_ecn_hold_clock
      case row_fresh_isn => xfer hclk.row_fresh_isn
  have nextQueue : HostQueueInv mem laws a l :=
      { owed_match := by xfer hq.owed_match
        deferred_rows_sync := by xfer hq.deferred_rows_sync
        deferred_row_logged := by xfer hq.deferred_row_logged
        deferred_tw_live := by xfer hq.deferred_tw_live
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := by xfer hq.reports_owed_sound
        advice_owed_sound := by xfer hq.advice_owed_sound
        pending_reports_match := by xfer hq.pending_reports_match }
  have nextRows : RowsInv mem laws config key a cs l :=
    hRows.keep (fun _ _ hg => hg)
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hRows.count_ok
          exact ⟨n, by rw [hcnt]; exact hn, hle⟩
        cold_mask_sound := by xfer hRows.cold_mask_sound
        live_no_reset := by xfer hRows.live_no_reset
        live_no_close_report := by xfer hRows.live_no_close_report
        est_fin_none := by xfer hRows.est_fin_none
        est_recv_fin := by xfer hRows.est_recv_fin
        rx_shift_eq := by xfer hRows.rx_shift_eq
        retrans_limits_wf := by xfer hRows.retrans_limits_wf
        syn_una_iss_sync := by xfer hRows.syn_una_iss_sync
        ts_offset_sync := by xfer hRows.ts_offset_sync
        receive_shift_sync := by xfer hRows.receive_shift_sync
        pre_sync_clean := by xfer hRows.pre_sync_clean
        send_max_le_buf := by xfer hRows.send_max_le_buf
        reopen_no_syn_data := hRows.reopen_no_syn_data
        listen_start_clean := hRows.listen_start_clean
        all_syns_ws := hRows.all_syns_ws
        slot_wf := by xfer hRows.slot_wf
        closed_inc_ended := by xfer hRows.closed_inc_ended
        unique_tcb := by xfer hRows.unique_tcb
        unique_listen := by xfer hRows.unique_listen
        reopen_saved_sync := by xfer hRows.reopen_saved_sync }
  have nextNotBefore : NotBeforeInv mem laws a cs l :=
      { rto_floor := by xfer hNB.rto_floor
        persist_floor := by xfer hNB.persist_floor
        persist_at_una := by xfer hNB.persist_at_una
        time_wait_exact := by xfer hNB.time_wait_exact
        time_wait_only := by xfer hNB.time_wait_only
        user_timeout_valid := by xfer hNB.user_timeout_valid
        idle_positive_and_eligible := by xfer hNB.idle_positive_and_eligible
        idle_deadlines_exact := by xfer hNB.idle_deadlines_exact
        rtt_min_floor := by xfer hNB.rtt_min_floor
        timers_wake_eq := by xfer hNB.timers_wake_eq }
  have nextDue : DueInv mem laws a cs l :=
      { owed_conn_replies := by xfer hDue.owed_conn_replies
        active_open_syn_due := by xfer hDue.active_open_syn_due
        ack_deadline_armed := by xfer hDue.ack_deadline_armed
        unacked_rto_armed := by xfer hDue.unacked_rto_armed
        unacked_retransmit_armed := by xfer hDue.unacked_retransmit_armed
        zwp_armed := by xfer hDue.zwp_armed
        fin_queued_progress := by xfer hDue.fin_queued_progress
        fin_queued_ready := by xfer hDue.fin_queued_ready
        unsent_progress := by xfer hDue.unsent_progress
        pending_reset_tracked := by xfer hDue.pending_reset_tracked
        pending_report_pullable := by xfer hDue.pending_report_pullable }
  exact ⟨⟨hkept, nextClock, nextQueue, ⟨cs, hR, nextRows, nextNotBefore, nextDue⟩, noWireClose, noRttCleared,
    openFirst⟩,
    nextRows, nextNotBefore, nextDue⟩

/-- The host relation depends on row observations rather than the backing table. -/
theorem tcpTopRel_of_obsEq
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {a b : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpObsEq mem a b) (hrel : TcpTopRel mem laws config key b l h) :
    TcpTopRel mem laws config key a l h := by
  obtain ⟨_, hR, hRows, hNB, hDue⟩ := hrel.witness
  exact (tcpTopRel_of_obsEq_with_records hobs hrel hR hRows hNB hDue).1

#print axioms tcpTopRel_of_obsEq
#print axioms tcpTopRel_of_obsEq_with_records

end TcpLayerTopDataGeneralDefs
