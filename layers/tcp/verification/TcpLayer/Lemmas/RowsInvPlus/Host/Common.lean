import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

/-! # `RowsInvPlus` / `TcpTopInvPlus` over the 9 non-data host & lifecycle steps

Discharges `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`) across all
9 non-data host/lifecycle transitions:
1. `unblocked`: `records_unblocked` (exact `RecordsPreserved.unblocked` signature)
   and `unblocked_step_plus`.
2. `release`: `release_of_same_hostLog` (host-log-neutral `Holds.release`).
3. `refused`: `refused_of_same_hostLog` and `refused_upperRefusal_plus`.
4. `pull`: `pull_core_plus`, `pull_step_plus` (exact `TcpTopInvPlus` twin of
   `TcpLayerTopClosePullStep.pull_step`, including `Takes.refused`), and
   `pull_of_same_hostLog`.
5. `deferred`: `deferred_nothing_plus`, `deferred_reset_plus` and
   `deferred_of_same_hostLog` (the prepared-row callback is
   `TcpLayerTopRowsInvPlusPrepare.deferred_row_plus`).
6. `call_status`: `call_status_plus` (exact `RecordsPreserved.call_status` signature).
7. `call_set`: `call_set_plus` (exact `RecordsPreserved.call_set` signature;
   modular on `SettingPreserves` / `SettingWf` / `RowStepOk`).
8. `call_open_passive`: `call_open_passive_plus` (exact
   `RecordsPreserved.call_open_passive` signature).
9. `call_open_active`: `call_open_active_plus` (exact
   `RecordsPreserved.call_open_active` signature).
-/

/-! The parts, each its own module:

- `TcpLayerTopRowsInvPlusHostCommon`: shared same-host-log, refused-call and fresh-slot lifts
- `TcpLayerTopRowsInvPlusHostUnblocked`: unblocked, release and refused
- `TcpLayerTopRowsInvPlusHostPullUp`: pull: the rows witness after a pull up, pull_core_plus and pull_step_plus
- `TcpLayerTopRowsInvPlusHostPullSame`: pull with the same host log
- `TcpLayerTopRowsInvPlusHostDeferred`: deferred, with the lowerDeferred first-handoff arming
- `TcpLayerTopRowsInvPlusHostSettingKept`: SettingRecordsKept and the setting's changed parts
- `TcpLayerTopRowsInvPlusHostSettingFields`: the records fields of apply_setting and RowRecords from RowStepOk
- `TcpLayerTopRowsInvPlusHostLocalSetting`: the implementation-local setting step
- `TcpLayerTopRowsInvPlusHostStatusObservers`: the observers and RowMatchesInc after a STATUS or setting entry
- `TcpLayerTopRowsInvPlusHostStepConn`: the STATUS or setting step on one connection
- `TcpLayerTopRowsInvPlusHostStatus`: call_status over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostSet`: call_set over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFlushReset`: flushing a row's owed reset
- `TcpLayerTopRowsInvPlusHostPassiveRefused`: call_open_passive refused with the port in use
- `TcpLayerTopRowsInvPlusHostActiveFields`: the records fields and RowRecords of an active open
- `TcpLayerTopRowsInvPlusHostFreshSplice`: TcpTopInvPlus after splicing in a fresh opened row
- `TcpLayerTopRowsInvPlusHostFreshPassive`: the fresh passive open
- `TcpLayerTopRowsInvPlusHostPassive`: call_open_passive over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFreshActive`: the fresh active open
- `TcpLayerTopRowsInvPlusHostActive`: call_open_active over TcpTopInvPlus
-/

/-! # TcpLayerTopRowsInvPlusHost: shared same-host-log, refused-call and fresh-slot lifts -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopRowsInvPlus


open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

/-! ## Section 1: Shared same-host-log, refused-call, and fresh-slot lifts -/

section Common

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem slotSome_row {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotSome mem s i row) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
  obtain ⟨_, _, _, hr⟩ := h; exact hr

theorem rmi_same_host_eq {l l' : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsame : toHostLog l' = toHostLog l)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm row inc :=
  { hm with
    in_names := by rw [hsame]; exact hm.in_names
    listen_sync := fun hl => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
      exact ⟨a1, a2, a3, by rw [hsame]; exact a4, a5, by rw [hsame]; exact a6⟩
    syn_recv_listen_carried := fun hsr hop hftw => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
      exact ⟨b1, b2, b3, b4, by rw [hsame]; exact b5, b6, b7⟩ }

theorem ackDeferredBelow_mono_local {l l' : List (CallsEv Msg)} {nm : Nat} {rx : Rx}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow l' nm rx := by
  obtain ⟨t0, hmem, h1, h2⟩ := h
  exact ⟨t0, hsub t0 nm hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeadlinesOkCalls l nm a p) : AckDeadlinesOkCalls l' nm a p := by
  intro i j rx hlt hrx hna hnext
  exact (h i j rx hlt hrx hna hnext).imp id (ackDeferredBelow_mono_local hsub)

theorem finishedAckOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : FinishedAckOkCalls l nm a p) : FinishedAckOkCalls l' nm a p := by
  intro i rx hrx hna
  rcases h i rx hrx hna with ⟨k, t, hk, hget, htime, hacks⟩ | ⟨k, e, hk, hget, htime, hend⟩
  · exact Or.inl ⟨k, t, hk, hget, htime.imp id (ackDeferredBelow_mono_local hsub), hacks⟩
  · exact Or.inr ⟨k, e, hk, hget, htime.imp id (ackDeferredBelow_mono_local hsub), hend⟩

/-- The carried row facts for a specific reconstruction of the host log. -/
def RowsWitnessAt (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (cs : Nat → List (Inc Msg)) : Prop :=
  HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
  RowsInvPlus mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l

theorem plus_of_rowsWitness {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs) :
    TcpTopInvPlus mem laws config key s l h :=
  ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, witness⟩, rel.no_wire_close, rel.no_rtt_cleared, rel.open_first⟩

theorem rowsWitnessAt_of_same_rows_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key s l cs)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsWitnessAt mem laws config key s' l' cs := by
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  have hact_back : ∀ i row inc, ActiveRowInc mem laws s' cs l' i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).mp ha.1, ha.2.1, ha.2.2.1, rmi_same_host_eq hsame.symm ha.2.2.2⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsame]; exact hR
  · refine
      (hRows.keep (gen := hs'_gen) (fun i g hnm => by
          rw [hsame] at hnm
          exact hnm)
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hRows.count_ok
          exact ⟨n, hcnt.trans hn, hle⟩
        cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).mp hs)
        live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).mp hs)
        live_no_close_report := fun i row hs =>
          hRows.live_no_close_report i row ((hslot_iff i row).mp hs)
        est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).mp hs)
        est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).mp hs)
        rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).mp hs)
        retrans_limits_wf := fun i row hs =>
          hRows.retrans_limits_wf i row ((hslot_iff i row).mp hs)
        syn_una_iss_sync := fun i row hs =>
          hRows.syn_una_iss_sync i row ((hslot_iff i row).mp hs)
        ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).mp hs)
        receive_shift_sync := fun i row hs =>
          hRows.receive_shift_sync i row ((hslot_iff i row).mp hs)
        pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).mp hs)
        send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).mp hs)
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun i row hs =>
          TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf i row ((hslot_iff i row).mp hs))
            hsame (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hno => by
          rw [hsame] at hnm
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, r, hs, hst, hid, hm⟩ =>
            hno ⟨i, r, (hslot_iff i r).mpr hs, hst, hid, rmi_same_host_eq hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
          hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hij hs1 hs2 =>
          hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        reopen_saved_sync := fun i row inc ha =>
          hRows.reopen_saved_sync i row inc (hact_back i row inc ha) })
  · exact recordsInv_of_same hRec (fun i r hs => (hslot_iff i r).mp hs) (fun _ _ _ => rfl)
  · exact
      { rto_floor := fun i row inc ha => hNB.rto_floor i row inc (hact_back i row inc ha)
        persist_floor := fun i row inc ha => hNB.persist_floor i row inc (hact_back i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hNB.persist_at_una i row inc (hact_back i row inc ha)).clock_mono hclk
        time_wait_exact := fun i row inc ha => hNB.time_wait_exact i row inc (hact_back i row inc ha)
        time_wait_only := fun i row hs => hNB.time_wait_only i row ((hslot_iff i row).mp hs)
        user_timeout_valid := fun i row hs =>
          hNB.user_timeout_valid i row ((hslot_iff i row).mp hs)
        idle_positive_and_eligible := fun i row hs =>
          hNB.idle_positive_and_eligible i row ((hslot_iff i row).mp hs)
        idle_deadlines_exact := fun i row hs =>
          hNB.idle_deadlines_exact i row ((hslot_iff i row).mp hs)
        rtt_min_floor := fun i row hs => hNB.rtt_min_floor i row ((hslot_iff i row).mp hs)
        timers_wake_eq := fun i row hs => hNB.timers_wake_eq i row ((hslot_iff i row).mp hs) }
  · exact
      { owed_conn_replies := fun i row inc ha =>
          hDue.owed_conn_replies i row inc (hact_back i row inc ha)
        active_open_syn_due := fun i row inc ha hss hnx =>
          (hDue.active_open_syn_due i row inc (hact_back i row inc ha) hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk _))⟩)
        ack_deadline_armed := fun i row inc idx rx ha hrx hna hno => by
          obtain ⟨h1, h2, h3, h4⟩ :=
            hDue.ack_deadline_armed i row inc idx rx (hact_back i row inc ha) hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub)
              (fun hle => Nat.le_trans hle hclk)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun i row inc t0 ha ht0 => by
          obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed i row inc t0 (hact_back i row inc ha) ht0
          refine ⟨h1, ?_⟩
          rcases h2 with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk))
        unacked_retransmit_armed := fun i row inc ha hlt =>
          (hDue.unacked_retransmit_armed i row inc (hact_back i row inc ha) hlt).imp id
            (Or.imp (fun d => d.clock_mono hclk) id)
        zwp_armed := fun i row inc b ha hpw hbuf => by
          obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b (hact_back i row inc ha) hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h1 he with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk)))
          · rcases h2 he with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk))
        fin_queued_ready := fun i row inc ha =>
          hDue.fin_queued_ready i row inc (hact_back i row inc ha)
        fin_queued_progress := fun i row inc ha hf => by
          rcases hDue.fin_queued_progress i row inc (hact_back i row inc ha) hf with
            d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk _))))
        unsent_progress := fun i row inc ha hft hne hbuf huna => by
          rcases hDue.unsent_progress i row inc (hact_back i row inc ha) hft hne hbuf huna with
            d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk _)))
        pending_reset_tracked := fun i row hs =>
          hDue.pending_reset_tracked i row ((hslot_iff i row).mp hs)
        pending_report_pullable := fun _ _ _ ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-- **Master same-rows / same-host-log lift.** Any step that preserves the
slot table (`SlotSome mem s' i r ↔ SlotSome mem s i r`), keeps `toHostLog`,
does not move the host clock back, keeps deferred markers and pulls back
`Recoverable` lifts a plain `TcpTopRel` conclusion directly to `TcpTopInvPlus`
by reusing the old witness `cs`. -/
theorem tcpTopInvPlus_of_same_rows_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h h' : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hRel' : TcpTopRel mem laws config key s' l' h')
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    TcpTopInvPlus mem laws config key s' l' h' := by
  obtain ⟨cs, witness⟩ := H.witness
  exact plus_of_rowsWitness hRel'
    (rowsWitnessAt_of_same_rows_same_hostLog (cs := cs) witness hcnt hslot_iff hsame hclk hsub hrecBack)

theorem slotSome_iff_of_rows {s s' : Tcp M Bf Rn Rw Ow}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r := by
  intro i r
  unfold SlotSome
  rw [hcnt, hrow i]

/-- Lift a refused host call (returning `.Refused te` with unchanged rows and
`es = [.hostRefused t ask err]`) directly to `CallOblPlus`. -/
theorem callOblPlus_of_refused_rowsEquiv
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hcall : (tcpHostApi mem).call s now (c, data) = ok ((.Refused te, []), s'))
    (heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err) :
    CallOblPlus mem laws config key s l h now (c, data) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data)), .up (.answer (.Refused te, []))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := TcpLayerTopHandshakeSpecs.step_noop_event
    (xs := [.above (.call (c, data)), .up (.answer (.Refused te, []))])
    now eff ev H.toRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h0 => by simp [ev] at h0)
    (unmatchedIcmpOk_append H.toRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove, ask])
    hup_ev
    (by simp [ev, CallsEv.down, downs])
  have hRel' := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv heq hRel1
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hclk : s.clock.val ≤ s'.clock.val := by
    rw [heq.2.2.2.2.2.2.2.2.2.2.2.1]; change s.clock.val ≤ eff.val; omega
  have hlatle : (tcpHostForm config.receive_bytes key).latest l ≤
      (tcpHostForm config.receive_bytes key).latest (l ++ [ev]) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hneu : TcpLayerTopCloseLog.Neutral ev := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ [ev])
        ((tcpHostForm config.receive_bytes key).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) :=
    TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle
  refine ⟨(.Refused te, []), s', [ev], hcall, ?_, hAt, hOT⟩
  have hs'_gen : s'.generation = s.generation := heq.generation
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'
    heq.2.2.2.2.2.2.2.2.2.2.2.2.1
    (slotSome_iff_of_rows heq.2.2.2.2.2.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack

end Common

/-! ## Section 5: `call_status` & `call_set` (EXACT `RecordsPreserved` signatures) -/

section StatusSet

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem closed_ack_of_recoverable_latest_local
    {l' : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)} {nm : Nat} {c : Inc Msg}
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs')
    (hreop : Uniq.AllReopenClean (cs' nm)) (hls : Uniq.AllListenStartClean (cs' nm))
    (hws : Uniq.SynsWsConsistent c.proto)
    (ht' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ (tcpHostForm config.receive_bytes key).latest l')
    (hrec' : (tcpHostForm config.receive_bytes key).Recoverable l'
      ((tcpHostForm config.receive_bytes key).latest l'))
    (hnm : nm ∈ names (toHostLog l')) (hc : c ∈ cs' nm) (hend : ended c.proto = true) :
    AckDeadlinesOkCalls l' nm c.agreed c.proto ∧ FinishedAckOkCalls l' nm c.agreed c.proto := by
  have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR' ht' hrec' hnm hreop hls hc hws
  obtain ⟨net, -, -, htr⟩ := (hR'.1 nm hnm).2.2.2.2.2.2.2.2 c hc
  exact ⟨hack, TcpLayerTopDataAlign.finishedAckOkCalls_of_ended_ackDeadlines htr.2.2.2.2.1 hend hack⟩

end StatusSet

#print axioms tcpTopInvPlus_of_same_rows_same_hostLog

#print axioms callOblPlus_of_refused_rowsEquiv

end TcpLayerTopRowsInvPlusHost
