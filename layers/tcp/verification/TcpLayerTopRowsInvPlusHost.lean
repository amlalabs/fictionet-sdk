import TcpLayerTopRowDeferredOriginNative
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopClosePullStep
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersAuxRfc
import TcpLayerTopHandshakeStatusSet
import TcpLayerTopHandshakeOpen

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
5. `deferred`: `deferred_nothing_plus`, `deferred_reset_plus`,
   `deferred_row_unarmed_plus`, `deferred_row_plus` (emitting
   `Entry.lowerDeferred` when `canArmDeferredFirst = true` so
   `RowRecovery.handoff_sync` is preserved via `RowRecovery.lowerDeferred`,
   emitting `Entry.lowerDeferred` when `canArmDeferredFirst = true` to preserve `RowRecovery.handoff_sync`),
   `timerRowDeferred_live_plus`, and `deferred_of_same_hostLog`.
6. `call_status`: `call_status_plus` (exact `RecordsPreserved.call_status` signature).
7. `call_set`: `call_set_plus` (exact `RecordsPreserved.call_set` signature;
   modular on `SettingPreserves` / `SettingWf` / `RowStepOk`).
8. `call_open_passive`: `call_open_passive_plus` (exact
   `RecordsPreserved.call_open_passive` signature).
9. `call_open_active`: `call_open_active_plus` (exact
   `RecordsPreserved.call_open_active` signature).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

/-! ## Section 1: Shared same-host-log, refused-call, and fresh-slot lifts -/

section Common

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem slotSome_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotSome mem s i row) :
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
  obtain ⟨_, _, _, hr⟩ := h; exact hr

private theorem rmi_same_host_eq {l l' : List (CallsEv Msg)} {nm : Nat}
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

private theorem ackDeferredBelow_mono_local {l l' : List (CallsEv Msg)} {nm : Nat} {rx : Rx}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow l' nm rx := by
  obtain ⟨t0, hmem, h1, h2⟩ := h
  exact ⟨t0, hsub t0 nm hmem, h1, h2⟩

private theorem ackDeadlinesOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeadlinesOkCalls l nm a p) : AckDeadlinesOkCalls l' nm a p := by
  intro i j rx hlt hrx hna hnext
  exact (h i j rx hlt hrx hna hnext).imp id (ackDeferredBelow_mono_local hsub)

private theorem finishedAckOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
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

private theorem plus_of_rowsWitness {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs) :
    TcpTopInvPlus mem laws config key s l h :=
  ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, witness⟩, rel.no_wire_close, rel.open_first⟩

private theorem rowsWitnessAt_of_same_rows_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key s l cs)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    RowsWitnessAt mem laws config key s' l' cs := by
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  have hact_back : ∀ i row inc, ActiveRowInc mem laws s' cs l' i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).mp ha.1, ha.2.1, ha.2.2.1, rmi_same_host_eq hsame.symm ha.2.2.2⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsame]; exact hR
  · refine
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hRows.count_ok
          exact ⟨n, hcnt.trans hn, hle⟩
        gen_mono := fun i row g hs hnm => by
          rw [hsame] at hnm
          exact hRows.gen_mono i row g ((hslot_iff i row).mp hs) hnm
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
          hRows.reopen_saved_sync i row inc (hact_back i row inc ha) }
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
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    TcpTopInvPlus mem laws config key s' l' h' := by
  obtain ⟨cs, witness⟩ := H.witness
  exact plus_of_rowsWitness hRel'
    (rowsWitnessAt_of_same_rows_same_hostLog (cs := cs) witness hcnt hslot_iff hsame hclk hsub hrecBack)

private theorem slotSome_iff_of_rows {s s' : Tcp M Bf Rn Rw Ow}
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r := by
  intro i r
  unfold SlotSome
  rw [hcnt, hrow i]

/-- Lift a refused host call (returning `.Refused te` with unchanged rows and
`es = [.hostRefused t ask err]`) directly to `CallOblPlus`. -/
theorem callOblPlus_of_refused_rowsEquiv
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data out : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hcall : (tcpHostApi mem).call s now (c, data, out) = ok ((.Refused te, out), s'))
    (heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err) :
    CallOblPlus mem laws config key s l h now (c, data, out) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data, out))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data, out)), .up (.answer (.Refused te, out))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := TcpLayerTopHandshakeSpecs.step_noop_event
    (xs := [.above (.call (c, data, out)), .up (.answer (.Refused te, out))])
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
  refine ⟨(.Refused te, out), s', [ev], hcall, ?_, hAt, hOT⟩
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'
    heq.2.2.2.2.2.2.2.2.2.2.2.2.1
    (slotSome_iff_of_rows heq.2.2.2.2.2.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.2.2.2.2.2)
    hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack

end Common

/-! ## Section 2: `unblocked`, `release`, `refused` -/

section UnblockedReleaseRefused

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem lastRecords_with_owes_cold_reports {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (o : Bool) (c : U8) (rep : conn.Reports) (h : LastRecords lwE row L) :
    LastRecords lwE { row with owes := o, incarnation.cold_mask := c, reports := rep } L :=
  ⟨fun inc hlast =>
    let ⟨h1, h2, h3, h4⟩ := h.last inc hlast
    ⟨{ h1 with
          deferred_origin := fun f => { h1.deferred_origin f with },
          flight_cover := TcpLayerTopRowRecovery.flightCover_of_same h1.flight_cover id rfl rfl rfl
            ⟨[], (List.append_nil _).symm⟩
          resent_sync := h1.resent_sync.of_same id rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) },
      { h2 with
          syn_sent := fun hs => { h2.syn_sent hs with },
          syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_same h2.syn_recv_fresh rfl rfl rfl rfl rfl rfl rfl,
          rto_armed := fun f hd lt => h2.rto_armed f hd lt,
          syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_same h2.syn_recv_lost rfl rfl rfl rfl rfl rfl rfl rfl,
          fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_same h2.fw1_syn_cong rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl rfl },
      { h3 with }, { h4 with }⟩,
   SavedEst.of_kept h.saved (ReopenKept.of_same rfl rfl)⟩

private theorem lastRecords_walkRow {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {b : Bool} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : LastRecords lwE row L) :
    LastRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) L := by
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq]
  exact lastRecords_with_owes_cold_reports o c row.reports h

private theorem clear_deferred_plus_at {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs)
    (hcd : Tcp.clear_deferred mem s = ok s') :
    RowsWitnessAt mem laws config key s' l cs := by
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  obtain ⟨t', hcd_eq, hcnt', hiff⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ =>
      let ⟨n, hn, _⟩ := hRows.count_ok; ⟨n, hn⟩)
  rw [hcd_eq] at hcd
  obtain rfl := ok_inj hcd
  let b : Bool := (s.deferred_mask &&& DEFERRED_ROWS) != 0#u8
  have hslot_back : ∀ i row', SlotSome mem (TcpLayerTopTimersDeferred.cleared s t') i row' →
      ∃ row, SlotSome mem s i row ∧ row' = TcpLayerTopTimersDeferred.walkRow b row :=
    fun i row' hs' => (hiff i row').1 hs'
  have hact_back : ∀ i row' inc,
      ActiveRowInc mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l i row' inc →
      ∃ row, row' = TcpLayerTopTimersDeferred.walkRow b row ∧ ActiveRowInc mem laws s cs l i row inc := by
    intro i row' inc ⟨hs', hst', hlast', hm'⟩
    obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
    rw [TcpLayerTopTimersDeferred.walkRow_id] at hlast' hm'
    refine ⟨row, rfl, hs, by rwa [TcpLayerTopTimersDeferred.walkRow_state] at hst', hlast',
      (TcpLayerTopTimersDeferred.rmi_walk (laws := laws) row inc).1 hm'⟩
  have howns_fwd : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws (TcpLayerTopTimersDeferred.cleared s t') l nm inc := by
    intro nm inc ⟨i, row, hs, hst, hid, hm⟩
    exact ⟨i, TcpLayerTopTimersDeferred.walkRow b row, (hiff i _).2 ⟨row, hs, rfl⟩,
      by rwa [TcpLayerTopTimersDeferred.walkRow_state],
      by rwa [TcpLayerTopTimersDeferred.walkRow_id],
      (TcpLayerTopTimersDeferred.rmi_walk (laws := laws) row inc).2 hm⟩
  have hRec' : RecordsInv laws (TcpLayerTopTimersDeferred.cleared s t') cs := by
    intro i row' hs'
    obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
    rw [TcpLayerTopTimersDeferred.walkRow_id]
    exact lastRecords_walkRow (hRec i row hs)
  have hRows' : RowsInv mem laws config key (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { count_ok := by
        obtain ⟨n, hn, hle⟩ := hRows.count_ok
        exact ⟨n, hcnt'.trans hn, hle⟩
      gen_mono := fun i row' g hs' hnm => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_generation]
        exact hRows.gen_mono i row g hs hnm
      cold_mask_sound := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        have hsound := hRows.cold_mask_sound i row hs
        unfold TcpLayerTopTimersDeferred.walkRow
        split
        · unfold TcpLayerTopTimersDeferred.clrRow
          split
          · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
            · have htx : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX) =
                  (row.cold_mask &&& conn.COLD_TX) := by
                apply UScalar.eq_of_val_eq
                have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
                    (row.cold_mask &&& conn.COLD_TX).bv := by
                  rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
                  have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
                    unfold conn.COLD_DEFERRED conn.COLD_TX; decide
                  rw [h1]
                exact congrArg BitVec.toNat hbv
              change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
              rw [← UScalar.val_and, htx, UScalar.val_and]; exact hsound.1 h0
            · have hrx : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX) =
                  (row.cold_mask &&& conn.COLD_RX) := by
                apply UScalar.eq_of_val_eq
                have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
                    (row.cold_mask &&& conn.COLD_RX).bv := by
                  rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
                  have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
                    unfold conn.COLD_DEFERRED conn.COLD_RX; decide
                  rw [h1]
                exact congrArg BitVec.toNat hbv
              change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
              rw [← UScalar.val_and, hrx, UScalar.val_and]; exact hsound.2 h0
          · exact hsound
        · exact hsound
      live_no_reset := fun i row' hs' hst => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_state] at hst
        rw [TcpLayerTopTimersDeferred.walkRow_reset]
        exact hRows.live_no_reset i row hs hst
      live_no_close_report := fun i row' hs' hst => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_state] at hst
        rw [TcpLayerTopTimersDeferred.walkRow_reports]
        exact hRows.live_no_close_report i row hs hst
      est_fin_none := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.est_fin_none i row hs
      est_recv_fin := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.est_recv_fin i row hs
      rx_shift_eq := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.rx_shift_eq i row hs
      retrans_limits_wf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.retrans_limits_wf i row hs
      syn_una_iss_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.syn_una_iss_sync i row hs
      ts_offset_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.ts_offset_sync i row hs
      receive_shift_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.receive_shift_sync i row hs
      pre_sync_clean := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.pre_sync_clean i row hs
      send_max_le_buf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.send_max_le_buf i row hs
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        have hwf := hRows.slot_wf i row hs
        obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hcl => ?_, fun hl => ?_, fun hf => ?_⟩
        · obtain ⟨hc1, hc2, hcd0⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl
          have hsame_cl : TcpLayerTopTimersDeferred.walkRow b row = row :=
            TcpLayerTopTimersDeferred.walkRow_of_clear b row hcd0
          rw [← heq, hsame_cl]
          exact ⟨hc1, hc2, hcd0⟩
        · obtain ⟨w, inc, hlast, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
          exact ⟨w, inc, hlast,
            (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row o c inc).2 hm, hg⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hlast, hm, hg⟩ :=
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hf
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hlast,
            (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row o c inc).2 hm, hg⟩
      closed_inc_ended := fun nm hnm inc hinc hno =>
        hRows.closed_inc_ended nm hnm inc hinc (fun hown => hno (howns_fwd nm inc hown))
      unique_tcb := fun i j r1 r2 hij hs1 hs2 => by
        obtain ⟨o1, h1, rfl⟩ := hslot_back i r1 hs1
        obtain ⟨o2, h2, rfl⟩ := hslot_back j r2 hs2
        obtain ⟨_, _, e1⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o1
        obtain ⟨_, _, e2⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o2
        rw [e1, e2]; exact hRows.unique_tcb i j o1 o2 hij h1 h2
      unique_listen := fun i j r1 r2 hij hs1 hs2 => by
        obtain ⟨o1, h1, rfl⟩ := hslot_back i r1 hs1
        obtain ⟨o2, h2, rfl⟩ := hslot_back j r2 hs2
        obtain ⟨_, _, e1⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o1
        obtain ⟨_, _, e2⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o2
        rw [e1, e2]; exact hRows.unique_listen i j o1 o2 hij h1 h2
      reopen_saved_sync := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.reopen_saved_sync i row inc ha0 }
  have hNB' : NotBeforeInv mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { rto_floor := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.rto_floor i row inc ha0
      persist_floor := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.persist_floor i row inc ha0
      persist_at_una := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.persist_at_una i row inc ha0
      time_wait_exact := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.time_wait_exact i row inc ha0
      time_wait_only := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.time_wait_only i row hs
      user_timeout_valid := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.user_timeout_valid i row hs
      idle_positive_and_eligible := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.idle_positive_and_eligible i row hs
      idle_deadlines_exact := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.idle_deadlines_exact i row hs
      rtt_min_floor := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.rtt_min_floor i row hs
      timers_wake_eq := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.timers_wake_eq i row hs }
  have hready : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → RowReadyOrDeferred row →
      RowReadyOrDeferred (TcpLayerTopTimersDeferred.walkRow b row) := by
    intro i row hs hst hr
    rcases hr with ho | hd
    · exact Or.inl (TcpLayerTopTimersDeferred.walkRow_owes b row ho)
    · have hb : b = true := by
        have hdm := rel.host_queue.deferred_rows_sync ⟨i, row, hs, hst, hd⟩
        exact (TcpLayerTopTimersDeferred.u8_bne_zero_iff _).mpr (fun h0 => hdm (UScalar.eq_of_val_eq h0))
      exact Or.inl (TcpLayerTopTimersDeferred.walkRow_owes_of_deferred b row hb hd)
  have hDue' : DueInv mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { owed_conn_replies := fun i row' inc ha hne => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        exact hready i row ha0.1 ha0.2.1 (hDue.owed_conn_replies i row inc ha0 hne)
      active_open_syn_due := fun i row' inc ha hst hnx => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        have hst0 : row.state = .SynSent := by rw [TcpLayerTopTimersDeferred.walkRow_state] at hst; exact hst
        have hnx0 : row.send.next = row.send.iss := by rw [heq] at hnx; exact hnx
        rcases hDue.active_open_syn_due i row inc ha0 hst0 hnx0 with d1 | d2
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (by rw [heq]; exact d2)
      ack_deadline_armed := fun i row' inc idx rx ha hrx hna hno => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed i row inc idx rx ha0 hrx hna hno
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        refine ⟨by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c1,
          by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c2,
          by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c3, ?_⟩
        rcases c4 with ⟨ha1, ho⟩ | ⟨ha1, hdef, _⟩ | ht
        · exact Or.inl ⟨by rw [heq]; exact ha1, TcpLayerTopTimersDeferred.walkRow_owes b row ho⟩
        · have hb : b = true := by
            have hdm := rel.host_queue.deferred_rows_sync ⟨i, row, ha0.1, ha0.2.1, hdef⟩
            exact (TcpLayerTopTimersDeferred.u8_bne_zero_iff _).mpr (fun h0 => hdm (UScalar.eq_of_val_eq h0))
          exact Or.inl ⟨by rw [heq]; exact ha1, TcpLayerTopTimersDeferred.walkRow_owes_of_deferred b row hb hdef⟩
        · exact Or.inr (Or.inr (by rw [heq]; exact ht))
      unacked_rto_armed := fun i row' inc t0 ha ht0 => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed i row inc t0 ha0 ht0
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        refine ⟨by rw [heq]; exact h1, ?_⟩
        rcases h2 with d1 | d2 | d3
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      zwp_armed := fun i row' inc b0 ha hpw hbuf => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        have hbuf0 : 0 < row.send_buffer.len.val := by rw [heq] at hbuf; exact hbuf
        obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b0 ha0 hpw hbuf0
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have he0 : row.send.una = row.send.next := by rw [heq] at he; exact he
          rcases h1 he0 with d1 | d2 | d3
          · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
          · exact Or.inr (Or.inl (by rw [heq]; exact d2))
          · exact Or.inr (Or.inr (by rw [heq]; exact d3))
        · have he0 : row.send.una.val < row.send.next.val := by rw [heq] at he; exact he
          rcases h2 he0 with d1 | d2 | d3
          · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
          · exact Or.inr (Or.inl (by rw [heq]; exact d2))
          · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      fin_queued_ready := fun i row' inc ha h1 h2 h3 => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at h1 h2 h3
        exact hready i row ha0.1 ha0.2.1 (hDue.fin_queued_ready i row inc ha0 h1 h2 h3)
      fin_queued_progress := fun i row' inc ha hf => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at hf
        rcases hDue.fin_queued_progress i row inc ha0 hf with d1 | d2 | d3 | d4
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (Or.inl (by rw [heq]; exact d3)))
        · exact Or.inr (Or.inr (Or.inr (by rw [heq]; exact d4)))
      unsent_progress := fun i row' inc ha hft hne hbuf huna => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at hft hne hbuf huna
        rcases hDue.unsent_progress i row inc ha0 hft hne hbuf huna with d1 | d2 | d3
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      pending_reset_tracked := fun i row' hs' hne => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_reset] at hne
        exact TcpLayerTopTimersDeferred.walkRow_owes b row (hDue.pending_reset_tracked i row hs hne)
      pending_report_pullable := fun _ _ _ ha hno =>
        absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hR, ⟨hRows', hRec'⟩, hNB', hDue'⟩

/-- Clearing the lower deferral preserves the carried row facts. -/
theorem clear_deferred_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hcd : Tcp.clear_deferred mem s = ok s')
    (hRel' : TcpTopRel mem laws config key s' l h) :
    TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨cs, witness⟩ := H.witness
  exact plus_of_rowsWitness (cs := cs) hRel' (clear_deferred_plus_at H.toRel witness hcd)

/-- **Field 1 (`unblocked`) — EXACT `RecordsPreserved.unblocked` signature.** -/
theorem records_unblocked {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hunb : (tcpTakes mem).LayerInst.unblocked s = ok s')
    (hRel' : TcpTopRel mem laws config key s' l h) :
    TcpTopInvPlus mem laws config key s' l h := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at hunb
  split at hunb
  · exact clear_deferred_plus H hunb hRel'
  · obtain rfl := ok_inj hunb
    exact H

/-- Unblocking preserves the carried row facts at the selected host log reconstruction. -/
theorem unblocked_step_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsWitnessAt mem laws config key s' l cs := by
  obtain ⟨s', hunb, hrel'⟩ := TcpLayerTopTimersDeferred.unblocked_step rel
  refine ⟨s', hunb, hrel', ?_⟩
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at hunb
  split at hunb
  · exact clear_deferred_plus_at rel witness hunb
  · obtain rfl := ok_inj hunb
    exact witness

/-- Direct `TcpTopInvPlus` step for `Layer.unblocked`. -/
theorem unblocked_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨s', hunb, hRel'⟩ := TcpLayerTopTimersDeferred.unblocked_step H.toRel
  exact ⟨s', hunb, records_unblocked H hunb hRel'⟩

/-- **Field 2 (`release`)** over any host-log-neutral suffix `es'` (since
`Holds.release s' now k? = ok s'`). -/
theorem release_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {k?}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (hrel : (tcpTakes mem).HoldsInst.release s' now k? = ok s'')
    (hRel'' : TcpTopRel mem laws config key s'' (l' ++ es') h'')
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l')) :
    TcpTopInvPlus mem laws config key s'' (l' ++ es') h'' := by
  have heq : s'' = s' := (ok_inj hrel).symm
  subst heq
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- **Field 3 (`refused`)** over any host-log-neutral suffix `es'` (since
`Takes.refused s' now why = ok s'`). -/
theorem refused_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {why}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (href : (tcpTakes mem).refused s' now why = ok s'')
    (hRel'' : TcpTopRel mem laws config key s'' (l' ++ es') h'')
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l')) :
    TcpTopInvPlus mem laws config key s'' (l' ++ es') h'' := by
  have heq : s'' = s' := (ok_inj href).symm
  subst heq
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- Direct `TcpTopInvPlus` step for `Takes.refused` emitting `[.upperRefusal t]`. -/
theorem refused_upperRefusal_plus
    {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    {why : Ur} {t' : Nat}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (hRel'' : TcpTopRel mem laws config key s' (l' ++ [.upperRefusal t']) (h' ++ [.above (.refusal why)])) :
    TcpTopInvPlus mem laws config key s' (l' ++ [.upperRefusal t']) (h' ++ [.above (.refusal why)]) := by
  have hneu : TcpLayerTopCloseLog.Neutral (.upperRefusal t') :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hsame : toHostLog (l' ++ [.upperRefusal t']) = toHostLog l' := by
    rw [toHostLog_append]; simp [toHostLog]
  have hlatle : (tcpHostForm config.receive_bytes key).latest l' ≤
      (tcpHostForm config.receive_bytes key).latest (l' ++ [.upperRefusal t']) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx)
    (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle)

end UnblockedReleaseRefused

/-! ## Section 3: `pull` (`pull_core_plus`, `pull_step_plus`, `pull_of_same_hostLog`) -/

section Pull

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem pull_keeps_close_report_none (row : conn.Conn Bf Rn) (remaining : conn.Reports)
    (before : row.reports.close = .None) {report : Report}
    (reports : rowPendingReports row = report :: rowPendingReports { row with reports := remaining }) :
    remaining.close = .None := by
  have noClose : ∀ r, (r = .closedNormally ∨ r = .aborted ∨ r = .refused ∨
      r = .userTimeout ∨ r = .closing) → r ∉ rowPendingReports { row with reports := remaining } := by
    intro r kind member
    have oldMember : r ∈ rowPendingReports row := by rw [reports]; exact List.mem_cons_of_mem _ member
    unfold rowPendingReports at oldMember
    rw [before] at oldMember
    simp only [List.nil_append, List.mem_append] at oldMember
    rcases oldMember with ((h | h) | h) | h <;>
      (split at h <;> simp at h; subst r; rcases kind with k | k | k | k | k <;> cases k)
  cases h : remaining.close with
  | None => rfl
  | Normal => exact absurd (by simp [rowPendingReports, h]) (noClose .closedNormally (Or.inl rfl))
  | Aborted => exact absurd (by simp [rowPendingReports, h]) (noClose .aborted (Or.inr (Or.inl rfl)))
  | Refused => exact absurd (by simp [rowPendingReports, h]) (noClose .refused (Or.inr (Or.inr (Or.inl rfl))))
  | UserTimeout => exact absurd (by simp [rowPendingReports, h]) (noClose .userTimeout (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | Closing => exact absurd (by simp [rowPendingReports, h]) (noClose .closing (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- A pull can change the reports of the slot it reads. -/
def PullRowsFrame (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row', SlotSome mem after i row' →
    ∃ row, SlotSome mem before i row ∧ ∃ reports, row' = { row with reports := reports }

private theorem pullRowsFrame_of_same {before after : Tcp M Bf Rn Rw Ow}
    (slots : ∀ i row, SlotSome mem after i row → SlotSome mem before i row) :
    PullRowsFrame mem before after :=
  fun i row slot => ⟨row, slots i row slot, row.reports, rfl⟩

private theorem rowsWitnessAt_of_pull_up
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key s l cs)
    {now1 : U64} {t' tr : Rw} {i : Usize} {r : conn.Conn Bf Rn}
    {rep : conn.Report} {rs : conn.Reports}
    {tr' : fictionet_interface_streams.tcp.TcpReport}
    (hnow : s.clock.val ≤ now1.val)
    (hsk : TcpLayerTopClosePull.Skimmed mem s.rows tr 0 i.val)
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
    ∃ prs prs', pendingReports l = some prs ∧ TcpLayerTopCloseReports.NoDupSlot prs ∧
      removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs' ∧
      TcpTopRel mem laws config key { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)])
        (h ++ [.up (.record (.Report rr))]) ∧
      RowsWitnessAt mem laws config key { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)]) cs ∧
      PullRowsFrame mem s { s with clock := now1, rows := t', reports_owed := s.reports_owed } := by
  let rr : fictionet_interface_streams.tcp.TcpRowReport :=
    { «name» := { row := i, generation := r.generation }, report := tr' }
  let ev : CallsEv Msg := .pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := s.reports_owed }
  let l' : List (CallsEv Msg) := l ++ [ev]
  obtain ⟨prs, prs', hprs, hnd, hrem, hRel'⟩ :=
    TcpLayerTopClosePullStep.rel_pull_up rel hnow hsk hrow hpend htake hct hrows' htr hsro tEv htEv hlt
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  have hcountEq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hct.trans hsk.1
  have htrEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row tr j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
    TcpLayerTopClosePullStep.skimmed_rows_eq rel hsk
  have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j => by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _
    rw [hrows' j, htrEq j]
  have hslotI : SlotSome mem s i r := TcpLayerTopCloseStale.slot_of_row rel hrow
  obtain ⟨hen, hlist, -, -⟩ := TcpLayerTopCloseReports.take_report_pending
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r rep rs tr' hpend htake htr
  have hcl_keep : r.state ≠ .Closed → rs.close = conn.CloseReport.None :=
    fun live => pull_keeps_close_report_none r rs (hRows.live_no_close_report i r hslotI live) hlist
  have hsame : toHostLog l' = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = i ∧ r' = { r with reports := rs }) ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hj, hr'⟩
    rw [hcountEq] at hn
    rw [hrowEq j] at hr'
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at hr'
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
    · simp only [hji, ↓reduceIte] at hr'
      exact Or.inr ⟨hji, n, hn, hj, hr'⟩
  have hslotFwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s' j (if j = i then { r with reports := rs } else r0) := by
    intro j r0 ⟨n, hn, hj, hr0⟩
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      exact ⟨n, hcountEq.trans hn, hj, by rw [hrowEq j]; simp⟩
    · simp only [hji, ↓reduceIte]
      exact ⟨n, hcountEq.trans hn, hj, by rw [hrowEq j]; simp [hji, hr0]⟩
  have hrmi_rep : ∀ (nm : Nat) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm { r with reports := rs } inc :=
    fun _ _ hm => TcpLayerTopClosePullStep.rmi_reports hen hm hsame
  have hrmi_rep_back : ∀ (nm : Nat) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm { r with reports := rs } inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc := fun _ _ hm => by
    have hm0 := TcpLayerTopClosePullStep.rmi_reports (rs := r.reports) (r := { r with reports := rs }) hen.symm hm hsame.symm
    exact hm0
  have hactBack : ∀ j r' inc, ActiveRowInc mem laws s' cs l' j r' inc →
      (j = i ∧ r' = { r with reports := rs } ∧ ActiveRowInc mem laws s cs l i r inc) ∨
      (j ≠ i ∧ ActiveRowInc mem laws s cs l j r' inc) := by
    intro j r' inc ⟨hsl, hst, hlast, hm⟩
    rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact Or.inl ⟨rfl, rfl, hslotI, hst, hlast, hrmi_rep_back _ _ hm⟩
    · exact Or.inr ⟨hji, hsl0, hst, hlast, rmi_same_host_eq hsame.symm hm⟩
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l' :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    intro hrec
    have hle' : tEv ≤ (tcpHostForm config.receive_bytes key).latest l' := by
      rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
      exact Nat.le_max_right _ _
    exact TcpLayerTopCloseReports.recoverable_drop_pullReport config.receive_bytes key hlt hle' hrec
  have hRec' : RecordsInv laws s' cs := by
    intro j r' hsl
    rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨_, hsl0⟩
    · subst hji; subst hr'
      exact lastRecords_with_owes_cold_reports r.owes r.cold_mask rs (hRec j r hslotI)
    · exact hRec j r' hsl0
  have frame : PullRowsFrame mem s s' := by
    intro j row' slot
    rcases hslotBack j row' slot with ⟨rfl, rfl⟩ | ⟨_, sameSlot⟩
    · exact ⟨r, hslotI, rs, rfl⟩
    · exact ⟨row', sameSlot, row'.reports, rfl⟩
  refine ⟨prs, prs', hprs, hnd, hrem, hRel', ⟨?_, ⟨?_, hRec'⟩, ?_, ?_⟩, frame⟩
  · rw [hsame]; exact hR
  · refine
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hRows.count_ok
          exact ⟨n, hcountEq.trans hn, hle⟩
        gen_mono := fun j r' g hs hnm => by
          rw [hsame] at hnm
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.gen_mono j r g hslotI hnm
          · exact hRows.gen_mono j r' g hs0 hnm
        cold_mask_sound := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.cold_mask_sound j r hslotI
          · exact hRows.cold_mask_sound j r' hs0
        live_no_reset := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.live_no_reset j r hslotI
          · exact hRows.live_no_reset j r' hs0
        live_no_close_report := fun j r' hs hst => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hcl_keep hst
          · exact hRows.live_no_close_report j r' hs0 hst
        est_fin_none := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.est_fin_none j r hslotI
          · exact hRows.est_fin_none j r' hs0
        est_recv_fin := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.est_recv_fin j r hslotI
          · exact hRows.est_recv_fin j r' hs0
        rx_shift_eq := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.rx_shift_eq j r hslotI
          · exact hRows.rx_shift_eq j r' hs0
        retrans_limits_wf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.retrans_limits_wf j r hslotI
          · exact hRows.retrans_limits_wf j r' hs0
        syn_una_iss_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.syn_una_iss_sync j r hslotI
          · exact hRows.syn_una_iss_sync j r' hs0
        ts_offset_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.ts_offset_sync j r hslotI
          · exact hRows.ts_offset_sync j r' hs0
        receive_shift_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.receive_shift_sync j r hslotI
          · exact hRows.receive_shift_sync j r' hs0
        pre_sync_clean := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.pre_sync_clean j r hslotI
          · exact hRows.pre_sync_clean j r' hs0
        send_max_le_buf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hRows.send_max_le_buf j r hslotI
          · exact hRows.send_max_le_buf j r' hs0
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'
            exact TcpLayerTopClosePullStep.slotWf_reports hen (hRows.slot_wf j r hslotI) hsame
          · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r' hs0) hsame (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hno => by
          rw [hsame] at hnm
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            by_cases hji : j = i
            · subst hji
              have hr0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r0) := slotSome_row hs0
              rw [hrow] at hr0; obtain rfl := Option.some.inj (ok_inj hr0)
              have hsl' := hslotFwd j r hs0
              simp only [↓reduceIte] at hsl'
              exact hno ⟨j, { r with reports := rs }, hsl', hst, hid, hrmi_rep _ _ hm⟩
            · have hsl' := hslotFwd j r0 hs0
              simp only [hji, ↓reduceIte] at hsl'
              exact hno ⟨j, r0, hsl', hst, hid, rmi_same_host_eq hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
          rcases hslotBack j1 r1 hs1 with ⟨h1, rfl⟩ | ⟨_, h1⟩ <;>
            rcases hslotBack j2 r2 hs2 with ⟨h2, rfl⟩ | ⟨_, h2⟩
          · exact absurd (h1.trans h2.symm) hne
          · subst h1; exact hRows.unique_tcb j1 j2 r r2 hne hslotI h2
          · subst h2; exact hRows.unique_tcb j1 j2 r1 r hne h1 hslotI
          · exact hRows.unique_tcb j1 j2 r1 r2 hne h1 h2
        unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
          rcases hslotBack j1 r1 hs1 with ⟨h1, rfl⟩ | ⟨_, h1⟩ <;>
            rcases hslotBack j2 r2 hs2 with ⟨h2, rfl⟩ | ⟨_, h2⟩
          · exact absurd (h1.trans h2.symm) hne
          · subst h1; exact hRows.unique_listen j1 j2 r r2 hne hslotI h2
          · subst h2; exact hRows.unique_listen j1 j2 r1 r hne h1 hslotI
          · exact hRows.unique_listen j1 j2 r1 r2 hne h1 h2
        reopen_saved_sync := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hRows.reopen_saved_sync j r inc ha0
          · exact hRows.reopen_saved_sync j r' inc ha0 }
  · exact
      { rto_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hNB.rto_floor j r inc ha0
          · exact hNB.rto_floor j r' inc ha0
        persist_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hNB.persist_floor j r inc ha0
          · exact hNB.persist_floor j r' inc ha0
        persist_at_una := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact (hNB.persist_at_una j r inc ha0).clock_mono hnow
          · exact (hNB.persist_at_una j r' inc ha0).clock_mono hnow
        time_wait_exact := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hNB.time_wait_exact j r inc ha0
          · exact hNB.time_wait_exact j r' inc ha0
        time_wait_only := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.time_wait_only j r hslotI
          · exact hNB.time_wait_only j r' hs0
        user_timeout_valid := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.user_timeout_valid j r hslotI
          · exact hNB.user_timeout_valid j r' hs0
        idle_positive_and_eligible := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.idle_positive_and_eligible j r hslotI
          · exact hNB.idle_positive_and_eligible j r' hs0
        idle_deadlines_exact := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.idle_deadlines_exact j r hslotI
          · exact hNB.idle_deadlines_exact j r' hs0
        rtt_min_floor := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.rtt_min_floor j r hslotI
          · exact hNB.rtt_min_floor j r' hs0
        timers_wake_eq := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hNB.timers_wake_eq j r hslotI
          · exact hNB.timers_wake_eq j r' hs0 }
  · exact
      { owed_conn_replies := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hDue.owed_conn_replies j r inc ha0
          · exact hDue.owed_conn_replies j r' inc ha0
        active_open_syn_due := fun j r' inc ha hss hnx => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'
            exact (hDue.active_open_syn_due j r inc ha0 hss hnx).imp id
              (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
          · exact (hDue.active_open_syn_due j r' inc ha0 hss hnx).imp id
              (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
          have h0 : r'.state ≠ .Closed ∧ r'.state ≠ .Listen ∧ r'.state ≠ .SynSent ∧
              ((r'.ack_owed = true ∧ r'.owes = true) ∨
               (r'.ack_owed = true ∧ (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
                 (AckDeferredBelow l (slotRecordId j r') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
               (r'.timers.ack ≠ seq.FAR ∧ r'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
            · subst hji; subst hr'; exact hDue.ack_deadline_armed j r inc idx rx ha0 hrx hna hno
            · exact hDue.ack_deadline_armed j r' inc idx rx ha0 hrx hna hno
          obtain ⟨h1, h2, h3, h4⟩ := h0
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub)
              (fun hle => Nat.le_trans hle hnow)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          have h0 : r'.send.una.val < r'.send.max.val ∧
              (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
                RtoProgressClock r' s.clock) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
            · subst hji; subst hr'; exact hDue.unacked_rto_armed j r inc t0 ha0 ht0
            · exact hDue.unacked_rto_armed j r' inc t0 ha0 ht0
          refine ⟨h0.1, ?_⟩
          rcases h0.2 with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hnow))
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'
            obtain ⟨h1, h2⟩ := hDue.zwp_armed j r inc b ha0 hpw hbuf
            refine ⟨fun he => ?_, fun he => ?_⟩
            · rcases h1 he with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnow)))
            · rcases h2 he with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (d3.clock_mono hnow))
          · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' inc b ha0 hpw hbuf
            refine ⟨fun he => ?_, fun he => ?_⟩
            · rcases h1 he with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnow)))
            · rcases h2 he with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (d3.clock_mono hnow))
        fin_queued_ready := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'; exact hDue.fin_queued_ready j r inc ha0
          · exact hDue.fin_queued_ready j r' inc ha0
        fin_queued_progress := fun j r' inc ha hf => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'
            rcases hDue.fin_queued_progress j r inc ha0 hf with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnow _))))
          · rcases hDue.fin_queued_progress j r' inc ha0 hf with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnow _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨_, ha0⟩
          · subst hji; subst hr'
            rcases hDue.unsent_progress j r inc ha0 hft hne hbuf huna with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnow _)))
          · rcases hDue.unsent_progress j r' inc ha0 hft hne hbuf huna with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnow _)))
        pending_reset_tracked := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
          · subst hji; subst hr'; exact hDue.pending_reset_tracked j r hslotI
          · exact hDue.pending_reset_tracked j r' hs0
        pending_report_pullable := fun _ _ _ ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-- **Field 4 (`pull_core_plus`)**: `Takes.pull` over `TcpTopInvPlus`. -/
private theorem pull_core_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key s l cs) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ p s' es, m.pull s now = ok (p, s') ∧
      TcpTopInvPlus mem laws config key s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      RowsWitnessAt mem laws config key s' (l ++ es) cs ∧ PullRowsFrame mem s s' := by
  dsimp only
  have hspec := TcpLayerTopClosePull.takes_pull_spec mem s now
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    refine ⟨.Nothing, s, [], hspec, ?_, ?_, (fun hrec => by simpa using hrec), ?_,
      pullRowsFrame_of_same (fun _ _ slot => slot)⟩
    · simpa [pulled] using H
    · intro e he; cases he
    · simpa using witness
  · obtain ⟨count, hcount, -⟩ := witness.2.1.1.count_ok
    let now1 : U64 := if s.clock.val < now.val then now else s.clock
    have hnow1Val : now1.val = max s.clock.val now.val := by
      dsimp only [now1]; split <;> omega
    have hnow1Clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hnow1Val, H.clock_inv.clock_eq]
      change max ((tcpHostForm config.receive_bytes key).latest l) now.val =
        max now.val ((tcpHostForm config.receive_bytes key).latest l)
      omega
    have hnowLe : s.clock.val ≤ now1.val := by omega
    have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ now1.val := by
      rw [← H.clock_inv.clock_eq]; exact hnowLe
    have hs1 : (if s.clock.val < now.val then { s with clock := now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split <;> rfl
    rw [hs1] at hspec
    have hif : (if s.reports_owed = true then Tcp.pull_report mem { s with clock := now1 }
        else ok (.Nothing, s)) = Tcp.pull_report mem { s with clock := now1 } := by
      rw [hro]; rfl
    rw [hif] at hspec
    obtain ⟨p, t', b', hpr, hout⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · let tEv := (tcpHostForm config.receive_bytes key).clock l now
      have hRel' := TcpLayerTopClosePullStep.rel_pull_nothing H.toRel hnowLe hcount hsk
        tEv hnow1Clk.symm (Nat.le_max_right _ _)
      have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
        TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      have hneu : TcpLayerTopCloseLog.Neutral (.clockTick tEv) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      have hlatle : (tcpHostForm config.receive_bytes key).latest l ≤
          (tcpHostForm config.receive_bytes key).latest (l ++ [.clockTick tEv]) := by
        rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
      have witness' : RowsWitnessAt mem laws config key
          { s with clock := now1, rows := t', reports_owed := false }
          (l ++ [.clockTick tEv]) cs :=
        rowsWitnessAt_of_same_rows_same_hostLog witness hsk.1
          (slotSome_iff_of_rows hsk.1 hrowEq)
          (by rw [toHostLog_append]; simp [toHostLog]) hnowLe
          (fun _ _ hx => List.mem_append_left _ hx)
          (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
            (fun _ _ h0 => nomatch h0) hlatle)
      refine ⟨.Nothing, { s with clock := now1, rows := t', reports_owed := false },
        [.clockTick tEv], hspec, by simpa [pulled] using plus_of_rowsWitness hRel' witness',
        ?_, ?_, witness', pullRowsFrame_of_same (fun i row => (slotSome_iff_of_rows hsk.1 hrowEq i row).mp)⟩
      · intro e he t' ht'; rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl (Nat.le_max_right _ _)
    · let rr : fictionet_interface_streams.tcp.TcpRowReport :=
        { «name» := { row := i, generation := r0.generation }, report := tr' }
      obtain ⟨prs, prs', hprs, hndSlot, hrem, rel', witness', frame⟩ :=
        rowsWitnessAt_of_pull_up H.toRel witness hnowLe hsk hrow hpend htake hct hrows' htr hro
          ((tcpHostForm config.receive_bytes key).clock l now) hnow1Clk.symm (Nat.le_max_right _ _)
      refine ⟨.Up (.Report rr), { s with clock := now1, rows := t', reports_owed := s.reports_owed },
        [.pullReport ((tcpHostForm config.receive_bytes key).clock l now)
          (tcpNameId rr.name) (tcpReportOf rr.report)],
        ?_, plus_of_rowsWitness rel' witness', ?_, ?_, witness', frame⟩
      · simpa [hro] using hspec
      · intro e he t' ht'; rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact TcpLayerTopCloseReports.onTime_pullReport config.receive_bytes key hprs hndSlot hrem
          (Nat.le_max_right _ _)

theorem pull_core_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ p s' es, m.pull s now = ok (p, s') ∧
      TcpTopInvPlus mem laws config key s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨_, witness⟩ := H.witness
  obtain ⟨p, s', es, run, rel, atTime, onTime, _, _⟩ := pull_core_plus_at now H witness
  exact ⟨p, s', es, run, rel, atTime, onTime⟩

/-- **Field 4 (`pull_step_plus`)**: exact `TcpTopInvPlus` twin of
`TcpLayerTopClosePullStep.pull_step`, including the `Takes.refused` branch. -/
theorem pull_step_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key s l cs) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      RowsWitnessAt mem laws config key s' (l ++ es) cs ∧ PullRowsFrame mem s s' ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
        RowsWitnessAt mem laws config key s'' (l ++ es ++ es') cs ∧ s'' = s' := by
  obtain ⟨p, s', es, hpull, hPlus', hAt, hOT, witness', frame⟩ := pull_core_plus_at now H witness
  refine ⟨p, s', es, hpull, hPlus', hAt, hOT, witness', frame, ?_⟩
  intro x hp why _
  subst hp
  let t' := (tcpHostForm config.receive_bytes key).clock (l ++ es) now
  have hlt : (tcpHostForm config.receive_bytes key).latest (l ++ es) ≤ t' := Nat.le_max_right _ _
  have hneu : TcpLayerTopCloseLog.Neutral (.upperRefusal t') :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hnow_le : now.val ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es) := by
    have hes_ne : es ≠ [] := by
      intro hnil
      have hku := hPlus'.kept.up
      have hku0 := H.kept.up
      rw [hnil, List.append_nil] at hku
      have hlen1 := hku.length_eq
      have hlen0 := hku0.length_eq
      simp [pulled, ups, List.filterMap_append, Ev.asUp] at hlen0 hlen1
      omega
    cases hes : es with
    | nil => exact absurd hes hes_ne
    | cons e0 rest =>
      have hmem : e0 ∈ es := by rw [hes]; exact List.mem_cons_self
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
      have ht0eq : t0 = (tcpHostForm config.receive_bytes key).clock l now := hAt e0 hmem t0 ht0
      have hle0 := TcpLayerTopCloseLog.time_le_latest config.receive_bytes key (l ++ es) e0
        (List.mem_append_right _ hmem) t0 ht0
      rw [ht0eq] at hle0
      rw [← hes]
      exact Nat.le_trans (Nat.le_max_left now.val _) hle0
  have ht'_eq : t' = (tcpHostForm config.receive_bytes key).latest (l ++ es) := by
    dsimp only [t', Machines.Rfc.clock]; omega
  have hclk_eq : s'.clock.val =
      (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [.upperRefusal t']) := by
    rw [show l ++ es ++ [.upperRefusal t'] = (l ++ es) ++ [.upperRefusal t'] from rfl,
      TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    change s'.clock.val = max ((tcpHostForm config.receive_bytes key).latest (l ++ es)) t'
    rw [hPlus'.clock_inv.clock_eq, ht'_eq, Nat.max_self]
  have hk' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      (l ++ es ++ [.upperRefusal t']) (h ++ [.up (.record x), .above (.refusal why)]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hPlus'.kept
    have hal' := TcpLayerTopCloseLog.allowed_neutral config.receive_bytes key hneu rfl hlt hal
    refine ⟨hal', ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append, tookBelow_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, pulled]
    · rw [List.flatMap_append, hab, tookAbove_append, tookAbove_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, tcpReading, pulled]
    · have hups : ups (h ++ [.up (.record x), .above (.refusal why)]) = ups (h ++ pulled (.Up x)) := by
        simp [ups, pulled, List.filterMap_append, Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es ++ [.upperRefusal t']) =
          (tcpHostForm config.receive_bytes key).madeUp (l ++ es) := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [tcpHostForm, HostCalls.form, CallsEv.up]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.up (.record x), .above (.refusal why)]) = downs (h ++ pulled (.Up x)) := by
        simp [downs, pulled, List.filterMap_append, List.filterMap_cons, Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es ++ [.upperRefusal t']) =
          (tcpHostForm config.receive_bytes key).madeDown (l ++ es) := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [tcpHostForm, HostCalls.form, CallsEv.down]
      rw [hdowns, hmade]; exact hd
  have hlatle : (tcpHostForm config.receive_bytes key).latest (l ++ es) ≤
      (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [.upperRefusal t']) := by
    have h := TcpLayerTopCloseLog.latest_append config.receive_bytes key (l ++ es) [.upperRefusal t']
    omega
  have hhh := TcpLayerTopCloseLog.toHostLog_neutral hneu (l ++ es) []
  have hho := TcpLayerTopCloseLog.owedState_neutral hneu (l ++ es) []
  have hhp := TcpLayerTopCloseLog.pendingReports_neutral hneu (l ++ es) []
  simp only [List.append_nil] at hhh hho hhp
  have hstep_refl : TcpLayerTopCloseFrame.Step mem s' s' :=
    { key := rfl, owed := rfl, owed_len := rfl, owed_start := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl, reports_owed := rfl, advice_owed := rfl,
      clock_le := Nat.le_refl _, count := rfl,
      back := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
        hPlus'.clock_inv.row_now_le j r (by
          obtain ⟨_, -, hrows, -, -⟩ := hPlus'.witness
          obtain ⟨n, hn, -⟩ := hrows.1.count_ok
          refine ⟨n, hn, ?_, hr⟩
          by_contra hlt0
          have h0 := laws.rows.2.2.1 s'.rows n j hn (Nat.le_of_not_lt hlt0)
          rw [hr] at h0; cases ok_inj h0)⟩,
      fwd := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
        hPlus'.clock_inv.row_now_le j r (by
          obtain ⟨_, -, hrows, -, -⟩ := hPlus'.witness
          obtain ⟨n, hn, -⟩ := hrows.1.count_ok
          refine ⟨n, hn, ?_, hr⟩
          by_contra hlt0
          have h0 := laws.rows.2.2.1 s'.rows n j hn (Nat.le_of_not_lt hlt0)
          rw [hr] at h0; cases ok_inj h0)⟩ }
  have hRel'' : TcpTopRel mem laws config key s' (l ++ es ++ [.upperRefusal t'])
      (h ++ [.up (.record x), .above (.refusal why)]) := by
    have hf := TcpLayerTopCloseFrame.frame laws config hPlus'.toRel hstep_refl
      ⟨hhh, hho, hhp, fun _ _ hx => List.mem_append_left _ hx, hk'.allowed.2.2.2.1,
        fun hrec => TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
          (fun _ _ h0 => nomatch h0) hlatle hrec⟩
      hclk_eq (by simpa [pulled, List.append_assoc] using hk')
    simpa [pulled, List.append_assoc] using hf
  have witness'' := rowsWitnessAt_of_same_rows_same_hostLog witness' rfl (fun _ _ => Iff.rfl)
    hhh (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx)
    (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ impossible => nomatch impossible) hlatle)
  refine ⟨s', [.upperRefusal t'], rfl, plus_of_rowsWitness hRel'' witness'', ?_, ?_, witness'', rfl⟩
  · intro e he t0 ht0; rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl hlt

theorem pull_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨_, witness⟩ := H.witness
  obtain ⟨p, s', es, run, rel, atTime, onTime, _, _, refused⟩ := pull_step_plus_at now H witness
  refine ⟨p, s', es, run, rel, atTime, onTime, fun x up why admissible => ?_⟩
  obtain ⟨s'', es', refusal, rel', atRefusal, onRefusal, _, _⟩ := refused x up why admissible
  exact ⟨s'', es', refusal, rel', atRefusal, onRefusal⟩

/-- Same-host-log lift for `Takes.pull` given any host-log-neutral suffix `es`. -/
theorem pull_of_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {p}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hpull : (tcpTakes mem).pull s now = ok (p, s'))
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h')
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    TcpTopInvPlus mem laws config key s' (l ++ es) h' := by
  have hspec : (tcpTakes mem).pull s now = _ := TcpLayerTopClosePull.takes_pull_spec mem s now
  rw [hpull] at hspec
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    obtain ⟨rfl, hs_eq⟩ := Prod.mk.inj (ok_inj hspec)
    subst hs_eq
    exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel' rfl (fun _ _ => Iff.rfl)
      hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack
  · obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
    obtain ⟨count, hcount, -⟩ := hRows.count_ok
    let now1 : U64 := if s.clock.val < now.val then now else s.clock
    have hnowLe : s.clock.val ≤ now1.val := by dsimp only [now1]; split <;> omega
    have hs1 : (if s.clock.val < now.val then { s with reports_owed := true, clock := now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split
      · cases s; simp at hro; subst hro; rfl
      · rfl
    rw [hro] at hspec
    simp only [↓reduceIte] at hspec
    have hspec' : ok (p, s') = Tcp.pull_report mem { s with clock := now1 } := by
      simpa [hs1] using hspec
    obtain ⟨p0, t', b', hpr, hout⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec'
    obtain ⟨rfl, hs_eq⟩ := Prod.mk.inj (ok_inj hspec')
    subst hs_eq
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
        TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel' hsk.1
        (slotSome_iff_of_rows hsk.1 hrowEq) hsame hnowLe
        (fun _ _ hx => List.mem_append_left _ hx) hrecBack
    · have hslotI : SlotSome mem s i r0 := TcpLayerTopCloseStale.slot_of_row H.toRel hrow
      obtain ⟨hen, hlist, -, -⟩ := TcpLayerTopCloseReports.take_report_pending
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        r0 rep rs tr' hpend htake htr
      have hcl_keep : r0.state ≠ .Closed → rs.close = conn.CloseReport.None :=
        fun live => pull_keeps_close_report_none r0 rs (hRows.live_no_close_report i r0 hslotI live) hlist
      have hsk_rows := TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      have hcountEq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hct.trans hsk.1
      have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          if j = i then ok (some { r0 with reports := rs })
          else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        intro j; rw [hrows' j]; split
        · rfl
        · exact hsk_rows j
      let s1' : Tcp M Bf Rn Rw Ow :=
        { s with rows := t', clock := now1 }
      have hslotBack : ∀ j r', SlotSome mem s1' j r' →
          (j = i ∧ r' = { r0 with reports := rs }) ∨ (j ≠ i ∧ SlotSome mem s j r') := by
        intro j r' ⟨n, hn, hj, hr'⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n at hn
        rw [hcountEq] at hn
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
        rw [hrowEq j] at hr'
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte] at hr'
          exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
        · simp only [hji, ↓reduceIte] at hr'
          exact Or.inr ⟨hji, n, hn, hj, hr'⟩
      have hslotFwd : ∀ j r1, SlotSome mem s j r1 →
          SlotSome mem s1' j (if j = i then { r0 with reports := rs } else r1) := by
        intro j r1 ⟨n, hn, hj, hr1⟩
        refine ⟨n, hcountEq.trans hn, hj, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _
        rw [hrowEq j]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hr1]
      have hrmi_rep : ∀ (nm : Nat) (inc : Inc Msg),
          RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r0 inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm { r0 with reports := rs } inc :=
        fun _ _ hm => TcpLayerTopClosePullStep.rmi_reports hen hm hsame
      have hrmi_rep_back : ∀ (nm : Nat) (inc : Inc Msg),
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm { r0 with reports := rs } inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r0 inc := fun _ _ hm => by
        exact TcpLayerTopClosePullStep.rmi_reports (rs := r0.reports) (r := { r0 with reports := rs }) hen.symm hm hsame.symm
      have hactBack : ∀ j r' inc, ActiveRowInc mem laws s1' cs (l ++ es) j r' inc →
          (j = i ∧ r' = { r0 with reports := rs } ∧ ActiveRowInc mem laws s cs l i r0 inc) ∨
          (j ≠ i ∧ ActiveRowInc mem laws s cs l j r' inc) := by
        intro j r' inc ⟨hsl, hst, hlast, hm⟩
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hji, hsl0⟩
        · subst hji; subst hr'
          exact Or.inl ⟨rfl, rfl, hslotI, hst, hlast, hrmi_rep_back _ _ hm⟩
        · exact Or.inr ⟨hji, hsl0, hst, hlast, rmi_same_host_eq hsame.symm hm⟩
      have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ es) :=
        fun _ _ hx => List.mem_append_left _ hx
      have hRec' : RecordsInv laws s1' cs := by
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨_, hsl0⟩
        · subst hji; subst hr'
          exact lastRecords_with_owes_cold_reports r0.owes r0.cold_mask rs (hRec j r0 hslotI)
        · exact hRec j r' hsl0
      have hRel'' : TcpTopRel mem laws config key s1' (l ++ es) h' := hRel'
      refine ⟨hRel''.kept, hRel''.clock_inv, hRel''.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
        hRel''.no_wire_close, hRel''.open_first⟩
      · rw [hsame]; exact hR
      · refine
          { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcountEq.trans hn, hle⟩
            gen_mono := fun j r' g hs hnm => by
              rw [hsame] at hnm
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.gen_mono j r0 g hslotI hnm
              · exact hRows.gen_mono j r' g hs0 hnm
            cold_mask_sound := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.cold_mask_sound j r0 hslotI
              · exact hRows.cold_mask_sound j r' hs0
            live_no_reset := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.live_no_reset j r0 hslotI
              · exact hRows.live_no_reset j r' hs0
            live_no_close_report := fun j r' hs hst => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hcl_keep hst
              · exact hRows.live_no_close_report j r' hs0 hst
            est_fin_none := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.est_fin_none j r0 hslotI
              · exact hRows.est_fin_none j r' hs0
            est_recv_fin := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.est_recv_fin j r0 hslotI
              · exact hRows.est_recv_fin j r' hs0
            rx_shift_eq := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.rx_shift_eq j r0 hslotI
              · exact hRows.rx_shift_eq j r' hs0
            retrans_limits_wf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.retrans_limits_wf j r0 hslotI
              · exact hRows.retrans_limits_wf j r' hs0
            syn_una_iss_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.syn_una_iss_sync j r0 hslotI
              · exact hRows.syn_una_iss_sync j r' hs0
            ts_offset_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.ts_offset_sync j r0 hslotI
              · exact hRows.ts_offset_sync j r' hs0
            receive_shift_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.receive_shift_sync j r0 hslotI
              · exact hRows.receive_shift_sync j r' hs0
            pre_sync_clean := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.pre_sync_clean j r0 hslotI
              · exact hRows.pre_sync_clean j r' hs0
            send_max_le_buf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.send_max_le_buf j r0 hslotI
              · exact hRows.send_max_le_buf j r' hs0
            reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
            listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
            all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
            slot_wf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'
                exact TcpLayerTopClosePullStep.slotWf_reports hen (hRows.slot_wf j r0 hslotI) hsame
              · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r' hs0) hsame (Nat.le_refl _)
            closed_inc_ended := fun nm hnm inc hinc hno => by
              rw [hsame] at hnm
              obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r1, hs0, hst, hid, hm⟩ => by
                by_cases hji : j = i
                · subst hji
                  have hr1 := slotSome_row hs0
                  rw [hrow] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
                  have hsl' := hslotFwd j r0 hs0; simp only [↓reduceIte] at hsl'
                  exact hno ⟨j, { r0 with reports := rs }, hsl', hst, hid, hrmi_rep _ _ hm⟩
                · have hsl' := hslotFwd j r1 hs0; simp only [hji, ↓reduceIte] at hsl'
                  exact hno ⟨j, r1, hsl', hst, hid, rmi_same_host_eq hsame hm⟩)
              exact ⟨he1, he2, fun hrec' =>
                let ⟨ha, hf⟩ := he3 (hrecBack hrec')
                ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
            unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
              rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
                rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
              · exact absurd rfl hne
              · exact hRows.unique_tcb j1 j2 r0 r2 hne hslotI h2
              · exact hRows.unique_tcb j1 j2 r1 r0 hne h1 hslotI
              · exact hRows.unique_tcb j1 j2 r1 r2 hne h1 h2
            unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
              rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
                rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
              · exact absurd rfl hne
              · exact hRows.unique_listen j1 j2 r0 r2 hne hslotI h2
              · exact hRows.unique_listen j1 j2 r1 r0 hne h1 hslotI
              · exact hRows.unique_listen j1 j2 r1 r2 hne h1 h2
            reopen_saved_sync := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hRows.reopen_saved_sync j r0 inc ha0
              · exact hRows.reopen_saved_sync j r' inc ha0 }
      · exact
          { rto_floor := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.rto_floor j r0 inc ha0
              · exact hNB.rto_floor j r' inc ha0
            persist_floor := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.persist_floor j r0 inc ha0
              · exact hNB.persist_floor j r' inc ha0
            persist_at_una := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact (hNB.persist_at_una j r0 inc ha0).clock_mono hnowLe
              · exact (hNB.persist_at_una j r' inc ha0).clock_mono hnowLe
            time_wait_exact := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.time_wait_exact j r0 inc ha0
              · exact hNB.time_wait_exact j r' inc ha0
            time_wait_only := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.time_wait_only j r0 hslotI
              · exact hNB.time_wait_only j r' hs0
            user_timeout_valid := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.user_timeout_valid j r0 hslotI
              · exact hNB.user_timeout_valid j r' hs0
            idle_positive_and_eligible := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.idle_positive_and_eligible j r0 hslotI
              · exact hNB.idle_positive_and_eligible j r' hs0
            idle_deadlines_exact := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.idle_deadlines_exact j r0 hslotI
              · exact hNB.idle_deadlines_exact j r' hs0
            rtt_min_floor := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.rtt_min_floor j r0 hslotI
              · exact hNB.rtt_min_floor j r' hs0
            timers_wake_eq := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.timers_wake_eq j r0 hslotI
              · exact hNB.timers_wake_eq j r' hs0 }
      · exact
          { owed_conn_replies := fun j r' inc ha hne => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hDue.owed_conn_replies j r0 inc ha0 hne
              · exact hDue.owed_conn_replies j r' inc ha0 hne
            active_open_syn_due := fun j r' inc ha hst hnx => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact (hDue.active_open_syn_due j r0 inc ha0 hst hnx).imp id
                  (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnowLe _))⟩)
              · exact (hDue.active_open_syn_due j r' inc ha0 hst hnx).imp id
                  (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnowLe _))⟩)
            ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j r0 inc idx rx ha0 hrx hna hno
                refine ⟨h1, h2, h3, ?_⟩
                rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hnowLe)⟩)
                · exact Or.inr (Or.inr d3)
              · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j r' inc idx rx ha0 hrx hna hno
                refine ⟨h1, h2, h3, ?_⟩
                rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hnowLe)⟩)
                · exact Or.inr (Or.inr d3)
            unacked_rto_armed := fun j r' inc t0 ha ht0 => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r0 inc t0 ha0 ht0
                refine ⟨h1, ?_⟩
                rcases h2 with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
              · obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r' inc t0 ha0 ht0
                refine ⟨h1, ?_⟩
                rcases h2 with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
            zwp_armed := fun j r' inc b ha hpw hbuf => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 inc b ha0 hpw hbuf
                refine ⟨fun he => ?_, fun he => ?_⟩
                · rcases h1 he with d1 | d2 | d3 | d4
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (Or.inl d3))
                  · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnowLe)))
                · rcases h2 he with d1 | d2 | d3
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
              · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' inc b ha0 hpw hbuf
                refine ⟨fun he => ?_, fun he => ?_⟩
                · rcases h1 he with d1 | d2 | d3 | d4
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (Or.inl d3))
                  · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnowLe)))
                · rcases h2 he with d1 | d2 | d3
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
            fin_queued_ready := fun j r' inc ha h1 h2 h3 => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hDue.fin_queued_ready j r0 inc ha0 h1 h2 h3
              · exact hDue.fin_queued_ready j r' inc ha0 h1 h2 h3
            fin_queued_progress := fun j r' inc ha hf => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · rcases hDue.fin_queued_progress j r0 inc ha0 hf with d1 | d2 | d3 | d4
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Or.inl d3))
                · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnowLe _))))
              · rcases hDue.fin_queued_progress j r' inc ha0 hf with d1 | d2 | d3 | d4
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Or.inl d3))
                · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnowLe _))))
            unsent_progress := fun j r' inc ha hft hne hbuf huna => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · rcases hDue.unsent_progress j r0 inc ha0 hft hne hbuf huna with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnowLe _)))
              · rcases hDue.unsent_progress j r' inc ha0 hft hne hbuf huna with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnowLe _)))
            pending_reset_tracked := fun j r' hs hne => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hDue.pending_reset_tracked j r0 hslotI hne
              · exact hDue.pending_reset_tracked j r' hs0 hne
            pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

end Pull

/-! ## Section 4: `deferred` (including `.lowerDeferred` first-handoff arming) -/

section Deferred

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem deferred_mask_bits_or_owed_local (m : U8)
    (h : (m &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))) = 0#u8) :
    ((m ||| DEFERRED_OWED) &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))) = 0#u8 := by
  have h1 : DEFERRED_ROWS.bv = 1#8 := by simp [DEFERRED_ROWS]
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED]
  have hbv : m.bv &&& ~~~(1#8 ||| 2#8) = 0#8 := by
    have := congrArg UScalar.bv h
    simpa [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, h1, h2] using this
  have hres : (m.bv ||| 2#8) &&& ~~~(1#8 ||| 2#8) = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbi := congrArg (fun x : BitVec 8 => x.getLsbD i) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hbi ⊢
    cases h1 : (1#8 : BitVec 8).getLsbD i <;> cases h2 : (2#8 : BitVec 8).getLsbD i <;>
      simp only [h1, h2, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true] at hbi ⊢
    exact hbi
  apply UScalar.eq_of_val_eq
  change (((m ||| DEFERRED_OWED) &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))).bv).toNat = (0#8).toNat
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, DEFERRED_ROWS, DEFERRED_OWED]
  exact congrArg BitVec.toNat hres

private theorem or_deferred_owed_ne_zero_local (m : U8) : (m ||| DEFERRED_OWED) ≠ 0#u8 := by
  intro h
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED]
  have := congrArg UScalar.bv h
  simp [UScalar.bv_or, h2] at this

private theorem or_deferred_owed_and_rows_ne_of_local (m : U8)
    (h : (m &&& DEFERRED_ROWS) ≠ 0#u8) :
    ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  apply h
  have h1 : DEFERRED_ROWS.bv = 1#8 := by simp [DEFERRED_ROWS]
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED]
  have hbv : (m.bv ||| 2#8) &&& 1#8 = 0#8 := by
    have := congrArg UScalar.bv h0
    simpa [UScalar.bv_and, UScalar.bv_or, h1, h2] using this
  have hres : m.bv &&& 1#8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hbi := congrArg (fun x : BitVec 8 => x.getLsbD i) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
    cases hm : m.bv.getLsbD i <;> cases h1 : (1#8 : BitVec 8).getLsbD i <;>
      simp only [hm, h1, Bool.false_and, Bool.and_false, Bool.true_and, Bool.true_or] at hbi ⊢
    exact hbi
  apply UScalar.eq_of_val_eq
  change ((m &&& DEFERRED_ROWS).bv).toNat = (0#8).toNat
  simp only [UScalar.bv_and, DEFERRED_ROWS]
  exact congrArg BitVec.toNat hres

private theorem cold_mask_sound_deferRow {Bf Rn : Type} {r : conn.Conn Bf Rn}
    (h : ColdMaskSound r) : ColdMaskSound (TcpLayerTopTimersChosen.deferRow r) := by
  have hd : conn.COLD_DEFERRED.bv = 4#8 := by simp [conn.COLD_DEFERRED]
  have ht0 : conn.COLD_TX.bv = 1#8 := by simp [conn.COLD_TX]
  have hr0 : conn.COLD_RX.bv = 2#8 := by simp [conn.COLD_RX]
  have htx : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX) =
      (r.cold_mask &&& conn.COLD_TX) := by
    apply UScalar.eq_of_val_eq
    change (((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv).toNat =
      ((r.cold_mask &&& conn.COLD_TX).bv).toNat
    simp only [UScalar.bv_and, UScalar.bv_or, hd, ht0]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h41 : ((4#8 : BitVec 8).getLsbD i && (1#8 : BitVec 8).getLsbD i) = false := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    cases h4 : (4#8 : BitVec 8).getLsbD i <;> cases h1 : (1#8 : BitVec 8).getLsbD i <;>
      simp only [h4, h1, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true] at h41 ⊢
    cases h41
  have hrx : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX) =
      (r.cold_mask &&& conn.COLD_RX) := by
    apply UScalar.eq_of_val_eq
    change (((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv).toNat =
      ((r.cold_mask &&& conn.COLD_RX).bv).toNat
    simp only [UScalar.bv_and, UScalar.bv_or, hd, hr0]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h42 : ((4#8 : BitVec 8).getLsbD i && (2#8 : BitVec 8).getLsbD i) = false := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    cases h4 : (4#8 : BitVec 8).getLsbD i <;> cases h2 : (2#8 : BitVec 8).getLsbD i <;>
      simp only [h4, h2, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true] at h42 ⊢
    cases h42
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [← UScalar.val_and, htx, UScalar.val_and]; exact h.1 ht
  · change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [← UScalar.val_and, hrx, UScalar.val_and]; exact h.2 hr

private theorem deferRow_deferred_bit {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    ((TcpLayerTopTimersChosen.deferRow r).cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0
  rw [← UScalar.val_and]
  intro h0
  have hd : conn.COLD_DEFERRED.bv = 4#8 := by simp [conn.COLD_DEFERRED]
  have hbv : (r.cold_mask.bv ||| 4#8) &&& 4#8 = 0#8 := by
    have : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED) = 0#u8 :=
      UScalar.eq_of_val_eq h0
    have := congrArg UScalar.bv this
    simpa [UScalar.bv_and, UScalar.bv_or, hd] using this
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD 2) hbv
  simp at hbit

/-- `Layer.deferred` when `s.prepared = Prepared.Nothing`. -/
theorem deferred_nothing_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) (hp : s.prepared = .Nothing) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨hRel1, hAt, hOn⟩ := TcpLayerTopTimersReset.step_clock_rel (mem := mem) (laws := laws)
    (config := config) (key := key) now H.toRel
  let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  let s1 := TcpLayerTopTimersChosen.stepped s now
  have hdef : (tcpTakes mem).LayerInst.deferred s now = ok s1 := by
    show Tcp.deferred_chosen mem s now = ok s1
    unfold Tcp.deferred_chosen
    rw [TcpLayerTopTimersChosen.step_clock_eq mem s now]
    have hp1 : (TcpLayerTopTimersChosen.stepped s now).prepared = .Nothing := by
      unfold TcpLayerTopTimersChosen.stepped; split <;> exact hp
    simp [hp1, s1]
  have hs1_rows : s1.rows = s.rows := by unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hclk : s.clock.val ≤ s1.clock.val := by
    rw [TcpLayerTopTimersChosen.stepped_clock, TcpLayerTopTimersChosen.effNow_val]
    exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ es) = toHostLog l := by
    dsimp only [es]; split <;> simp [toHostLog_append, toHostLog]
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    dsimp only [es]; split
    · have hneu : TcpLayerTopCloseLog.Neutral (.clockTick now.val) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      exact TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
        (fun _ _ h0 => nomatch h0) (by rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _)
    · intro hr; simpa using hr
  refine ⟨s1, es, hdef, ?_, hAt, hOn⟩
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel1 (by rw [hs1_rows])
    (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
    hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- `Layer.deferred` when `s.prepared = Prepared.Reset`. -/
theorem deferred_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = .Reset) (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = TcpLayerTopTimersChosen.effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨hRel1, hAt, hOn⟩ := TcpLayerTopTimersReset.step_clock_rel (mem := mem) (laws := laws)
    (config := config) (key := key) now H.toRel
  let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  let s1 := TcpLayerTopTimersChosen.stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := .Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := TcpLayerTopTimersChosen.effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_clk : s1.clock = TcpLayerTopTimersChosen.effNow s now :=
    TcpLayerTopTimersChosen.stepped_clock s now
  have hclk : s.clock.val ≤ s1.clock.val := by
    rw [hs1_clk, TcpLayerTopTimersChosen.effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ es) = toHostLog l := by
    dsimp only [es]; split <;> simp [toHostLog_append, toHostLog]
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    dsimp only [es]; split
    · have hneu : TcpLayerTopCloseLog.Neutral (.clockTick now.val) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      exact TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
        (fun _ _ h0 => nomatch h0) (by rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _)
    · intro hr; simpa using hr
  have hRel'' : TcpTopRel mem laws config key s'' (l ++ es) h := by
    obtain ⟨cs1, hR1, hRows1, hnb1, hdue1⟩ := hRel1.witness
    have hci1 := hRel1.clock_inv
    have hq1 := hRel1.host_queue
    refine ⟨hRel1.kept,
      { key_eq := hci1.key_eq, non_decreasing := hci1.non_decreasing, clock_eq := hci1.clock_eq,
        host_time_le := hci1.host_time_le, owed_cap_pos := hci1.owed_cap_pos,
        owed_cap_ok := hci1.owed_cap_ok, owed_len_le := hci1.owed_len_le,
        owed_start_lt := hci1.owed_start_lt, turn_bound := hci1.turn_bound,
        deferred_clock := fun _ => by change (TcpLayerTopTimersChosen.effNow s now).val ≤ s1.clock.val; rw [hs1_clk],
        row_now_le := hci1.row_now_le
        row_ecn_hold_clock := hci1.row_ecn_hold_clock },
      { owed_match := hq1.owed_match,
        deferred_rows_sync := fun hex => by
          have h1 := hq1.deferred_rows_sync hex
          rw [hs1_dm] at h1
          exact or_deferred_owed_and_rows_ne_of_local s.deferred_mask h1,
        deferred_row_logged := fun i row hs hst hbit => by
          have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
          rw [hs1_dm] at h1
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq1.deferred_row_logged i row hs hst hbit
          rw [hs1_da, hdef_at hdm_ne] at hlog
          exact hlog,
        deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos,
        deferred_mask_bits := deferred_mask_bits_or_owed_local s.deferred_mask
          (by rw [← hs1_dm]; exact hq1.deferred_mask_bits),
        deferred_at_far := fun h0 => absurd h0 (or_deferred_owed_ne_zero_local s.deferred_mask),
        reports_owed_sound := hq1.reports_owed_sound,
        advice_owed_sound := hq1.advice_owed_sound,
        pending_reports_match := hq1.pending_reports_match },
      ⟨cs1, hR1, { hRows1 with }, { hnb1 with }, { hdue1 with }⟩, hRel1.no_wire_close, hRel1.open_first⟩
  exact ⟨s'', es, hdef_eq,
    tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' (by rw [hs1_rows])
      (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
      hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack,
    hAt, hOn⟩

/-- `Layer.deferred` on `Prepared.Row at_` when `canArmDeferredFirst row s.built.plan = false`:
`arm_deferred_first` leaves `row` unchanged, so `deferRow row` only clears `owes`
and sets `COLD_DEFERRED`, keeping all `RowRecords` / `SavedEst` definitionally under
the same witness `cs`. -/
theorem deferred_row_unarmed_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = .Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (TcpLayerTopTimersChosen.effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = TcpLayerTopTimersChosen.effNow s now)
    (hunarmed : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = false) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      es = [.deferred (TcpLayerTopTimersChosen.effNow s now).val (slotRecordId at_ row)] ∧
      s''.clock = TcpLayerTopTimersChosen.effNow s now ∧
      SlotSome mem s'' at_ (TcpLayerTopTimersChosen.deferRow row) := by
  obtain ⟨s'', es, hdef, hRel'', hAt, hOn, hes_eq, hs''_clk, armed, harm, hslot''⟩ :=
    TcpLayerTopTimersReset.deferred_row_rel now at_ row H.toRel hp hslot hlive preparedClock hdef_at
  have harm_eq : armed = row := by
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec, hunarmed] at harm
    simp only [Bool.false_eq_true, ↓reduceIte] at harm
    exact (ok_inj harm).symm
  subst armed
  subst hes_eq
  refine ⟨s'', [.deferred (TcpLayerTopTimersChosen.effNow s now).val (slotRecordId at_ row)],
    hdef, ?_, hAt, hOn, rfl, hs''_clk, hslot''⟩
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨n, hn, hat_lt, hrow_at⟩ := hslot
  obtain ⟨t', turn', hdef0, hcnt', -, hread'⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s now at_ row row n hp hn hat_lt hrow_at harm
  change Tcp.deferred_chosen mem s now = ok s'' at hdef
  rw [hdef0] at hdef
  obtain rfl := ok_inj hdef
  let ev : CallsEv Msg := .deferred (TcpLayerTopTimersChosen.effNow s now).val (slotRecordId at_ row)
  let marked := TcpLayerTopTimersChosen.deferRow row
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hclk_le : s.clock.val ≤ (TcpLayerTopTimersChosen.effNow s now).val := by
    rw [TcpLayerTopTimersChosen.effNow_val]; exact Nat.le_max_right _ _
  have hclk_eq_s'' : (TcpLayerTopTimersChosen.stepped s now).clock =
      TcpLayerTopTimersChosen.effNow s now := TcpLayerTopTimersChosen.stepped_clock s now
  have hslotBack : ∀ j r', SlotSome mem
      { TcpLayerTopTimersChosen.stepped s now with
        rows := t', turn := turn', prepared := .Nothing,
        deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
        deferred_at := TcpLayerTopTimersChosen.effNow s now } j r' →
      (j = at_ ∧ r' = marked) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r' ⟨n', hn', hjlt, hr'⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
    rw [hcnt'] at hn'; obtain rfl := ok_inj hn'
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
    rw [hread' j] at hr'
    by_cases hj : j = at_
    · subst hj; simp only [↓reduceIte] at hr'
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
    · simp only [hj, ↓reduceIte] at hr'
      exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
  have hslotFwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem
        { TcpLayerTopTimersChosen.stepped s now with
          rows := t', turn := turn', prepared := .Nothing,
          deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
          deferred_at := TcpLayerTopTimersChosen.effNow s now }
        j (if j = at_ then marked else r0) := by
    intro j r0 ⟨n0, hn0, hjlt, hr0⟩
    rw [hn] at hn0; obtain rfl := ok_inj hn0
    by_cases hj : j = at_
    · subst hj; simp only [↓reduceIte]
      exact ⟨n, hcnt', hjlt, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _; rw [hread' j]; simp [marked]⟩
    · simp only [hj, ↓reduceIte]
      exact ⟨n, hcnt', hjlt, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _; rw [hread' j]; simp [hj, hr0]⟩
  have hactBack : ∀ j r' inc, ActiveRowInc mem laws
      { TcpLayerTopTimersChosen.stepped s now with
        rows := t', turn := turn', prepared := .Nothing,
        deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
        deferred_at := TcpLayerTopTimersChosen.effNow s now } cs (l ++ [ev]) j r' inc →
      (j = at_ ∧ r' = marked ∧ ActiveRowInc mem laws s cs l at_ row inc) ∨
      (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j r' inc) := by
    intro j r' inc ⟨hsl, hst, hlast, hm⟩
    rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId j row) row inc := by
        have := (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) (l ++ [ev])
          (slotRecordId j row) row false (row.incarnation.cold_mask ||| conn.COLD_DEFERRED) inc).mp hm
        exact this
      exact Or.inl ⟨rfl, rfl, ⟨n, hn, hat_lt, hrow_at⟩, hst, hlast, rmi_same_host_eq hsame.symm hm0⟩
    · exact Or.inr ⟨hji, hsl0, hst, hlast, rmi_same_host_eq hsame.symm hm⟩
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ [ev]) :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ [ev])
        ((tcpHostForm config.receive_bytes key).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    have hlat : (tcpHostForm config.receive_bytes key).latest l ≤ (TcpLayerTopTimersChosen.effNow s now).val := by
      rw [← H.clock_inv.clock_eq]; exact hclk_le
    exact TcpLayerTopTimersTickLogParts.recoverable_back_list [ev] l
      (fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩)
      (fun e he => by rw [List.mem_singleton] at he; subst he; rfl) hlat
  have hRec' : RecordsInv laws
      { TcpLayerTopTimersChosen.stepped s now with
        rows := t', turn := turn', prepared := .Nothing,
        deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
        deferred_at := TcpLayerTopTimersChosen.effNow s now } cs := by
    intro j r' hsl
    rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
    · exact lastRecords_with_owes_cold_reports false (row.cold_mask ||| conn.COLD_DEFERRED) row.reports
        (hRec j row ⟨n, hn, hat_lt, hrow_at⟩)
    · exact hRec j r' hsl0
  have hready_marked : RowReadyOrDeferred marked := Or.inr (deferRow_deferred_bit row)
  refine ⟨hRel''.kept, hRel''.clock_inv, hRel''.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
    hRel''.no_wire_close, hRel''.open_first⟩
  · rw [hsame]; exact hR
  · refine
      { count_ok := by
          obtain ⟨n0, hn0, hle⟩ := hRows.count_ok
          rw [hn] at hn0; obtain rfl := ok_inj hn0
          exact ⟨n, hcnt', hle⟩
        gen_mono := fun j r' g hs hnm => by
          rw [hsame] at hnm
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.gen_mono j row g ⟨n, hn, hat_lt, hrow_at⟩ hnm
          · exact hRows.gen_mono j r' g hs0 hnm
        cold_mask_sound := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact cold_mask_sound_deferRow (hRows.cold_mask_sound j row ⟨n, hn, hat_lt, hrow_at⟩)
          · exact hRows.cold_mask_sound j r' hs0
        live_no_reset := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.live_no_reset j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.live_no_reset j r' hs0
        live_no_close_report := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.live_no_close_report j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.live_no_close_report j r' hs0
        est_fin_none := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.est_fin_none j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.est_fin_none j r' hs0
        est_recv_fin := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.est_recv_fin j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.est_recv_fin j r' hs0
        rx_shift_eq := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.rx_shift_eq j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.rx_shift_eq j r' hs0
        retrans_limits_wf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.retrans_limits_wf j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.retrans_limits_wf j r' hs0
        syn_una_iss_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.syn_una_iss_sync j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.syn_una_iss_sync j r' hs0
        ts_offset_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.ts_offset_sync j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.ts_offset_sync j r' hs0
        receive_shift_sync := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.receive_shift_sync j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.receive_shift_sync j r' hs0
        pre_sync_clean := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.pre_sync_clean j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.pre_sync_clean j r' hs0
        send_max_le_buf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hRows.send_max_le_buf j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.send_max_le_buf j r' hs0
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · have hwf := TcpLayerTopCloseFrame.slotWf_now laws config
              (hRows.slot_wf j row ⟨n, hn, hat_lt, hrow_at⟩) hsame (Nat.le_refl _)
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              fun hcl => absurd hcl hlive,
              fun hli =>
                let ⟨hw, inc, hlast, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli
                ⟨hw, inc, hlast, (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws)
                  (l ++ [ev]) (slotRecordId j row) row false (row.incarnation.cold_mask ||| conn.COLD_DEFERRED) inc).mpr hm, hg⟩,
              fun hft =>
                let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                  a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hlast, hm, hg⟩ :=
                  hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
                ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                  a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hlast,
                  (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws)
                    (l ++ [ev]) (slotRecordId j row) row false (row.incarnation.cold_mask ||| conn.COLD_DEFERRED) inc).mpr hm, hg⟩⟩
          · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r' hs0) hsame (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hno => by
          rw [hsame] at hnm
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            by_cases hji : j = at_
            · subst hji
              have hr0 := slotSome_row hs0
              rw [hrow_at] at hr0; obtain rfl := Option.some.inj (ok_inj hr0)
              have hsl' := hslotFwd j row hs0; simp only [↓reduceIte] at hsl'
              have hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm marked inc :=
                (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) l nm row
                  false (row.incarnation.cold_mask ||| conn.COLD_DEFERRED) inc).mpr hm
              exact hno ⟨j, marked, hsl', hst, hid, rmi_same_host_eq hsame hm'⟩
            · have hsl' := hslotFwd j r0 hs0; simp only [hji, ↓reduceIte] at hsl'
              exact hno ⟨j, r0, hsl', hst, hid, rmi_same_host_eq hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
          rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
            rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
          · exact absurd rfl hne
          · exact hRows.unique_tcb j1 j2 row r2 hne ⟨n, hn, hat_lt, hrow_at⟩ h2
          · exact hRows.unique_tcb j1 j2 r1 row hne h1 ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.unique_tcb j1 j2 r1 r2 hne h1 h2
        unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
          rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
            rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
          · exact absurd rfl hne
          · exact hRows.unique_listen j1 j2 row r2 hne ⟨n, hn, hat_lt, hrow_at⟩ h2
          · exact hRows.unique_listen j1 j2 r1 row hne h1 ⟨n, hn, hat_lt, hrow_at⟩
          · exact hRows.unique_listen j1 j2 r1 r2 hne h1 h2
        reopen_saved_sync := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact hRows.reopen_saved_sync j row inc ha0
          · exact hRows.reopen_saved_sync j r' inc ha0 }
  · exact
      { rto_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact hNB.rto_floor j row inc ha0
          · exact hNB.rto_floor j r' inc ha0
        persist_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact hNB.persist_floor j row inc ha0
          · exact hNB.persist_floor j r' inc ha0
        persist_at_una := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact (hNB.persist_at_una j row inc ha0).clock_mono (by rw [hclk_eq_s'']; exact hclk_le)
          · exact (hNB.persist_at_una j r' inc ha0).clock_mono (by rw [hclk_eq_s'']; exact hclk_le)
        time_wait_exact := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact hNB.time_wait_exact j row inc ha0
          · exact hNB.time_wait_exact j r' inc ha0
        time_wait_only := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.time_wait_only j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.time_wait_only j r' hs0
        user_timeout_valid := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.user_timeout_valid j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.user_timeout_valid j r' hs0
        idle_positive_and_eligible := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.idle_positive_and_eligible j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.idle_positive_and_eligible j r' hs0
        idle_deadlines_exact := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.idle_deadlines_exact j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.idle_deadlines_exact j r' hs0
        rtt_min_floor := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.rtt_min_floor j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.rtt_min_floor j r' hs0
        timers_wake_eq := fun j r' hs => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hNB.timers_wake_eq j row ⟨n, hn, hat_lt, hrow_at⟩
          · exact hNB.timers_wake_eq j r' hs0 }
  · exact
      { owed_conn_replies := fun j r' inc ha hne => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact hready_marked
          · exact hDue.owed_conn_replies j r' inc ha0 hne
        active_open_syn_due := fun j r' inc ha hst hnx => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact Or.inl hready_marked
          · exact (hDue.active_open_syn_due j r' inc ha0 hst hnx).imp id
              (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hclk_eq_s'']; exact Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j row inc idx rx ha0 hrx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases h4 with ⟨ha1, _⟩ | ⟨ha1, _, d2c⟩ | d3
            · refine Or.inr (Or.inl ⟨ha1, deferRow_deferred_bit row, ?_⟩)
              by_cases hlt : (TcpLayerTopTimersChosen.effNow s now).val < rx.t + TcpProtoSpec.ackDelayMs
              · refine Or.inl ⟨(TcpLayerTopTimersChosen.effNow s now).val,
                  List.mem_append_right l (List.mem_singleton_self ev), ?_, hlt⟩
                have hmem_proto : TcpProtoSpec.Event.received rx ∈ inc.proto := List.mem_of_getElem? hrx
                obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 hmem_proto
                have hent_t : ent.time = rx.t := by
                  cases ent with
                  | received x _ => cases hent_eq; rfl
                  | wire ev0 => cases ev0 <;> cases hent_eq; rfl
                  | user _ c => cases c <;> cases hent_eq
                  | _ => cases hent_eq
                have hle_ent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR H.clock_inv.host_time_le
                  ha0.2.2.2.in_names inc (List.mem_of_getLast? ha0.2.2.1) ent hent_mem
                omega
              · exact Or.inr (by rw [hclk_eq_s'']; omega)
            · exact Or.inr (Or.inl ⟨ha1, deferRow_deferred_bit row,
                d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => by rw [hclk_eq_s'']; exact Nat.le_trans hle hclk_le)⟩)
            · exact Or.inr (Or.inr d3)
          · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j r' inc idx rx ha0 hrx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub)
                (fun hle => by rw [hclk_eq_s'']; exact Nat.le_trans hle hclk_le)⟩)
            · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact ⟨(hDue.unacked_rto_armed j row inc t0 ha0 ht0).1, Or.inl hready_marked⟩
          · obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r' inc t0 ha0 ht0
            refine ⟨h1, ?_⟩
            rcases h2 with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hclk_eq_s'']; exact d3.clock_mono hclk_le))
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · exact ⟨fun _ => Or.inl hready_marked, fun _ => Or.inl hready_marked⟩
          · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' inc b ha0 hpw hbuf
            refine ⟨fun he => ?_, fun he => ?_⟩
            · rcases h1 he with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (by rw [hclk_eq_s'']; exact d4.clock_mono hclk_le)))
            · rcases h2 he with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by rw [hclk_eq_s'']; exact d3.clock_mono hclk_le))
        fin_queued_ready := fun j r' inc ha h1 h2 h3 => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact hready_marked
          · exact hDue.fin_queued_ready j r' inc ha0 h1 h2 h3
        fin_queued_progress := fun j r' inc ha hf => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl hready_marked
          · rcases hDue.fin_queued_progress j r' inc ha0 hf with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by rw [hclk_eq_s'']; exact Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          rcases hactBack j r' inc ha with ⟨rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl hready_marked
          · rcases hDue.unsent_progress j r' inc ha0 hft hne hbuf huna with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hclk_eq_s'']; exact Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
        pending_reset_tracked := fun j r' hs hne => by
          rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact absurd (hRows.live_no_reset j row ⟨n, hn, hat_lt, hrow_at⟩ hlive) hne
          · exact hDue.pending_reset_tracked j r' hs0 hne
        pending_report_pullable := fun _ _ _ ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-! ### `deferred` Substep 1 (`canArmDeferredFirst = true`, emitting `Entry.lowerDeferred`) -/

private theorem canArmDeferredFirst_facts {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {plan : output.Plan}
    (hcan : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true) :
    row.send.una = row.send.max ∧
    row.timers.retransmit = seq.FAR ∧
    row.retrans.first_handoff = .None ∧
    HasFourTuple row.state ∧
    row.state ≠ .TimeWait := by
  have ⟨huna, hfh⟩ := TcpLayerTopTimersChosen.canArmDeferredFirst_origin row plan hcan
  simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at hcan
  have hretx : row.timers.retransmit = seq.FAR := by tauto
  have hst_b : (match row.incarnation.state with | .Closed | .Listen | .TimeWait => false | _ => true) = true := by
    tauto
  have hft : HasFourTuple row.state ∧ row.state ≠ .TimeWait := by
    cases hst : row.incarnation.state <;> simp [hst, HasFourTuple] at hst_b ⊢
  exact ⟨huna, hretx, hfh, hft.1, hft.2⟩

private theorem snoc_lowerDeferred_observers (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (y : UInt32) (syn : Bool) :
    let tr' := tr ++ [.lowerDeferred t y syn]
    proj tr' = proj tr ∧
    rtoAfter tcpEndpointConfig.rto a tr' = rtoAfter tcpEndpointConfig.rto a tr ∧
    congestionNow tr' = congestionNow tr ∧
    dupAcks a tr' = dupAcks a tr ∧
    inRecovery a tr' = inRecovery a tr ∧
    lossEpisode a tr' = lossEpisode a tr ∧
    rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
    reducedThisWindow a tr' = reducedThisWindow a tr ∧
    settingsNow tcpEndpointConfig tr' = settingsNow tcpEndpointConfig tr ∧
    Settings.read {} tr' = Settings.read {} tr ∧
    urgentEndOffset tr' = urgentEndOffset tr ∧
    sendStream tr' = sendStream tr ∧
    receivedStream tr' = receivedStream tr ∧
    written tr' = written tr ∧
    sentNew a tr' = sentNew a tr ∧
    nagleOn tcpEndpointConfig tr' = nagleOn tcpEndpointConfig tr ∧
    cubicOn tr' = cubicOn tr ∧
    r2Now tcpEndpointConfig tr' = r2Now tcpEndpointConfig tr ∧
    userTimeoutNow tr' = userTimeoutNow tr ∧
    keepAliveNow tcpEndpointConfig tr' = keepAliveNow tcpEndpointConfig tr ∧
    reportsOn tcpEndpointConfig tr' = reportsOn tcpEndpointConfig tr ∧
    diffservNow tcpEndpointConfig tr' = diffservNow tcpEndpointConfig tr ∧
    ttlNow tcpEndpointConfig tr' = ttlNow tcpEndpointConfig tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr := by
  have hp : proj (tr ++ [.lowerDeferred t y syn]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hrto : rtoAfter tcpEndpointConfig.rto a (tr ++ [.lowerDeferred t y syn]) =
      rtoAfter tcpEndpointConfig.rto a tr :=
    TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto a tr
      (.lowerDeferred t y syn) rfl (fun _ _ h => nomatch h) (fun _ h => nomatch h)
      (fun _ h => nomatch h)
  have hcong : congestionNow (tr ++ [.lowerDeferred t y syn]) = congestionNow tr := by
    simp [congestionNow, List.reverse_append]
  have hfold {α : Type} (step : α → List (Entry Msg) × Entry Msg → α) (init : α)
      (hstep : ∀ acc p, step acc (p, .lowerDeferred t y syn) = acc) :
      (prefixes (tr ++ [.lowerDeferred t y syn])).foldl step init =
      (prefixes tr).foldl step init := by
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
  have hdup : dupAcks a (tr ++ [.lowerDeferred t y syn]) = dupAcks a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hinr : inRecovery a (tr ++ [.lowerDeferred t y syn]) = inRecovery a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hlep : lossEpisode a (tr ++ [.lowerDeferred t y syn]) = lossEpisode a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hrrp : rtoRecoveryPoint a (tr ++ [.lowerDeferred t y syn]) = rtoRecoveryPoint a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hsn : sentNew a (tr ++ [.lowerDeferred t y syn]) = sentNew a tr := by
    unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.lowerDeferred t y syn]) = lastReductionOffset a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hred : reducedThisWindow a (tr ++ [.lowerDeferred t y syn]) = reducedThisWindow a tr := by
    unfold reducedThisWindow; rw [hlro, hp, hsn]
  have hset : settingsNow tcpEndpointConfig (tr ++ [.lowerDeferred t y syn]) =
      settingsNow tcpEndpointConfig tr := by
    show Settings.read _ (tr ++ [.lowerDeferred t y syn]) = Settings.read _ tr
    rw [Settings.read_append]; rfl
  have hset0 : Settings.read {} (tr ++ [.lowerDeferred t y syn]) = Settings.read {} tr := by
    rw [Settings.read_append]; rfl
  have hurg : urgentEndOffset (tr ++ [.lowerDeferred t y syn]) = urgentEndOffset tr :=
    hfold _ _ (fun _ _ => rfl)
  have hss : sendStream (tr ++ [.lowerDeferred t y syn]) = sendStream tr := by
    simp [sendStream, List.flatMap_append]
  have hrs : receivedStream (tr ++ [.lowerDeferred t y syn]) = receivedStream tr := by
    simp [receivedStream, List.flatMap_append]
  have hwr : written (tr ++ [.lowerDeferred t y syn]) = written tr := by
    simp [written, hss]
  have hlc : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (tr ++ [.lowerDeferred t y syn]) f = lastCall tr f := fun f => by
    simp [lastCall, List.reverse_append, List.filterMap_append]
  refine ⟨hp, hrto, hcong, hdup, hinr, hlep, hrrp, hred, hset, hset0, hurg, hss, hrs, hwr, hsn,
    by unfold nagleOn; rw [hset], by unfold cubicOn; rw [hset0], by unfold r2Now; rw [hset],
    by simp [userTimeoutNow, hlc], by unfold keepAliveNow; rw [hset], by unfold reportsOn; rw [hset],
    by unfold diffservNow; rw [hset], by unfold ttlNow; rw [hset],
    by simp [openedPassively, hlc], by simp [listening, hlc, hp]⟩

private theorem rmi_snoc_lowerDeferred {l : List (CallsEv Msg)} {nm : Nat} {tU : U64}
    {row armed : conn.Conn Bf Rn} {inc : Inc Msg} {deadline wake : U64}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (huna : row.send.una = row.send.max)
    (heldDeadline : row.ecn.timer_hold = true → deadline = row.timers.retransmit)
    (hnotTw : row.state ≠ .TimeWait)
    (hnotLis : row.state ≠ .Listen)
    (hshape : armed = { row with
      incarnation.retrans := { row.incarnation.retrans with
        una_since := tU
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred
        probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
          if row.incarnation.send.window = 0#u64 then tU else row.incarnation.retrans.probe_since
          else row.incarnation.retrans.probe_since }
      incarnation.timers := { row.incarnation.timers with retransmit := deadline, wake := wake } })
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.lowerDeferred tU.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss))])
      inc.start.isReopened) :
    let syn := decide (row.send.una = row.send.iss)
    let tg : Tagged Msg := ⟨none, none, .entry (.lowerDeferred tU.val (UInt32.ofNat row.send.una.val) syn)⟩
    let ev : CallsEv Msg := .host (.conn nm tg)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.lowerDeferred tU.val (UInt32.ofNat row.send.una.val) syn)] }
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm armed inc' := by
  intro syn tg ev inc'
  let t : Nat := tU.val
  have hent : entries inc'.log = entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.lowerDeferred t (UInt32.ofNat row.send.una.val) syn)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, hrto, hcong, hdup, hinr, hlep, hrrp, hred, hset, hset0, hurg, hss, hrs, hwr, hsn,
    hnag, hcub, hr2, hut, hka, hrep, hds, httl, hop, hlis⟩ :=
    snoc_lowerDeferred_observers inc.agreed (entries inc.log) t (UInt32.ofNat row.send.una.val) syn
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm tg] := by rw [toHostLog_append]; rfl
  have hnoFlight : ¬ row.send.una.val < row.send.max.val := by rw [huna]; exact Nat.lt_irrefl _
  have hlastSend (y : UInt32) : lastSend tcpEndpointConfig.rto inc.agreed (entries inc'.log) y =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y := by
    rw [hent]; unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlive' : connectionLive inc.agreed (entries inc'.log) inc.start.isReopened =
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold connectionLive; rw [hent, hp]; simp [List.any_append, Entry.openCall]
  have habort' : (entries inc'.log).any Entry.abortCall = (entries inc.log).any Entry.abortCall := by
    rw [hent]; simp [List.any_append, Entry.abortCall]
  have hclose' : (entries inc'.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
    rw [hent]; simp [List.any_append, Entry.closeCall]
  have hst : armed.state = row.state := by rw [hshape]
  have haw : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    rw [hthl]; exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg rfl
  refine
    { hm with
      in_names := by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto]; exact hm.not_ended
      not_awaiting_rst := by rw [hproto]; exact hm.not_awaiting_rst
      not_pending_abort := by rw [hproto]; exact hm.not_pending_abort
      no_abort_call := by rw [habort']; exact hm.no_abort_call
      no_pending_obl := by show NoPendingEndpointObligations _ inc.agreed (entries inc'.log) _; rw [hent]; exact hno'
      sent_le_now := fun t0 ht0 => by rw [hproto, hshape]; exact hm.sent_le_now t0 (by rw [hshape] at ht0; exact ht0)
      listening_eq := by rw [hent, hlis, hst]; exact hm.listening_eq
      no_owed_rst := fun o => by rw [hproto]; exact hm.no_owed_rst o
      agreed_scaling_sync := fun hft hns => by rw [hproto, hshape]; exact hm.agreed_scaling_sync (hst ▸ hft) (hst ▸ hns)
      agreed_sack_sync := fun hft hns htw => by
        rw [hproto, hshape]; exact hm.agreed_sack_sync (hst ▸ hft) (hst ▸ hns) (hst ▸ htw)
      live_sync := fun hft => by
        rw [hlive', show listens inc'.log = listens inc.log by unfold listens; rw [hent]; simp [lastCall, List.reverse_append], hshape]
        exact hm.live_sync (hst ▸ hft)
      state_sync := fun hft => by rw [hproto, hst]; exact hm.state_sync (hst ▸ hft)
      fin_called_iff := fun hft => by rw [hclose', hshape]; exact hm.fin_called_iff (hst ▸ hft)
      fin_in_closing := fun hcl => by rw [hshape]; exact hm.fin_in_closing (by rw [hst] at hcl; exact hcl)
      fin_sent_iff := fun hft => by rw [hproto, hshape]; exact hm.fin_sent_iff (hst ▸ hft)
      phase_eq := by unfold rowPhase; rw [hproto, hshape]; exact hm.phase_eq
      pair_eq := fun hft => by rw [hshape]; exact hm.pair_eq (hst ▸ hft)
      listen_sync := fun hli => absurd (hst ▸ hli) hnotLis
      syn_sent_syns := fun hss s0 hs0 => by
        rw [hproto] at hs0
        unfold TcpLayerUser.connSynTimestampOffer
        rw [hshape]
        exact hm.syn_sent_syns (hst ▸ hss) s0 hs0
      syn_recv_passive := fun hsr => by rw [hproto, hshape]; exact hm.syn_recv_passive (hst ▸ hsr)
      syn_recv_reopened := fun hsr hre => by rw [hshape]; exact hm.syn_recv_reopened (hst ▸ hsr) hre
      syn_recv_not_resumed := fun hsr => hm.syn_recv_not_resumed (hst ▸ hsr)
      syn_recv_crossing_offer := by rw [hproto, hshape]; exact hm.syn_recv_crossing_offer
      syn_recv_listen_carried := fun hsr hop' hftw => by
        rw [hshape] at hop' hftw
        have hsr0 : row.state = .SynReceived := hst ▸ hsr
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr0 hop' hftw
        have hinc'_log : inc'.log = inc.log ++ [.entry (.lowerDeferred t (UInt32.ofNat row.send.una.val) syn)] := by
          simp [Conn.log, inc', t, List.append_assoc]
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [.entry (.lowerDeferred t (UInt32.ofNat row.send.una.val) syn)]))) ≠ .start := by
          rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, hp]
          change phase inc.agreed inc.proto ≠ .start
          rw [hm.phase_eq]; simp [rowPhase, hsr0]
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          change listenCarried inc.agreed inc'.log = _
          rw [hinc'_log]
          exact TcpLayerTopDataUserHelpers.listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by cases h)
        rw [hlc_eq]
        exact ⟨b1, b2, b3, b4, by rw [haw, hshape]; exact b5, by rw [hshape]; exact b6, by rw [hshape]; exact b7⟩
      snd_sync := fun hft hlt => by rw [hproto, hshape]; exact hm.snd_sync (hst ▸ hft) (by rw [hshape] at hlt; exact hlt)
      unsent_syn_no_syns := fun hft hmax => by rw [hproto]; exact hm.unsent_syn_no_syns (hst ▸ hft) (by rw [hshape] at hmax; exact hmax)
      rcv_sync := fun hft hns => by rw [hproto, hshape]; exact hm.rcv_sync (hst ▸ hft) (hst ▸ hns)
      rx_ack_window_sync := fun hft => by rw [hproto, hshape]; exact hm.rx_ack_window_sync (hst ▸ hft)
      rx_urgent_sync := fun hft hns hnf => by
        rw [hent, hrs, hproto, hshape]
        exact hm.rx_urgent_sync (hst ▸ hft) (hst ▸ hns) (by rw [hshape] at hnf; exact hnf)
      ts_sync := fun hft hst_on => by rw [hproto, hshape]; exact hm.ts_sync (hst ▸ hft) (by rw [hshape] at hst_on; exact hst_on)
      agreed_sync := fun hft hns => by rw [hproto, hshape]; exact hm.agreed_sync (hst ▸ hft) (hst ▸ hns)
      our_syns_ws := fun hcr => by rw [hproto] at hcr ⊢; exact hm.our_syns_ws hcr
      owed_sync := fun hft => by rw [hproto, hshape]; exact hm.owed_sync (hst ▸ hft)
      receive_mss_ok := fun hft => by rw [hshape]; exact hm.receive_mss_ok (hst ▸ hft)
      path_room := fun e he => by rw [hproto] at he; exact hm.path_room e he
      syn_unacked_no_text := fun hft hu hfw => by rw [hshape] at hu ⊢; exact hm.syn_unacked_no_text (hst ▸ hft) hu (hst ▸ hfw)
      syn_ack_peer_sync := fun hft hst' hu => by rw [hproto, hshape]; exact hm.syn_ack_peer_sync (hst ▸ hft) (hst ▸ hst') (by rw [hshape] at hu; exact hu)
      ecn_setup_syn_ack := fun hft hecn hu => by rw [hproto]; exact hm.ecn_setup_syn_ack (hst ▸ hft) (by rw [hshape] at hecn; exact hecn) (by rw [hshape] at hu; exact hu)
      early_above_next := fun hft => by rw [hshape]; exact hm.early_above_next (hst ▸ hft)
      kept_fin_backed := fun hft hkf => by rw [hshape] at hkf ⊢; exact hm.kept_fin_backed (hst ▸ hft) hkf
      rx_urgent_floor := fun hft hns hnf => by rw [hent, hrs, hproto, hshape]; exact hm.rx_urgent_floor (hst ▸ hft) (hst ▸ hns) (by rw [hshape] at hnf; exact hnf)
      crossing_offers := fun hft hest hcr hns => by
        rw [hproto] at hest hcr hns ⊢; rw [hshape]
        exact hm.crossing_offers (hst ▸ hft) hest hcr hns
      cong_sync := fun hft hest => by
        rw [hproto] at hest
        have before := hm.cong_sync (hst ▸ hft) hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := before
        have hrep_hist : rowRepairHistory armed inc' :=
          TcpLayerTopInv.rowRepairHistory_append [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn] c14 hent rfl
            (le_of_eq (by rw [hshape])) (le_of_eq (by rw [hshape]))
            (Or.inl (by rw [hshape]))
            (by rw [hshape]) (by rw [hshape]) (by rw [hshape]; exact id)
            (fun j x m hj => by cases j <;> simp at hj)
            (fun j t' cv pc hj => by cases j <;> simp at hj)
        rw [hent, hproto]
        refine ⟨by rw [hcong, hshape]; exact c1,
          by rw [hshape]; exact c2,
          by rw [hshape]; exact c3,
          by rw [hdup, hshape]; exact c4,
          by rw [hdup, hshape]; exact c5,
          by rw [hinr, hlep, hshape]; exact c6,
          by rw [hinr, hlep]; exact c7,
          ?_, by rw [hrrp, hshape]; exact c9,
          by rw [hshape]; exact c10,
          by rw [hshape]; exact c11,
          by rw [hlep, hshape]; exact c12, ?_, hrep_hist⟩
        · intro ep hep
          rw [hlep] at hep
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
          rw [hshape]
          exact ⟨e1, e2, e3, e4, e5, TcpLayerTopInv.round_part_append
            (es := [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn])
            (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
        · intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc caSum
          dsimp only [tr] at hidx hget hss
          have hilt : idx < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
          rw [List.getElem?_append_left hilt] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          rw [hshape] at hy1 hy2
          have h13 := c13 idx s0 n0 hilt hget hss y hy1 hy2 hocc
          have hca_eq : caSum =
              (((List.range (entries inc.log).length).filter
                  (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
                fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
                  | some (Entry.congestion _ c), some pc =>
                    if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                       caGrowth inc.agreed ((entries inc.log).take k) = true
                    then c.cwnd - pc.cwnd else 0
                  | _, _ => 0).sum := by
            dsimp only [caSum, tr, inc']
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
                List.map_append, List.sum_append]
            have hcond_last : decide (idx < (entries inc.log).length ∧
                (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
            have hget_last : (entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn])[(entries inc.log).length]? =
                some (.lowerDeferred t (UInt32.ofNat row.send.una.val) syn) := by simp
            simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
              List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
            have hfeq : (List.range (entries inc.log).length).filter
                  (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
                (List.range (entries inc.log).length).filter
                  (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
              apply List.filter_congr; intro k hk
              have hklt := List.mem_range.mp hk
              simp only [decide_eq_decide]; omega
            rw [hfeq]
            congr 1
            apply List.map_congr_left; intro k hk
            have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
            rw [List.getElem?_append_left hklt, List.take_append_of_le_length (Nat.le_of_lt hklt)]
            cases (entries inc.log)[k]? with
            | none => rfl
            | some ek => cases ek <;> rfl
          have hmax_eq : maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) := by
            dsimp only [tr]; unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            have hcond_last : decide (idx < (entries inc.log).length ∧
                (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
            have hget_last : (entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn])[(entries inc.log).length]? =
                some (.lowerDeferred t (UInt32.ofNat row.send.una.val) syn) := by simp
            simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.filterMap_cons,
              List.filterMap_nil, hget_last, List.append_nil]
            have hfeq : (List.range (entries inc.log).length).filter
                  (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
                (List.range (entries inc.log).length).filter
                  (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
              apply List.filter_congr; intro k hk
              have hklt := List.mem_range.mp hk
              simp only [decide_eq_decide]; omega
            rw [hfeq]
            congr 1
            apply List.filterMap_congr; intro k hk
            have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
            rw [List.getElem?_append_left hklt]
          rw [hca_eq, hmax_eq, hshape]
          exact h13
      ecn_sync := fun hft => by
        obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, win, bound⟩ := hm.ecn_sync (hst ▸ hft)
        rw [hproto, hent, hred, hshape]
        refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced,
          (fun hnt i x m hget hpr hece helig hred0 c hcn hcw hno => by
            have hilt : i < (entries inc.log).length :=
              TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
            rw [List.getElem?_append_left hilt] at hget
            rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at helig hred0 hcn
            have hno0 : ∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
                (e'.ecnHoldExpiry? = none) := by
              intro j hij hjl e' hgj
              exact hno j hij (by simp; omega) e' (by rw [List.getElem?_append_left hjl]; exact hgj)
            have prior := delayed (hst ▸ hnt) i x m hget hpr hece helig hred0 c hcn hcw hno0
            refine ⟨prior.1, ?_⟩
            rw [TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl hilt]
            change _ ≤ (deadline.val : Rat)
            rw [heldDeadline prior.1]
            exact prior.2),
          TcpLayerTopInv.reductionWindow_keep ⟨win, bound⟩
            (by unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl)
            hsn rfl rfl rfl rfl rfl⟩
      urgent_sync := fun hft => by rw [hent, hurg, hproto, hshape]; exact hm.urgent_sync (hst ▸ hft)
      settings_sync := by rw [hent, hnag, hcub, hr2, hut, hka, hrep, hds, httl, hop, hshape]; exact hm.settings_sync
      settings_reads := by
        have hlc : ∀ {α : Type} (f : UserCall → Option α),
            lastCall (entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn]) f =
            lastCall (entries inc.log) f := fun f => by
          simp [lastCall, List.reverse_append, List.filterMap_append]
        have hcl : challengeLimitNow tcpEndpointConfig (entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn]) =
            challengeLimitNow tcpEndpointConfig (entries inc.log) := by unfold challengeLimitNow; rw [hset]
        have hci : challengeIntervalNow tcpEndpointConfig (entries inc.log ++ [.lowerDeferred t (UInt32.ofNat row.send.una.val) syn]) =
            challengeIntervalNow tcpEndpointConfig (entries inc.log) := by unfold challengeIntervalNow; rw [hset]
        rw [hent, hshape]
        refine ⟨?_, ?_, ?_⟩
        · simp only [tsOfferSetting, hlc]; exact hm.settings_reads.1
        · rw [hcl]; exact hm.settings_reads.2.1
        · rw [hci]; exact hm.settings_reads.2.2
      alive_sync := fun hft => by rw [hproto, hshape]; exact hm.alive_sync (hst ▸ hft)
      ack_allowance_sync := fun hft hns => by rw [hproto, hshape]; exact hm.ack_allowance_sync (hst ▸ hft) (hst ▸ hns)
      ack_timer_unacked := fun hft hns hne => by rw [hshape] at hne ⊢; exact hm.ack_timer_unacked (hst ▸ hft) (hst ▸ hns) hne
      syn_probe_unanswered := fun hft hu => by rw [hshape] at hu ⊢; exact hm.syn_probe_unanswered (hst ▸ hft) hu
      tw_una_max := fun htw => absurd (hst ▸ htw) hnotTw
      tw_probe_clear := fun htw => absurd (hst ▸ htw) hnotTw
      tw_retransmit_clear := fun htw => absurd (hst ▸ htw) hnotTw
      retrans_sync := fun _ hlt => by rw [hshape] at hlt; exact (hnoFlight hlt).elim
      rto_sync := fun hft => by rw [hent, hrto, hshape]; exact hm.rto_sync (hst ▸ hft)
      retrans_timer_ge_lastSend := fun _ _ hlt => by rw [hshape] at hlt; exact (hnoFlight hlt).elim
      last_send_rto := fun hft he y t0 r0 hout hls => by
        rw [hlastSend y] at hls
        rw [hent, hrto]
        rw [hproto] at he hout
        exact hm.last_send_rto (hst ▸ hft) he y t0 r0 hout hls
      karn_sync := fun hft => by
        obtain ⟨k1, k2⟩ := hm.karn_sync (hst ▸ hft)
        rw [hent, hshape]
        refine ⟨fun hact => ?_, fun hoff hinact idx s0 n0 hidx hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨a1, a2, idx, s0, n0, hidx, hget, hst0, hss, honce, hocc⟩ := k1 hact
          refine ⟨a1, a2, idx, s0, n0, by simp; omega, by rw [List.getElem?_append_left hidx]; exact hget,
            hst0, by rw [List.take_append_of_le_length (Nat.le_of_lt hidx)]; exact hss,
            fun k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand => ?_, hocc⟩
          have hk0_old : k0 < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget0 (by simp)
          rw [List.getElem?_append_left hk0_old] at hget0
          rw [List.take_append_of_le_length (Nat.le_of_lt hk0_old)] at hss0
          exact honce k0 hk0_old hne z0 n1 hget0 hss0 y0 hy0 (fun l0 hl1 hl2 => by
            have h0 := hstand l0 hl1 hl2
            rwa [List.take_append_of_le_length (by omega)] at h0)
        · have hlt_old : idx < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
          rw [List.getElem?_append_left hlt_old] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt_old)] at hss
          have honce0 : sentOnce inc.agreed (entries inc.log) idx s0 := by
            intro k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand
            exact honce k0 (by simp; omega) hne z0 n1 (by rw [List.getElem?_append_left hk0]; exact hget0)
              (by rw [List.take_append_of_le_length (Nat.le_of_lt hk0)]; exact hss0) y0 hy0
              (fun l0 hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hstand l0 hl1 hl2)
          rcases k2 hoff hinact idx s0 n0 hlt_old hget hss honce0 y hy1 hy2 hocc with
            ⟨k, tk, r0, hik, hkl, hgk⟩ | ⟨k, ek, hik, hkl, hgk, hmatch⟩
          · exact Or.inl ⟨k, tk, r0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk⟩
          · refine Or.inr ⟨k, ek, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk, ?_⟩
            cases ek <;> try exact hmatch
            simpa [List.take_append_of_le_length (Nat.le_of_lt hkl)] using hmatch
      sent_before := fun hft => by rw [hproto, textStart, hshape]; exact hm.sent_before (hst ▸ hft)
      written_eq := fun hft => by rw [hent, hwr, hsn, textStart, hshape]; exact hm.written_eq (hst ▸ hft)
      send_buf_bytes := fun hft => by rw [hent, hss, textStart, hshape]; exact hm.send_buf_bytes (hst ▸ hft)
      recv_buf_bytes := fun hft hns => by rw [hent, hrs, hproto, hshape]; exact hm.recv_buf_bytes (hst ▸ hft) (hst ▸ hns)
      recv_early_bytes := fun hft hns => by rw [hproto, hshape]; exact hm.recv_early_bytes (hst ▸ hft) (hst ▸ hns) }

/-- Substep 1 for `Layer.deferred` when `canArmDeferredFirst row s.built.plan = true`:
updates slot `at_` to `armed` and logs the silent `Entry.lowerDeferred` host event
for `nm = slotRecordId at_ row` via Frame B (`rel_of_slot_update_log_plus`), carrying
`RowRecovery.handoff_sync` via `RowRecovery.lowerDeferred`. -/
private theorem deferred_row_arm_step_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row armed : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (preparedClock : (TcpLayerTopTimersChosen.effNow s now).val ≤ row.now.val)
    (hcan : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true)
    (harm : output.Conn.arm_deferred_first
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s.built.plan (TcpLayerTopTimersChosen.effNow s now) = ok armed)
    (hseated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss) :
    let nm := slotRecordId at_ row
    let syn := decide (row.send.una = row.send.iss)
    let ev_ld : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)⟩)
    let s_arm : Tcp M Bf Rn Rw Ow := { s with rows := back (some armed) }
    TcpTopInvPlus mem laws config key s_arm (l ++ [ev_ld]) h ∧
    (tcpHostForm config.receive_bytes key).At s.clock.val [ev_ld] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev_ld] s.clock.val s.clock.val ∧
    TcpLayerTopTimersChosen.effNow s now = s.clock ∧
    armed.retrans.first_handoff = .Deferred ∧
    armed.now = row.now ∧
    armed.state = row.state ∧
    slotRecordId at_ armed = slotRecordId at_ row := by
  obtain ⟨huna, hretx, hfh, hft, hnotTw⟩ := canArmDeferredFirst_facts hcan
  have heff_eq : TcpLayerTopTimersChosen.effNow s now = s.clock := by
    apply UScalar.eq_of_val_eq
    have h1 := H.clock_inv.row_now_le at_ row hslot
    have h2 : s.clock.val ≤ (TcpLayerTopTimersChosen.effNow s now).val := by
      rw [TcpLayerTopTimersChosen.effNow_val]; exact Nat.le_max_right _ _
    omega
  have hnow_eq : row.now = s.clock := by
    apply UScalar.eq_of_val_eq
    have h1 := H.clock_inv.row_now_le at_ row hslot
    rw [heff_eq] at preparedClock
    omega
  rw [heff_eq] at harm
  obtain ⟨armed0, harm0, hfields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan s.clock
  rw [harm] at harm0
  obtain rfl := ok_inj harm0
  have hnot_eq : armed ≠ row := by
    intro heq
    have h1 := harm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec, hcan] at h1
    simp only [↓reduceIte] at h1
    obtain ⟨rto, hrto, h1⟩ := bind_ok_inv h1
    unfold conn.Conn.set_retransmit at h1
    obtain ⟨w, hw, h1⟩ := bind_ok_inv h1
    have hfh' : armed.retrans.first_handoff = .Deferred := by
      have := congrArg (fun c : conn.Conn Bf Rn => c.retrans.first_handoff) (ok_inj h1)
      exact this.symm
    rw [heq, hfh] at hfh'; cases hfh'
  rcases hfields with heq | ⟨_, hfar, deadline, wake, hshape, hdl_val, hwake_val⟩
  · exact absurd heq hnot_eq
  · have heldDeadline (held : row.ecn.timer_hold = true) : deadline = row.timers.retransmit := by
      apply UScalar.eq_of_val_eq
      simpa only [held, ↓reduceIte] using hdl_val
    let armRto := if row.ecn.timer_hold then seq.FAR.val else row.rtt.rto.val
    have armDeadline : deadline.val = min (s.clock.val + armRto) seq.FAR.val := by
      unfold armRto
      rw [hdl_val]
      split
      · rw [hretx]
        omega
      · rfl
    have hfh_arm : armed.retrans.first_handoff = .Deferred := by rw [hshape]
    have hnow_arm : armed.now = row.now := by rw [hshape]
    have hst_arm : armed.state = row.state := by rw [hshape]
    have hgen_arm : armed.generation = row.generation := by rw [hshape]
    have hid_arm : slotRecordId at_ armed = slotRecordId at_ row := by unfold slotRecordId; rw [hgen_arm]
    have hlive : row.state ≠ .Closed := fun hcl => by rw [hcl] at hft; exact hft
    have hnotLis : row.state ≠ .Listen := fun hli => by rw [hli] at hft; exact hft
    let nm := slotRecordId at_ row
    let syn := decide (row.send.una = row.send.iss)
    let tg : Tagged Msg := ⟨none, none, .entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)⟩
    let ev_ld : CallsEv Msg := .host (.conn nm tg)
    let s_arm : Tcp M Bf Rn Rw Ow := { s with rows := back (some armed) }
    obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s.rows at_ row back hmut armed
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s_arm at_ armed :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl,
        turn := rfl, deferred_mask := rfl, deferred_at := rfl,
        count := hcnt1,
        other := fun j hj => by show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some armed)) j = _; rw [hrow1 j]; simp [hj],
        at_row := by show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some armed)) at_ = _; rw [hrow1 at_]; simp }
    obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
    have hFB := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (es := [ev_ld]) (xs := [tg]) (recordsFit := fun cs' =>
        (∃ init inc, cs nm = init ++ [inc] ∧
          cs' = (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)] }] else cs n) ∧
          ({ inc with own := inc.own ++ [.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)] } : Inc Msg).proto = inc.proto ∧
          ended inc.proto = false) ∧
        LastRecords (runsLaw laws) armed (cs' (slotRecordId at_ armed)))
      H.toRel hslot hup id id hgen_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
      hlive (Or.inl hst_arm)
      (fun _ hcd => ⟨hlive, by rw [hshape] at hcd; exact hcd⟩)
      (by simp [toHostLog, ev_ld, nm])
      (NoWireClose.conn (by intro _ heq; cases heq))
      (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)
      (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)
      (fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun e he => by rw [List.mem_singleton] at he; subst he; rfl)
      (fun st e he => by rw [List.mem_singleton] at he; subst he; rfl)
      (fun prs hprs hnd hmem => ⟨prs, by
        unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs]; rfl, hnd, fun n r0 => by
        have hpr_eq : rowPendingReports armed = rowPendingReports row := by
          unfold rowPendingReports; rw [hshape]
        rw [hpr_eq]
        by_cases hn : n = slotRecordId at_ row
        · subst hn; simp [hmem]
        · simp [hn]⟩)
      (by
        have hpr_eq : rowPendingReports armed = rowPendingReports row := by
          unfold rowPendingReports; rw [hshape]
        rw [hpr_eq]
        obtain ⟨_, _, _, hpm, _⟩ := H.host_queue.pending_reports_match
        have := hpm at_ row hslot
        simpa [hshape] using this)
      hR hRows hNB hDue
      (by
        intro hold
        obtain ⟨inc, hlast, hrm, hgen_pos⟩ :=
          (hold.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hcs_split : ∃ init, cs nm = init ++ [inc] := by
          cases hcs : cs nm with
          | nil => rw [hcs] at hlast; cases hlast
          | cons a rest =>
            rw [hcs] at hlast
            have hne : a :: rest ≠ [] := by simp
            rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
            have hl := Option.some.inj hlast
            exact ⟨(a :: rest).dropLast, by rw [← hl, List.dropLast_append_getLast hne]⟩
        obtain ⟨init, hcs_nm⟩ := hcs_split
        let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)] }
        let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
        have hent : entries inc'.log = entries inc.log ++ [.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn] := by
          show entries (inc.carried ++ (inc.own ++ [.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)])) = _
          rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
        have hproto : inc'.proto = inc.proto := by
          change proj (entries inc'.log) = proj (entries inc.log)
          rw [hent]; simp [proj, List.filterMap_append, Entry.event?]
        have hnoFlight : earliestOutstanding inc.agreed inc.proto = none := by
          cases he : earliestOutstanding inc.agreed inc.proto with
          | none => rfl
          | some t0 =>
            have hact : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrm⟩
            have hlt := (hDue.unacked_rto_armed at_ row inc t0 hact he).1
            rw [huna] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        have hrowRec : RowRecords (runsLaw laws) row inc := (hRec at_ row hslot).last inc hlast
        have hnoDef : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (hrowRec.1.handoff_sync hft huna).2 hfh
        have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
        obtain ⟨net, hnet, hev_ok, htrace⟩ := (hR.1 nm hrm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
        have hent_le : ∀ e ∈ entries inc.log, e.time ≤ s.clock.val := fun e he =>
          TcpLayerTopRecoverable.entries_time_le_of_hostReads hR H.clock_inv.host_time_le hrm.in_names inc hinc_mem e he
        obtain ⟨htrace', hno'⟩ := TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_firstDeferred
          (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
          inc.agreed (entries inc.log) inc.start.isReopened s.clock.val
          (UInt32.ofNat row.send.una.val) syn htrace hrm.no_pending_obl hent_le hnoFlight hnoDef
        have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          ⟨net, hnet, fun x hx => by
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hev_ok x hx
            · trivial,
           by show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
              rw [hent]; exact htrace'⟩
        have hres_own_proj : ∀ bs : List (Inc Msg),
            proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc'])))) =
            proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc])))) := by
          intro bs
          cases bs with
          | nil =>
            simp only [List.nil_append, List.map_singleton, resumedOwn, Inc.toConn, inc']
            split
            · rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry]
              simp [proj, List.filterMap_append, Entry.event?]
            · rfl
          | cons b rest => rfl
        have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
          have h0 := (hR.1 nm hrm.in_names).2.2.2.1
          rw [hcs_nm] at h0
          generalize init = xs at h0 ⊢
          induction xs with
          | nil => trivial
          | cons a rest ih =>
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, IncReopens] at h0 ⊢
              refine ⟨fun hst net0 hnet0 => ?_, trivial⟩
              obtain ⟨r1, r2, r3, r4, r5⟩ := h0.1 hst net0 hnet0
              exact ⟨r1, by rw [hproto]; exact r2, by rw [hproto]; exact r3,
                by rw [hproto]; exact r4, by simpa only [hproto] using r5⟩
            | cons b bs =>
              simp only [List.cons_append, IncReopens] at h0 ⊢
              refine ⟨fun hst net0 hnet0 => ?_, ih h0.2⟩
              rw [hres_own_proj bs]
              exact h0.1 hst net0 hnet0
        have hthl : toHostLog (l ++ [ev_ld]) = toHostLog l ++ [.conn nm tg] := by rw [toHostLog_append]; rfl
        have hrec_nm := hR.1 nm hrm.in_names
        have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) := by
          have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1
          rw [hcs_nm] at hfl; simpa [TcpLayerTopHandshakeHostLog.totalOwn] using hfl
        have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
            (awaitsAt nm (toHostLog l ++ [.conn nm tg])) = recordAt cs (toHostLog l) nm := by
          have haw : awaitsAt nm (toHostLog l ++ [.conn nm tg]) = awaitsAt nm (toHostLog l) :=
            TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg rfl
          rw [haw]; unfold recordAt stateOf; rw [hcs_nm]
          have hge_init : TcpLayerTopHandshakeHostLog.totalOwn init ≤ (subLog nm (toHostLog l)).length := by
            rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append]; omega
          rw [TcpLayerTopHandshakeHostLog.current_append_right init [inc'] (by simp) (by omega),
              TcpLayerTopHandshakeHostLog.current_append_right init [inc] (by simp) hge_init]
          have hsub_eq : (subLog nm (toHostLog l)).length - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length := by
            rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
              TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
          have hsub1 : (subLog nm (toHostLog l)).length + 1 - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length + 1 := by omega
          simp only [current, hsub_eq, hsub1, inc', List.take_length]
          have htake1 : (inc.own ++ [Ev.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)]).take (inc.own.length + 1) =
              inc.own ++ [Ev.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)] :=
            List.take_of_length_le (by simp)
          rw [htake1]
          have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)]))) =
              proj (entries (inc.carried ++ inc.own)) := hproto
          have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)])) =
              listens (inc.carried ++ inc.own) := by
            unfold listens; rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; simp [lastCall, List.reverse_append]
          have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)])) =
              activeOpen (inc.carried ++ inc.own) := by
            unfold activeOpen; rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; simp [lastCall, List.reverse_append]
          simp [hp1, hl1, ha1]
        have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ [ev_ld])) cs' := by
          rw [hthl]
          refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hR nm tg init inc
            hrm.in_names hcs_nm
            (fun hend => by rw [hproto] at hend; exact absurd hend (by rw [hrm.not_ended]; decide))
            hreop'
            ⟨(fun _ h0 => by cases h0), (fun h0 => by simp [tg, Ev.addressed] at h0),
              ⟨(fun _ _ _ h0 => by simp [tg, Ev.ends] at h0), by simp [tg, Ev.openCall, OpensOk]⟩⟩
            hinc'_ok trivial (fun _ _ h0 => by cases h0)
            (fun a ha ta tb hta htb => by
              simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
              exact H.clock_inv.host_time_le a ha ta hta)
            (fun nm' p hne hp' => by
              rw [hstate_same] at hp'
              have huniq := hR.2.2.2.1 (toHostLog l).length nm nm' p hne.symm
              simpa using huniq (by simpa using hp'))
            (fun _ _ _ _ _ h0 => by cases h0)
        have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev_ld]) nm armed inc' :=
          rmi_snoc_lowerDeferred hrm huna heldDeadline hnotTw hnotLis hshape hno'
        have hrec_armed : RowRecords (runsLaw laws) armed inc' := by
          obtain ⟨rec0, reads0, path0, sack0⟩ := hrowRec
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact rec0.lowerDeferred (fun hf => by rw [hshape] at hf; exact hf)
              hnoFlight (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) huna
              (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]; rfl)
              hfh_arm hfh rfl hent (fun hst => by rw [hshape] at hst; exact hst)
              (by rw [hshape])
              (fun old => TcpLayerTopRowRecovery.karnBefore_snoc old
                (fun hf => by rw [hshape] at hf; exact hf)
                (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                rfl hent (fun _ _ h0 => nomatch h0))
              (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old
                (fun hf => by rw [hshape] at hf; exact hf) (by rw [hshape])
                (by rw [hent]; exact congrArg RtoState.estimate (snoc_lowerDeferred_observers inc.agreed (entries inc.log)
                  s.clock.val (UInt32.ofNat row.send.una.val) syn).2.1))
              (fun old => TcpLayerTopRowRecovery.lastSendLe_of_same old
                (fun hf => by rw [hshape] at hf; exact hf) (by rw [hshape])
                (by unfold TcpLayerTopRowRecovery.lastTextSendAt
                    rw [hent, (snoc_lowerDeferred_observers inc.agreed (entries inc.log)
                      s.clock.val (UInt32.ofNat row.send.una.val) syn).1]))
              (fun old => TcpLayerTopRowRecovery.karnAfter_snoc old
                (fun hf => by rw [hshape] at hf; exact hf)
                (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                rfl hent (fun _ _ h0 => nomatch h0))
              (fun old =>
                have issUna : row.send.iss.val ≤ row.send.una.val :=
                  (hold.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
                TcpLayerTopRowRecovery.DeferredOriginRowInv.lowerDeferred (row := row)
                  (rto := armRto) old.syn_prefix_sync
                  ⟨hlive, hnotLis, hnotTw⟩ hst_arm (by rw [hshape]) huna hfh_arm
                  (by rw [hshape]) (by rw [hshape]; exact armDeadline)
                  hnoFlight hnoDef rfl hent
                  (TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss hrm hft issUna
                    huna htrace)
                  (fun hsyn => TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero
                    hrm hft hnotTw issUna huna hsyn))
              (fun _ => by
                intro _ _ hs
                rw [hshape] at hs ⊢
                dsimp only at hs ⊢
                apply UScalar.eq_of_val_eq
                rw [armDeadline, hs]
                omega)
              (by rw [hshape])
          · refine
              { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_same reads0.ka_off_probes
                  hst_arm (by rw [hshape]) (by rw [hshape])
                tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_not_tw (by rw [hst_arm]; exact hnotTw)
                ecn_off_quiet := TcpLayerTopRowReads.ecnOffQuiet_of_same reads0.ecn_off_quiet
                  hst_arm (by rw [hshape]) (by rw [hshape])
                ecn_may_mark := TcpLayerTopRowReads.ecnMayMark_of_mono reads0.ecn_may_mark
                  hst_arm (by rw [hshape])
                  (TcpLayerTopRowReads.ecnMayMarkReady_of_same hst_arm (by rw [hshape]) (by rw [hshape]))
                  (by rw [hproto]; exact id)
                tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_not_tw (by rw [hst_arm]; exact hnotTw)
                challenge_sync := by
                  rw [hent]
                  exact TcpLayerTopRowReads.challengeSync_of_append reads0.challenge_sync
                    hst_arm (by rw [hnow_arm]) (by rw [hshape])
                syn_sent := fun hss => by
                  have hss0 : row.state = .SynSent := by rw [hst_arm] at hss; exact hss
                  have huna_iss : row.send.una = row.send.iss :=
                    (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inl hss0)
                  have hps : armed.retrans.probe_since = row.retrans.probe_since := by
                    rw [hshape]; simp [huna_iss]
                  exact TcpLayerTopRowReads.synSent_of_same reads0.syn_sent hst_arm
                    (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                    (by rw [hshape]) (by rw [hshape]) (by rw [hproto]; exact id)
                    (by rw [hshape]) (by rw [hshape]) (by rw [hnow_arm]) (by rw [hshape])
                    (by rw [hshape]) (by rw [hshape]) (by rw [hproto]; exact id)
                    (by rw [hshape]) hps
                    (fun o => TcpLayerTopRowReads.ourSynIss_of_same o (by rw [hshape]) (by rw [hshape]) (by rw [hproto]))
                    (by rw [hshape]) (by rw [hshape])
                    (fun h => by rw [hshape]; exact h)
                    (fun _ hlt => by
                      -- the deferral needs SND.MAX = SND.UNA, and SYN-SENT has SND.UNA = ISS
                      rw [hshape] at hlt
                      change row.send.iss.val < row.send.max.val at hlt
                      have e1 := congrArg UScalar.val huna
                      have e2 := congrArg UScalar.val huna_iss
                      omega) (fun h => by rw [hshape]; exact h)
                    (fun _ h => by rw [hshape]; exact h) hss
                probe_sync := TcpLayerTopRowReads.probeSync_of_same reads0.probe_sync
                  hst_arm (by rw [hshape]) (by rw [hshape])
                  (by unfold TcpLayerTopRowReads.effProbeAny; rw [hproto])
                crossing_taken := TcpLayerTopRowReads.crossingTaken_of_same reads0.crossing_taken
                  hst_arm (by rw [hshape]) (by rw [hproto]) (by rw [hproto]; exact id)
                crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_same reads0.crossing_awaited
                  hst_arm (by rw [hshape]) (by rw [hproto]) (by rw [hproto]; exact id)
                unsent_wnd := TcpLayerTopRowReads.unsentWnd_of_same reads0.unsent_wnd
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                unsent_crossing := TcpLayerTopRowReads.unsentCrossing_of_same reads0.unsent_crossing
                  hst_arm (by rw [hshape]) (by rw [hshape])
                awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_same reads0.awaited_syns
                  hst_arm (by rw [hshape]) (by rw [hproto])
                  (fun ⟨p1, p2⟩ => ⟨TcpLayerTopRowReads.peerSynIrs_of_same p1 (by rw [hshape]) (by rw [hproto]),
                    TcpLayerTopRowReads.ourSynIss_of_same p2 (by rw [hshape]) (by rw [hshape]) (by rw [hproto])⟩)
                reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_same reads0.reopened_settled
                  hst_arm (by rw [hshape]) (by rw [hshape])
                fin_ack_owed := TcpLayerTopRowReads.finAckOwed_of_same reads0.fin_ack_owed
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape]; exact id)
                awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_same reads0.awaited_fresh hst_arm
                  (by rw [hshape]) (by rw [hshape])
                  (by unfold TcpLayerUser.connSynTimestampOffer; rw [hshape]) (by rw [hshape])
                  (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (by rw [hnow_arm]) (by rw [hproto]) (by intro t; rw [hproto])
                  (by rw [hproto]) (by rw [hproto])
                synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_same reads0.synrecv_max
                  hst_arm (by rw [hshape]) (by rw [hshape])
                awaited_open := TcpLayerTopRowReads.awaitedOpen_of_same reads0.awaited_open
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (fun h => by rw [hproto]; exact h)
                awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_same reads0.awaited_quiet hst_arm
                  (by rw [hshape]) (by rw [hproto]) (by rw [hshape]) (by rw [hproto])
                syn_unseen := TcpLayerTopRowReads.synUnseen_of_same reads0.syn_unseen hst_arm
                  (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                synack_head := TcpLayerTopRowReads.synackHead_of_log reads0.synack_head hst_arm rfl
                  hproto
                shift_off := TcpLayerTopRowReads.shiftOff_of_same reads0.shift_off hst_arm
                  (by rw [hshape]) (by rw [hshape])
                recv_fin_state := TcpLayerTopRowReads.recvFinState_of_same reads0.recv_fin_state
                  hst_arm (by rw [hshape])
                closing_no_text := TcpLayerTopRowReads.closingNoText_of_same reads0.closing_no_text
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                synack_ack := TcpLayerTopRowReads.synAckAck_of_same reads0.synack_ack hst_arm rfl
                  hproto (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                seat_reads := TcpLayerTopRowReads.seatReads_of_armed reads0.seat_reads hst_arm
                  (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) hseated
                syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_same reads0.syn_recv_fresh
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (by rw [hshape]) (by rw [hshape])
                rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hshape]; exact huna)
                syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_same reads0.syn_recv_lost
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (by rw [hshape]) (by rw [hproto]) (by rw [hproto])
                fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_same reads0.fw1_syn_cong
                  hst_arm (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
                  (by rw [hproto]) (by rw [hproto]) }
          · exact path0.of_append (TcpLayerTopRowPath.RowPathCong.same_state hst_arm)
              (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
              hent (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
          · exact sack0.of_append (fun hf => by rw [hst_arm] at hf; exact hf)
              (by rw [hshape]) rfl hent
              (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
              (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
              (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        have hlast_arm : LastRecords (runsLaw laws) armed (cs' nm) := by
          have oldLast := hRec at_ row hslot
          rw [hcs_nm] at oldLast
          simp only [cs', ↓reduceIte]
          exact LastRecords.snoc hrec_armed
            (oldLast.saved.of_snoc
              (ReopenKept.of_same hst_arm (by rw [hshape]) (by rw [hnow_arm])))
        have hact_back_slot : ∀ c0, TcpLayerTopTimersTickSlot.ActiveAt laws cs' (l ++ [ev_ld]) at_ armed c0 →
            c0 = inc' ∧ TcpLayerTopTimersTickSlot.ActiveAt laws cs l at_ row inc := by
          intro c0 ⟨_, hlast0, _⟩
          rw [hid_arm] at hlast0; simp only [cs', nm, ↓reduceIte, List.getLast?_concat, Option.some.injEq] at hlast0
          subst hlast0
          exact ⟨rfl, hlive, hlast, hrm⟩
        have hslotInv_arm : TcpLayerTopTimersTickSlot.SlotInv laws config key cs' (l ++ [ev_ld])
            s_arm.clock s_arm.reports_owed s_arm.advice_owed at_ armed :=
          { row_now_le := by rw [hnow_arm]; exact hold.row_now_le
            row_ecn_hold_clock := by
              intro four live held far
              rw [hshape] at held far
              change row.ecn.timer_hold = true at held
              change deadline = seq.FAR at far
              exact hold.row_ecn_hold_clock (hst_arm ▸ four) (hst_arm ▸ live) held
                ((heldDeadline held).symm.trans far)
            reports_owed_sound := by rw [hshape]; exact hold.reports_owed_sound
            advice_owed_sound := by rw [hshape]; exact hold.advice_owed_sound
            cold_mask_sound := by
              rw [hshape]
              refine ⟨hold.cold_mask_sound.1, fun hrx => hold.cold_mask_sound.2 ?_⟩
              unfold coldRx at hrx ⊢
              cases row.retrans.r1_advised
              · exact hrx
              · simp [Bool.or_true, Bool.true_or]
            live_no_reset := by rw [hshape]; exact hold.live_no_reset
            live_no_close_report := by rw [hshape]; exact hold.live_no_close_report
            est_fin_none := by rw [hshape]; exact hold.est_fin_none
            est_recv_fin := by rw [hshape]; exact hold.est_recv_fin
            rx_shift_eq := by rw [hshape]; exact hold.rx_shift_eq
            retrans_limits_wf := by rw [hshape]; exact hold.retrans_limits_wf
            syn_una_iss_sync := by rw [hshape]; exact hold.syn_una_iss_sync
            ts_offset_sync := by rw [hshape]; exact hold.ts_offset_sync
            receive_shift_sync := by rw [hshape]; exact hold.receive_shift_sync
            pre_sync_clean := by rw [hshape]; exact hold.pre_sync_clean
            send_max_le_buf := by rw [hshape]; exact hold.send_max_le_buf
            slot_wf := by
              have hwf := hold.slot_wf
              refine ⟨by rw [hshape]; exact hwf.1, by rw [hshape]; exact hwf.2.1,
                by rw [hshape]; exact hwf.2.2.1, by rw [hshape]; exact hwf.2.2.2.1,
                by rw [hshape]; exact hwf.2.2.2.2.1, by rw [hshape]; exact hwf.2.2.2.2.2.1,
                by rw [hshape]; exact hwf.2.2.2.2.2.2.1, by rw [hshape]; exact hwf.2.2.2.2.2.2.2.1,
                by rw [hshape]; exact hwf.2.2.2.2.2.2.2.2.1, by rw [hshape]; exact hwf.2.2.2.2.2.2.2.2.2.1,
                by rw [hshape]; exact hwf.2.2.2.2.2.2.2.2.2.2.1, by rw [hshape]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.1,
                by rw [hshape]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun hcl => absurd (hst_arm ▸ hcl) hlive,
                fun hli => absurd (hst_arm ▸ hli) hnotLis, fun _ => ?_⟩
              obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, _⟩ :=
                hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              refine ⟨by rw [hshape]; exact a1, by rw [hshape]; exact a2, by rw [hshape]; exact a3,
                by rw [hshape]; exact a4, by rw [hshape]; exact a5, by rw [hshape]; exact a6,
                by rw [hshape]; exact a7, by rw [hshape]; exact a8, by rw [hshape]; exact a9,
                by rw [hshape]; exact a10, by rw [hshape]; exact a11, by rw [hshape]; exact a12,
                by rw [hshape]; exact a13, by rw [hshape]; exact a14, by rw [hshape]; exact a15,
                by rw [hshape]; exact a16, by rw [hshape]; exact a17, by rw [hshape]; exact a18,
                by rw [hshape]; exact a19, by rw [hshape]; exact a20, by rw [hshape]; exact a21,
                by rw [hshape, hnow_eq], by rw [hshape]; exact a23, by rw [hshape]; exact a24,
                by rw [hshape]; exact a25, by rw [hshape]; exact a26, by rw [hshape]; exact a27,
                by rw [hshape]; exact a28, ?_, inc', ?_, by rw [hid_arm]; exact hrm',
                by rw [hgen_arm]; exact hgen_pos⟩
              · rw [hshape]; dsimp only
                split
                · split
                  · exact Or.inr (by rw [hnow_eq])
                  · exact a29
                · exact a29
              · rw [hid_arm]; simp [cs', nm]
            reopen_saved_sync := fun c0 ha hftw => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ :=
                hold.reopen_saved_sync inc ha0 (by rw [hshape] at hftw; exact hftw)
              have hpre_eq : init = pre ++ [prev] := by
                have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by rw [← hcs_nm, hcs_eq]; simp
                exact (List.append_inj' h1 rfl).1
              refine ⟨by rw [hst_arm]; exact r1, r2, sv, pre, prev, by rw [hshape]; exact hsv,
                by rw [hid_arm]; simp [cs', nm, hpre_eq], ?_⟩
              have hbody' : TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
                  row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length row.now.val := by
                have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnag', hcub', hr2', hut', hka', hrep', hds', httl', _, _⟩ :=
                  snoc_lowerDeferred_observers inc.agreed (entries inc.log) s.clock.val (UInt32.ofNat row.send.una.val) syn
                unfold TcpLayerTopTimersTickSlot.ReopenBody at hbody ⊢
                simpa only [hent, hnag', hcub', hr2', hut', hka', hrep', hds', httl'] using hbody
              simpa [hshape] using hbody'
            rto_floor := fun _ _ _ => by
              have hmin : 1000 ≤ row.rtt.rto.val :=
                (hold.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              refine ⟨s.clock.val, by rw [hnow_arm, hnow_eq], ?_⟩
              rw [hshape]
              simp only [max_eq_right hmin]
              rw [hdl_val]
              split
              · rw [hfar]
                exact min_le_right _ _
              · exact le_rfl
            persist_floor := fun c0 ha hne => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hshape] at hne ⊢; exact hold.persist_floor inc ha0 hne
            persist_at_una := fun c0 ha => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              simpa [PersistWake, hshape] using hold.persist_at_una inc ha0
            time_wait_exact := fun _ _ htw => absurd (hst_arm ▸ htw) hnotTw
            time_wait_only := by rw [hshape]; exact hold.time_wait_only
            user_timeout_valid := by rw [hshape]; exact hold.user_timeout_valid
            idle_positive_and_eligible := by rw [hshape]; exact hold.idle_positive_and_eligible
            idle_deadlines_exact := by rw [hshape]; exact hold.idle_deadlines_exact
            rtt_min_floor := by rw [hshape]; exact hold.rtt_min_floor
            timers_wake_eq := by rw [hshape]; exact hwake_val
            owed_conn_replies := fun c0 ha hne => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hproto] at hne; rw [hshape]; exact hold.owed_conn_replies inc ha0 hne
            active_open_syn_due := fun c0 ha hss hnx => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hshape] at hss hnx ⊢
              rcases hold.active_open_syn_due inc ha0 hss hnx with d1 | ⟨hlt, _⟩
              · exact Or.inl d1
              · rw [huna] at hlt; exact absurd hlt (Nat.lt_irrefl _)
            ack_deadline_armed := fun c0 idx rx ha hrx hna hno => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hproto] at hrx hna hno
              obtain ⟨c1, c2, c3, c4⟩ := hold.ack_deadline_armed inc idx rx ha0 hrx hna hno
              refine ⟨by rw [hst_arm]; exact c1, by rw [hst_arm]; exact c2, by rw [hst_arm]; exact c3, ?_⟩
              rcases c4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
              · exact Or.inl (by rw [hshape]; exact d1)
              · exact Or.inr (Or.inl ⟨by rw [hshape]; exact d2a, by rw [hshape]; exact d2b,
                  by rw [hid_arm]; exact d2c.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) id⟩)
              · exact Or.inr (Or.inr (by rw [hshape]; exact d3))
            unacked_rto_armed := fun c0 t0 ha ht0 => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hproto] at ht0; rw [hnoFlight] at ht0; cases ht0
            zwp_armed := fun c0 b ha hpw hbuf => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hproto] at hpw
              have hwf4 := hold.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              have hnm : row.send.next.val ≤ row.send.max.val := hwf4.2.2.2.1
              refine ⟨fun heq => ?_, fun hlt => ?_⟩
              · rw [hshape] at heq hbuf ⊢
                rcases (hold.zwp_armed inc b ha0 hpw hbuf).1 heq with d1 | d2 | ⟨hlt, _⟩ | d4
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · rw [huna] at hlt; exact absurd hlt (Nat.lt_irrefl _)
                · exact Or.inr (Or.inr (Or.inr d4))
              · rw [hshape] at hlt; rw [huna] at hlt
                change row.send.max.val < row.send.next.val at hlt; omega
            fin_queued_ready := fun c0 ha h1 h2 h3 => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hshape] at h1 h2 h3 ⊢; exact hold.fin_queued_ready inc ha0 h1 h2 h3
            fin_queued_progress := fun c0 ha hf => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hshape] at hf ⊢; exact hold.fin_queued_progress inc ha0 hf
            unsent_progress := fun c0 ha hft' hns hbuf hu => by
              obtain ⟨rfl, ha0⟩ := hact_back_slot c0 ha
              rw [hshape] at hft' hns hbuf hu ⊢; exact hold.unsent_progress inc ha0 hft' hns hbuf hu
            pending_reset_tracked := by rw [hshape]; exact hold.pending_reset_tracked
            pending_report_pullable := fun _ ha hno => absurd ha.2.2.no_pending_obl hno }
        refine ⟨cs', inc', hR', fun n hn => by simp [cs', nm, hn], fun c hc => ?_,
          hRows.reopen_no_syn_data nm hrm.in_names inc hinc_mem,
          fun hns => by
            have hns0 : nextStart inc.toConn = .listen := by
              unfold nextStart Conn.proto at hns ⊢
              rw [show proj (entries inc'.log) = proj (entries inc.log) from hproto] at hns
              exact hns
            have hsp := hRows.listen_start_clean nm hrm.in_names inc hinc_mem hns0
            rw [Uniq.startPrefix_proj_eq_takeWhile] at hsp ⊢
            rw [show proj (entries inc'.log) = proj (entries inc.log) from hproto]
            exact hsp,
          fun hcs_f => by rw [hproto] at hcs_f ⊢; exact hRows.all_syns_ws nm hrm.in_names inc hinc_mem hcs_f,
          hslotInv_arm, fun hcl => absurd (hst_arm ▸ hcl) hlive, fun _ => hrm',
          ⟨⟨init, inc, hcs_nm, rfl, hproto, hrm.not_ended⟩, by rw [hid_arm]; exact hlast_arm⟩⟩
        · simp only [cs', nm, ↓reduceIte, List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact Or.inl (by rw [hcs_nm, List.dropLast_concat]; exact hc)
          · exact Or.inr rfl)
    have hFB_plus := rel_of_slot_update_log_plus hFB hRec hslot hup
    obtain ⟨hRel_arm, cs_arm, hR_arm, hRows_arm, hNB_arm, hDue_arm, -, ⟨init, inc,
      hcs_nm, hcs_arm_eq, hproto_eq, hnot_ended⟩⟩ := hFB_plus
    have hPlus_arm : TcpTopInvPlus mem laws config key s_arm (l ++ [ev_ld]) h :=
      ⟨hRel_arm.kept, hRel_arm.clock_inv, hRel_arm.host_queue,
        ⟨cs_arm, hR_arm, hRows_arm, hNB_arm, hDue_arm⟩, hRel_arm.no_wire_close, hRel_arm.open_first⟩
    have hAt_ld : (tcpHostForm config.receive_bytes key).At s.clock.val [ev_ld] := by
      intro e he t0 ht0
      rw [List.mem_singleton] at he; subst he
      simp only [ev_ld, tg, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        Ev.time, Entry.time, Option.some.injEq] at ht0
      exact ht0.symm
    have hOn_ld : OnTime (tcpHostForm config.receive_bytes key) l [ev_ld] s.clock.val s.clock.val := by
      have hclk_l : (tcpHostForm config.receive_bytes key).clock l now = s.clock.val := by
        have h1 : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
          change max now.val ((tcpHostForm config.receive_bytes key).latest l) = _
          rw [H.clock_inv.clock_eq]
        rw [h1, ← TcpLayerTopTimersChosen.effNow_val, heff_eq]
      have hnm_in : nm ∈ names (toHostLog l) := by
        obtain ⟨inc0, hlast0, hrm0, _⟩ :=
          ((hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact hrm0.in_names
      subst hcs_arm_eq
      have hot := TcpLayerTopDataRelOnTime.onTime_snoc_entry_step (now := now)
        hproto_eq hclk_l.symm hnm_in hcs_nm H.clock_inv hR hRows hnot_ended
        hRel_arm.clock_inv hRel_arm.host_queue hR_arm hRows_arm.1
      dsimp only at hot
      rw [hclk_l] at hot
      exact hot
    exact ⟨hPlus_arm, hAt_ld, hOn_ld, heff_eq, hfh_arm, hnow_arm, hst_arm, hid_arm⟩

/-- **Field 5 (`deferred_row_plus`) — UNIFIED `Layer.deferred` on `Prepared.Row at_`**
handling BOTH unarmed rows (`canArmDeferredFirst = false`, emitting `[.deferred t nm]`)
and freshly armed rows (`canArmDeferredFirst = true`, emitting `[.host (.conn nm ... .lowerDeferred ...), .deferred t nm]`
and preserving `RowRecovery.handoff_sync` via `RowRecovery.lowerDeferred`). -/
theorem deferred_row_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = .Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (TcpLayerTopTimersChosen.effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = TcpLayerTopTimersChosen.effNow s now)
    (hseated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  by_cases hcan : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true
  · obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows at_
    obtain ⟨n, hn, hat_lt, hrow_at⟩ := hslot
    have ho_eq : o = some row := ok_inj (ho.symm.trans hrow_at)
    subst ho_eq
    obtain ⟨armed, harm, _⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s.built.plan (TcpLayerTopTimersChosen.effNow s now)
    obtain ⟨hPlus_arm, hAt_ld, hOn_ld, heff_eq, hfh_arm, hnow_arm, hst_arm, hid_arm⟩ :=
      deferred_row_arm_step_plus now at_ row armed back H ⟨n, hn, hat_lt, hrow_at⟩ hmut
        preparedClock hcan harm hseated
    let nm := slotRecordId at_ row
    let syn := decide (row.send.una = row.send.iss)
    let ev_ld : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.lowerDeferred s.clock.val (UInt32.ofNat row.send.una.val) syn)⟩)
    let s_arm : Tcp M Bf Rn Rw Ow := { s with rows := back (some armed) }
    obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s.rows at_ row back hmut armed
    have hslot_arm : SlotSome mem s_arm at_ armed :=
      ⟨n, hcnt1.trans hn, hat_lt, by show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some armed)) at_ = _; rw [hrow1 at_]; simp⟩
    have hunarmed_arm : TcpLayerTopTimersChosen.canArmDeferredFirst armed s_arm.built.plan = false := by
      simp [TcpLayerTopTimersChosen.canArmDeferredFirst, hfh_arm]
    have hclk_l : (tcpHostForm config.receive_bytes key).clock l now = s.clock.val := by
      change max now.val ((tcpHostForm config.receive_bytes key).latest l) = _
      rw [← H.clock_inv.clock_eq, ← TcpLayerTopTimersChosen.effNow_val, heff_eq]
    have hclk_ld : (tcpHostForm config.receive_bytes key).clock (l ++ [ev_ld]) now = s.clock.val := by
      change max now.val ((tcpHostForm config.receive_bytes key).latest (l ++ [ev_ld])) = _
      rw [← hPlus_arm.clock_inv.clock_eq]
      change max now.val s.clock.val = s.clock.val
      rw [← TcpLayerTopTimersChosen.effNow_val, heff_eq]
    obtain ⟨s''_arm, es_def, hdef_arm, hPlus_arm2, hAt_def, hOn_def, hes_def, -, hslot_arm2⟩ :=
      deferred_row_unarmed_plus now at_ armed hPlus_arm hp hslot_arm (hst_arm ▸ hlive)
        (by rw [hnow_arm]; exact preparedClock) hdef_at hunarmed_arm
    -- Now compare `s''` (actual `Layer.deferred s now`) with `s''_arm` via `TcpObsEq`:
    obtain ⟨t', turn', hdef_s, hcnt', -, hread'⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s now at_ row armed n hp hn hat_lt hrow_at harm
    have harm_noop : output.Conn.arm_deferred_first
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        armed s_arm.built.plan (TcpLayerTopTimersChosen.effNow s_arm now) = ok armed := by
      rw [TcpLayerTopTimersChosen.arm_deferred_first_spec, hunarmed_arm]; rfl
    obtain ⟨t'_arm, turn'_arm, hdef_s_arm, hcnt'_arm, -, hread'_arm⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s_arm now at_ armed armed n hp
        (hcnt1.trans hn) hat_lt (slotSome_row hslot_arm) harm_noop
    change Tcp.deferred_chosen mem s_arm now = ok s''_arm at hdef_arm
    rw [hdef_s_arm] at hdef_arm
    obtain rfl := ok_inj hdef_arm
    have hstep_eq : TcpLayerTopTimersChosen.stepped s now = s := by
      unfold TcpLayerTopTimersChosen.stepped
      have hnotgt : ¬ (s.clock < now) := by
        have : max now.val s.clock.val = s.clock.val := by rw [← TcpLayerTopTimersChosen.effNow_val, heff_eq]
        intro hgt; scalar_tac
      simp [hnotgt]
    have hstep_arm_eq : TcpLayerTopTimersChosen.stepped s_arm now = s_arm := by
      unfold TcpLayerTopTimersChosen.stepped
      have hnotgt : ¬ (s_arm.clock < now) := by
        have : max now.val s.clock.val = s.clock.val := by rw [← TcpLayerTopTimersChosen.effNow_val, heff_eq]
        intro hgt; change s.clock.val < now.val at hgt; omega
      simp [hnotgt]
    have heff_arm_eq : TcpLayerTopTimersChosen.effNow ({ s with rows := back (some armed) } : Tcp M Bf Rn Rw Ow) now = s.clock := heff_eq
    have hturn_eq : turn' = turn'_arm := by
      have h1 : Tcp.deferred_chosen mem s now = _ := hdef_s
      have h2 : Tcp.deferred_chosen mem s_arm now = _ := hdef_s_arm
      unfold Tcp.deferred_chosen at h1 h2
      rw [TcpLayerTopTimersChosen.step_clock_eq, hstep_eq] at h1
      rw [TcpLayerTopTimersChosen.step_clock_eq, hstep_arm_eq] at h2
      simp only [bind_ok, hp, s_arm, uncurry_apply_pair] at h1 h2
      change (do
        let (o, row_mut_back) ← mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_
        _) = _ at h1
      change (do
        let (o, row_mut_back) ← mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some armed)) at_
        _) = _ at h2
      obtain ⟨⟨o1, b1⟩, hm1, h1⟩ := bind_ok_inv h1
      obtain ⟨⟨o2, b2⟩, hm2, h2⟩ := bind_ok_inv h2
      have ho1 : o1 = some row := by
        rw [hmut] at hm1; exact (Prod.mk.inj (ok_inj hm1)).1.symm
      have ho2 : o2 = some armed := by
        obtain ⟨o3, b3, hr3, hm3⟩ := laws.rows.1 (back (some armed)) at_
        rw [hm3] at hm2
        have := (Prod.mk.inj (ok_inj hm2)).1
        rw [← this]
        exact ok_inj (hr3.symm.trans (slotSome_row hslot_arm))
      subst ho1; subst ho2
      simp only [uncurry_apply_pair, lift, bind_ok] at h1 h2
      rw [heff_eq] at harm h1
      rw [harm, bind_ok] at h1
      have harm_noop' : output.Conn.arm_deferred_first
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          armed s.built.plan s.clock = ok armed := by
        have heff_s_arm : TcpLayerTopTimersChosen.effNow s_arm now = s.clock := heff_eq
        rw [heff_s_arm] at harm_noop
        exact harm_noop
      have heff_s_arm2 : TcpLayerTopTimersChosen.effNow
          ({ rows := back (some armed), owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
             key := s.key, turn := s.turn, prepared := .Row at_, built := s.built, reports_owed := s.reports_owed,
             advice_owed := s.advice_owed, deferred_mask := s.deferred_mask, deferred_at := s.deferred_at,
             clock := s.clock, link_mtu := s.link_mtu } : Tcp M Bf Rn Rw Ow) now = s.clock := heff_eq
      rw [heff_s_arm2, harm_noop', bind_ok] at h2
      simp only [bind_ok, uncurry_apply_pair] at h1 h2
      obtain ⟨a1, ha1, h1⟩ := bind_ok_inv h1
      obtain ⟨a2, ha2, h2⟩ := bind_ok_inv h2
      rw [ha1] at ha2; obtain rfl := ok_inj ha2
      obtain ⟨n1, hn1, h1⟩ := bind_ok_inv h1
      obtain ⟨n2, hn2, h2⟩ := bind_ok_inv h2
      have hn1_eq : n1 = n := ok_inj (hn1.symm.trans (by
        have h1' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, b1) := hm1
        rw [(laws.rows.2.1 s.rows at_ row b1 h1' _).1]; exact hn))
      have hn2_eq : n2 = n := ok_inj (hn2.symm.trans (by
        have h2' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some armed)) at_ = ok (some armed, b2) := hm2
        rw [(laws.rows.2.1 (back (some armed)) at_ armed b2 h2' _).1, hcnt1]; exact hn))
      subst n1; subst n2
      by_cases hlt_an : a1 < n <;> simp only [hlt_an, ↓reduceIte] at h1 h2
      · have hturn_eq1 := congrArg Tcp.turn (ok_inj h1)
        have hturn_eq2 := congrArg Tcp.turn (ok_inj h2)
        exact hturn_eq1.symm.trans hturn_eq2
      · have hturn_eq1 := congrArg Tcp.turn (ok_inj h1)
        have hturn_eq2 := congrArg Tcp.turn (ok_inj h2)
        exact hturn_eq1.symm.trans hturn_eq2
    let s'' : Tcp M Bf Rn Rw Ow :=
      { TcpLayerTopTimersChosen.stepped s now with
        rows := t', turn := turn', prepared := .Nothing,
        deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
        deferred_at := TcpLayerTopTimersChosen.effNow s now }
    let s''_arm0 : Tcp M Bf Rn Rw Ow :=
      { TcpLayerTopTimersChosen.stepped s_arm now with
        rows := t'_arm, turn := turn'_arm, prepared := .Nothing,
        deferred_mask := s_arm.deferred_mask ||| DEFERRED_ROWS,
        deferred_at := TcpLayerTopTimersChosen.effNow s_arm now }
    have hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem s'' s''_arm0 := by
      refine ⟨by dsimp only [s'', s''_arm0]; rw [hstep_eq, hstep_arm_eq, hturn_eq]; rfl,
        hcnt'.trans hcnt'_arm.symm, fun j => ?_⟩
      show mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t'_arm j
      rw [hread' j, hread'_arm j]
      by_cases hj : j = at_
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        have h1j := hrow1 j
        simp only [hj, ↓reduceIte] at h1j
        exact h1j.symm
    obtain ⟨cs_f, hR_f, hRows_f, hNB_f, hDue_f⟩ := hPlus_arm2.witness
    obtain ⟨hRel_f, hRows_f', hNB_f', hDue_f'⟩ :=
      tcpTopRel_of_obsEq_with_records_plus hobs hPlus_arm2.toRel hR_f hRows_f hNB_f hDue_f
    have hPlus_f : TcpTopInvPlus mem laws config key s'' (l ++ [ev_ld, .deferred s.clock.val nm]) h := by
      have h1 : TcpTopInvPlus mem laws config key s'' (l ++ [ev_ld] ++ es_def) h :=
        ⟨hRel_f.kept, hRel_f.clock_inv, hRel_f.host_queue, ⟨cs_f, hR_f, hRows_f', hNB_f', hDue_f'⟩,
          hRel_f.no_wire_close, hRel_f.open_first⟩
      simpa [hes_def, heff_arm_eq, hid_arm, nm, List.append_assoc] using h1
    refine ⟨s'', [ev_ld, .deferred s.clock.val nm], hdef_s, hPlus_f, ?_, ?_⟩
    · intro e he t0 ht0
      rw [hclk_l]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hAt_ld ev_ld (List.mem_singleton_self _) t0 ht0
      · cases ht0; rfl
    · intro hrec
      rw [hclk_l] at hrec ⊢
      have hrec1 := hOn_ld hrec
      have hrec2 := hOn_def (by rw [hclk_ld]; exact hrec1)
      rw [hclk_ld] at hrec2
      simpa [hes_def, heff_arm_eq, hid_arm, nm, List.append_assoc] using hrec2
  · have hfalse : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = false :=
      Bool.eq_false_iff.mpr hcan
    obtain ⟨s'', es, hdef, hPlus, hAt, hOn, _, _, _⟩ :=
      deferred_row_unarmed_plus now at_ row H hp hslot hlive preparedClock hdef_at hfalse
    exact ⟨s'', es, hdef, hPlus, hAt, hOn⟩

/-- **Field 5 (`timerRowDeferred_live_plus`)**: exact `TcpTopInvPlus` twin of
`TcpLayerTopTimersRowDeferred.timerRowDeferred_live`. -/
theorem timerRowDeferred_live_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, hseat⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel prep selected
  exact deferred_row_plus now at_ row H' selected hslot hlive hclk_le hdef_at hseat

/-- Same-host-log lift for `Layer.deferred` when `s'.prepared` is `.Nothing` or `.Reset`
(or an unarmed `.Row`), for any host-log-neutral suffix `es'`. -/
theorem deferred_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (H : TcpTopInvPlus mem laws config key s' l' h)
    (hdef : (tcpTakes mem).LayerInst.deferred s' now = ok s'')
    (hRel'' : TcpTopRel mem laws config key s'' (l' ++ es') h)
    (hno_row_arm : s'.prepared = .Nothing ∨ s'.prepared = .Reset)
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l')) :
    TcpTopInvPlus mem laws config key s'' (l' ++ es') h := by
  have hclk_le : s'.clock.val ≤ (TcpLayerTopTimersChosen.stepped s' now).clock.val := by
    rw [TcpLayerTopTimersChosen.stepped_clock, TcpLayerTopTimersChosen.effNow_val]
    exact Nat.le_max_right _ _
  have hs1_rows : (TcpLayerTopTimersChosen.stepped s' now).rows = s'.rows := by
    unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  rcases hno_row_arm with hp | hp
  · have hdef0 : (tcpTakes mem).LayerInst.deferred s' now = ok (TcpLayerTopTimersChosen.stepped s' now) := by
      show Tcp.deferred_chosen mem s' now = _
      unfold Tcp.deferred_chosen
      rw [TcpLayerTopTimersChosen.step_clock_eq mem s' now, bind_ok]
      have hp1 : (TcpLayerTopTimersChosen.stepped s' now).prepared = .Nothing := by
        unfold TcpLayerTopTimersChosen.stepped; split <;> exact hp
      simp [hp1]
    rw [hdef0] at hdef; obtain rfl := ok_inj hdef
    exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' (by rw [hs1_rows])
      (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
      hsame hclk_le (fun _ _ hx => List.mem_append_left _ hx) hrecBack
  · have hdef0 := TcpLayerTopTimersChosen.deferred_chosen_reset mem s' now hp
    change Tcp.deferred_chosen mem s' now = ok s'' at hdef
    rw [hdef0] at hdef; obtain rfl := ok_inj hdef
    exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' (by rw [hs1_rows])
      (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
      hsame hclk_le (fun _ _ hx => List.mem_append_left _ hx) hrecBack

end Deferred

/-! ## Section 5: `call_status` & `call_set` (EXACT `RecordsPreserved` signatures) -/

section StatusSet

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extra row-record fields preserved by `conn.Conn.apply_setting` (beyond
`SettingPreserves` / `SettingWf`). Kept cleanly modular against `set_timestamps`
via `TcpLayerUser.set_timestamps_readback`. -/
structure SettingRecordsKept {B E : Type} (c c' : conn.Conn B E) : Prop where
  first_handoff : c'.retrans.first_handoff = c.retrans.first_handoff
  probe_seen    : c'.retrans.probe_seen = c.retrans.probe_seen
  chal_window   : c'.challenge.window_ms = c.challenge.window_ms
  chal_count_le : c'.challenge.count.val ≤ c.challenge.count.val
  ka_off_probes : c'.keep_alive_ms = seq.FAR →
    c.keep_alive_ms = seq.FAR ∨ c'.probes_unanswered = 0#u8

private theorem settingRecordsKept_refl {B E : Type} (c : conn.Conn B E) :
    SettingRecordsKept c c :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, fun h => Or.inl h⟩

private theorem settingRecordsKept_trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : SettingRecordsKept a b) (h2 : SettingRecordsKept b c)
    (hprobes_le : c.probes_unanswered.val ≤ b.probes_unanswered.val) :
    SettingRecordsKept a c :=
  ⟨h2.first_handoff.trans h1.first_handoff, h2.probe_seen.trans h1.probe_seen,
   h2.chal_window.trans h1.chal_window, Nat.le_trans h2.chal_count_le h1.chal_count_le,
   fun hc => by
     rcases h2.ka_off_probes hc with hb | h0
     · rcases h1.ka_off_probes hb with ha | h0b
       · exact Or.inl ha
       · exact Or.inr (UScalar.eq_of_val_eq (by rw [h0b] at hprobes_le; exact Nat.eq_zero_of_le_zero hprobes_le))
     · exact Or.inr h0⟩

private theorem settingRecordsKept_arm_after_settle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hrun : (do
      let settled ← alive.Conn.settle_idle bR bM eR eM c
      alive.Conn.arm_idle bR bM eR eM settled) = ok c') :
    SettingRecordsKept c c' ∧ c'.probes_unanswered = c.probes_unanswered ∧
    c'.keep_alive_ms = c.keep_alive_ms := by
  rw [TcpLayerTopHandshakeConnOps.settle_idle_spec, bind_ok] at hrun
  let settled : conn.Conn B E :=
    { c with incarnation := { c.incarnation with
        idle := if (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR then
          conn.Idle.Off else conn.Idle.On } }
  obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM settled hiss
  change alive.Conn.arm_idle bR bM eR eM settled = ok c' at hrun
  rw [harm] at hrun; obtain rfl := ok_inj hrun
  exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩, rfl, rfl⟩

private theorem settingRecordsKept_start_keeping {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hrun : alive.Conn.start_keeping bR bM eR eM c = ok c') :
    SettingRecordsKept c c' ∧ c'.state = c.state ∧ c'.send = c.send ∧
    c'.keep_alive_ms = c.keep_alive_ms := by
  unfold alive.Conn.start_keeping alive.Conn.idle_on at hrun
  cases h : c.incarnation.idle
  · rw [h] at hrun; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
    split at hrun
    · obtain rfl := ok_inj hrun
      exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inr rfl⟩, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj hrun
      exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inr rfl⟩, rfl, rfl, rfl⟩
  · rw [h] at hrun; simp only [bind_ok, ↓reduceIte] at hrun
    obtain rfl := ok_inj hrun
    exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩, rfl, rfl, rfl⟩

private theorem settingRecordsKept_refresh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hrun : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    SettingRecordsKept c c' ∧ c'.probes_unanswered = c.probes_unanswered := by
  obtain ⟨m, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM c
  rw [hm] at hrun; obtain rfl := ok_inj hrun
  exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩, rfl⟩

/-- Every `TcpSetting` variant preserves `SettingRecordsKept`. -/
theorem apply_setting_records_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hset : conn.Conn.apply_setting bR bM eR eM c setting = ok c') :
    SettingRecordsKept c c' := by
  cases setting with
  | Nagle on =>
    cases on
    · unfold conn.Conn.apply_setting user.Conn.set_nagle user.Conn.release_nagle at hset
      cases hst : c.incarnation.state <;> simp only [hst, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte, bind_ok, uncurry_apply_pair] at hset
      all_goals try split at hset
      all_goals obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
    · simp only [conn.Conn.apply_setting, user.Conn.set_nagle, ↓reduceIte, bind_ok] at hset
      obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | R2Ms ms =>
    unfold conn.Conn.apply_setting at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | R1Ms ms =>
    unfold conn.Conn.apply_setting at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_user_timeout at hset
    obtain ⟨c1, hsk, hset⟩ := bind_ok_inv hset
    obtain ⟨hk1, hst1, hsnd1, hka1⟩ := settingRecordsKept_start_keeping bR bM eR eM c c1 hsk
    obtain ⟨v, hcl, -, -⟩ := TcpLayerTopHandshakeRowSpecs.clamp_idle_ms_spec ms
    have hiss1 : HasFourTuple c1.state → c1.send.iss.val ≤ c1.send.una.val := by
      rw [hst1, hsnd1]; exact hiss
    dsimp only at hset
    by_cases h1 : c1.settings.user_timeout_ms = seq.FAR <;>
      by_cases h2 : c1.incarnation.send.max > c1.incarnation.send.una
    all_goals
      simp only [h1, h2, ↓reduceIte, bind_ok, uncurry_apply_pair, hcl] at hset
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] at hset
      all_goals
        obtain ⟨hk2, hp2, hka2⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
          (by simpa [hst] using hiss1) hset
        exact ⟨hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
          hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
          fun hc => (hk1.ka_off_probes (hka1 ▸ hka2.symm.trans hc)).imp id (fun h0 => hp2.trans h0)⟩
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_keep_alive at hset
    obtain ⟨c1, hsk, hset⟩ := bind_ok_inv hset
    obtain ⟨hk1, hst1, hsnd1, hka1⟩ := settingRecordsKept_start_keeping bR bM eR eM c c1 hsk
    obtain ⟨v, hcl, -, hcl_fin⟩ := TcpLayerTopHandshakeRowSpecs.clamp_idle_ms_spec ms
    have hiss1 : HasFourTuple c1.state → c1.send.iss.val ≤ c1.send.una.val := by
      rw [hst1, hsnd1]; exact hiss
    dsimp only at hset
    by_cases h1 : c1.settings.keep_alive_ms = seq.FAR
    · simp only [h1, ↓reduceIte, bind_ok, hcl] at hset
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] at hset <;>
        (obtain ⟨hk2, hp2, -⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
          (by simpa [hst] using hiss1) hset;
         exact ⟨hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
           hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
           fun _ => Or.inr hp2⟩)
    · by_cases h2 : ms = seq.FAR
      · simp only [h1, ↓reduceIte, bind_ok, hcl] at hset
        simp only [h2, ↓reduceIte, bind_ok] at hset
        cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] at hset <;>
          (obtain ⟨hk2, hp2, -⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
            (by simpa [hst] using hiss1) hset;
           exact ⟨hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
             hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
             fun _ => Or.inr hp2⟩)
      · simp only [h1, h2, ↓reduceIte, bind_ok, hcl] at hset
        cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] at hset <;>
          (obtain ⟨hk2, -, hka2⟩ := settingRecordsKept_arm_after_settle bR bM eR eM _ c'
            (by simpa [hst] using hiss1) hset;
           refine ⟨hk2.first_handoff.trans hk1.first_handoff, hk2.probe_seen.trans hk1.probe_seen,
             hk2.chal_window.trans hk1.chal_window, Nat.le_trans hk2.chal_count_le hk1.chal_count_le,
             fun hfar => False.elim ?_⟩;
           have hv : v = seq.FAR := hka2.symm.trans hfar;
           have hfv := hcl_fin h2;
           have hfv2 : v.val = seq.FAR.val := congrArg UScalar.val hv;
           have hfarv : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax];
           have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max_eq, U64.rMax];
           rw [hmaxv] at hfv hfarv;
           split at hfv <;> omega)
  | Reports on =>
    unfold conn.Conn.apply_setting conn.Conn.set_reports at hset
    cases hr : c.settings.reports <;> cases on <;>
      simp only [hr, bind_ok, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hset <;>
      (obtain rfl := ok_inj hset; exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩)
  | Tos v =>
    unfold conn.Conn.apply_setting conn.Conn.set_tos at hset
    simp only [lift, bind_ok] at hset
    obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
    exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩
  | HopLimit hl =>
    unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at hset
    cases hl with
    | Default =>
      obtain ⟨⟨_, c1⟩, h1, h2⟩ := bind_ok_inv hset
      obtain rfl := ok_inj h2
      obtain ⟨c2, hrf, h3⟩ := bind_ok_inv h1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h3)
      obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c2 hrf
      exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩
    | Set v =>
      dsimp only at hset
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok] at hset
        obtain rfl := ok_inj hset; exact settingRecordsKept_refl _
      · simp only [hv, ↓reduceIte] at hset
        obtain ⟨⟨_, c1⟩, h1, h2⟩ := bind_ok_inv hset
        obtain rfl := ok_inj h2
        obtain ⟨c2, hrf, h3⟩ := bind_ok_inv h1
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h3)
        obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c2 hrf
        exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩
  | Timestamps on =>
    unfold conn.Conn.apply_setting at hset
    dsimp only at hset
    rw [TcpLayerUser.set_timestamps_readback] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | Ecn on =>
    rw [TcpLayerTopHandshakeRowSpecs.apply_setting_ecn_readback] at hset
    dsimp only at hset
    cases hst : c.incarnation.state with
    | Closed | Listen =>
      simp only [hst, ↓reduceIte] at hset
      obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
      exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩
    | SynSent =>
      simp only [hst] at hset
      by_cases hm : c.incarnation.send.max = c.incarnation.send.iss
      · simp only [hm, decide_true, ↓reduceIte] at hset
        obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset
        exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hset
        obtain rfl := ok_inj hset
        exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hset
      obtain rfl := ok_inj hset
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | AckDelayMs ms =>
    rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_ackDelay_readback bR bM eR eM c ms).1] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩
  | Cubic on =>
    unfold conn.Conn.apply_setting conn.Conn.set_congestion_control at hset
    cases on <;> simp only [Bool.false_eq_true, ↓reduceIte] at hset <;>
      (obtain ⟨hk, -⟩ := settingRecordsKept_refresh bR bM eR eM _ c' hset;
       exact ⟨hk.first_handoff, hk.probe_seen, hk.chal_window, hk.chal_count_le, hk.ka_off_probes⟩)
  | ChallengeAckLimit limit =>
    have hf := TcpLayerTopHandshakeRowSpecs.apply_setting_challengeLimit_readback bR bM eR eM c limit
    rw [hf.1] at hset; obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, by rw [hf.2]; exact Nat.min_le_left _ _, fun h => Or.inl h⟩
  | ChallengeAckIntervalMs ms =>
    rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeInterval_readback bR bM eR eM c ms).1] at hset
    obtain rfl := ok_inj hset
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0⟩

/-- Carry `RowRecords` across a `STATUS` or `SET` row transition (`RowStepOk` +
`SettingRecordsKept`) appending `.user t uc` (`IsStatusOrSetting uc`). -/
theorem rowRecords_of_rowStepOk {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {uc : UserCall}
    (h : RowRecords lwE row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (hkept : SettingRecordsKept row row')
    (hnow_ge : row.now.val ≤ row'.now.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hagreed : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.user t uc]) :
    RowRecords lwE row' inc' := by
  have hpres := hstep.preserves
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hquiet_e : TcpLayerTopRowRecovery.Quiet (Entry.user (Message := Msg) t uc) :=
    ⟨Or.inl (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
     fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc]
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } := by
    exact congrArg (fun cold : conn.SendCold =>
      { cold with active_ts_offer := row'.send_cold.active_ts_offer }) hpres.send_cold
  obtain ⟨rec0, reads0, path0, sack0⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rec0.append_quiet (fun hf => hpres.state ▸ hf)
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send])
      (by rw [hpres.congestion]) (by rw [hsc])
      hpres.retrans_una hpres.retrans_count hkept.first_handoff
      hagreed hlog (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e)
      (fun hst => hpres.state ▸ hst) (by rw [hpres.congestion])
      (fun old => TcpLayerTopRowRecovery.karnBefore_snoc old (fun hf => hpres.state ▸ hf)
        (by rw [hpres.agreed]) hstep.karn_eq (by rw [hpres.send]) (by rw [hpres.send])
        hagreed hlog (fun _ _ => nofun))
      (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (fun hf => hpres.state ▸ hf) hpres.rtt
        (by rw [hagreed, hlog]
            exact congrArg RtoState.estimate
              (TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
                (entries inc.log) (.user t uc)
                (hquiet_e.1.resolve_right (by rintro ⟨_, h0⟩; cases h0))
                (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun))))
      (fun old => TcpLayerTopRowRecovery.lastSendLe_of_same old (fun hf => hpres.state ▸ hf)
        hpres.last_send (by
          rw [hlog]
          exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _
            (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e)))
      (fun old => TcpLayerTopRowRecovery.karnAfter_snoc old (fun hf => hpres.state ▸ hf)
        (by rw [hpres.agreed]) hstep.karn_eq (by rw [hpres.send]) (by rw [hpres.send])
        hagreed hlog (fun _ _ => nofun))
      (fun old => old.append_quiet hpres.state hpres.send hpres.timer_retx
        hstep.ecn_th hkept.first_handoff hstep.retrans_probe hagreed hlog
        (fun e he => by rw [List.mem_singleton] at he; subst he; exact hquiet_e))
      (fun old => old.of_same (fun hf => hpres.state ▸ hf) (by rw [hpres.send]) (by rw [hpres.send])
        hkept.first_handoff hpres.retrans_una hpres.timer_retx)
      (fun old => TcpLayerTopRowRecovery.flightCover_of_same old (fun hf => hpres.state ▸ hf)
        hpres.send (by rw [hsc]) hagreed ⟨_, hlog⟩)
      (by rw [hsc])
  · refine
      { ka_off_probes := fun hft hka => by
          rcases hkept.ka_off_probes hka with hka0 | h0
          · have h0' := reads0.ka_off_probes (hpres.state ▸ hft) hka0
            have hle := hstep.probes_le
            rw [h0'] at hle
            exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero hle)
          · exact h0
        tw_probes_zero := fun htw => by
          have h0' := reads0.tw_probes_zero (hpres.state ▸ htw)
          have hle := hstep.probes_le
          rw [h0'] at hle
          exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero hle)
        ecn_off_quiet := TcpLayerTopRowReads.ecnOffQuiet_of_same reads0.ecn_off_quiet
          hpres.state (by rw [hpres.agreed]) hstep.ecn_ece
        ecn_may_mark := TcpLayerTopRowReads.ecnMayMark_of_mono reads0.ecn_may_mark
          hpres.state (by rw [hpres.agreed])
          (TcpLayerTopRowReads.ecnMayMarkReady_of_same hpres.state (congrArg (·.iss) hpres.send) (congrArg (·.max) hpres.send))
          (by rw [hproto]; exact id)
        tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_same reads0.tw_no_handoff
          hpres.state hkept.first_handoff
        challenge_sync := fun hft => by
          obtain ⟨hw, hc⟩ := reads0.challenge_sync (hpres.state ▸ hft)
          rw [hagreed, hlog, hkept.chal_window]
          refine ⟨Nat.le_trans hw hnow_ge, fun rb key =>
            Nat.le_trans hkept.chal_count_le (Nat.le_trans (hc rb key)
              (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ [.user t uc] _))⟩
        syn_sent := TcpLayerTopRowReads.synSent_of_same reads0.syn_sent hpres.state
          hpres.timer_ack (by rw [hpres.recv]) (by rw [hpres.recv_cold])
          (by rw [hpres.recv]) (by rw [hpres.recv]) (by rw [hpres.recv_cold])
          (by rw [hagreed, hproto]; exact id)
          (by rw [hsc]) (by rw [hsc]) hnow_ge (by rw [hsc])
          hstep.ecn_ece hstep.ecn_th (by rw [hproto]; exact id)
          (by rw [hpres.agreed]) hstep.retrans_probe
          (fun o => TcpLayerTopRowReads.ourSynIss_of_same o (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hproto]))
          (by rw [hpres.agreed]) hpres.opened
          (TcpLayerTopRowReads.recoverIss_of_same (by rw [hpres.congestion]) (by rw [hpres.send]))
          (TcpLayerTopRowReads.handoffSent_of_same (by rw [hpres.send]) (by rw [hpres.send])
            hkept.first_handoff)
          (fun h => by rw [hpres.congestion]; exact h)
          (fun hst old heq => by
            rw [hpres.send] at heq
            exact (hpres.unsent_ts_offer hst heq).trans (old heq))
        probe_sync := TcpLayerTopRowReads.probeSync_of_same reads0.probe_sync
          hpres.state hkept.probe_seen hstep.probe_ans_eq
          (by unfold TcpLayerTopRowReads.effProbeAny; rw [hagreed, hproto])
        crossing_taken := TcpLayerTopRowReads.crossingTaken_of_same reads0.crossing_taken
          hpres.state (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc]) (by rw [hproto]) (by rw [hproto]; exact id)
        crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_same reads0.crossing_awaited
          hpres.state (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc]) (by rw [hproto]) (by rw [hproto]; exact id)
        unsent_wnd := TcpLayerTopRowReads.unsentWnd_of_same reads0.unsent_wnd
          hpres.state hpres.send (by rw [hpres.recv]) (by rw [hpres.recv])
        unsent_crossing := TcpLayerTopRowReads.unsentCrossing_of_same reads0.unsent_crossing
          hpres.state hpres.send (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc])
        awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_same reads0.awaited_syns
          hpres.state (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc]) (by rw [hproto])
          (fun ⟨p1, p2⟩ => ⟨TcpLayerTopRowReads.peerSynIrs_of_same p1 (by rw [hpres.recv]) (by rw [hproto]),
            TcpLayerTopRowReads.ourSynIss_of_same p2 (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hproto])⟩)
        reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_same reads0.reopened_settled
          hpres.state (by rw [hpres.reopen]) (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc])
        fin_ack_owed := TcpLayerTopRowReads.finAckOwed_of_same reads0.fin_ack_owed
          hpres.state (by rw [hpres.recv]) hpres.timer_ack (by rw [hpres.ack_owed]; exact id)
        awaited_fresh := fun synRecv passive awaited stamps offered => by
          have offerKept := (hstep.syn_opts_ok ((TcpLayerUser.connSynOfferUnsettled_iff row').2
            (Or.inr ⟨synRecv, fun settled => conn.Crossing.noConfusion (awaited.symm.trans settled)⟩))).1
          exact TcpLayerTopRowReads.awaitedFresh_of_same reads0.awaited_fresh hpres.state
            (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc])
            (by rw [hpres.agreed]) offerKept hpres.last_ack_sent
            (by rw [hpres.recv]) (by rw [hpres.recv]) (by rw [hsc]) (by rw [hsc])
            hnow_ge (by rw [hproto]) (by intro t; rw [hproto]) (by rw [hagreed, hproto])
            (by rw [hproto]) synRecv passive awaited stamps offered
        synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_same reads0.synrecv_max
          hpres.state (by rw [hpres.send]) (by rw [hpres.send])
        awaited_open := TcpLayerTopRowReads.awaitedOpen_of_same reads0.awaited_open hpres.state
          (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc])
          (by rw [hpres.agreed]) (by rw [hpres.agreed]) (fun h => by rw [hproto]; exact h)
        awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_same reads0.awaited_quiet hpres.state
          (by change row'.send_cold.crossing = row.send_cold.crossing; rw [hsc]) (by rw [hproto])
          hstep.ecn_ece (by rw [hproto])
        syn_unseen := TcpLayerTopRowReads.synUnseen_of_same reads0.syn_unseen hpres.state
          (by rw [hpres.send]) (by rw [hpres.send]) hkept.probe_seen
        synack_head := TcpLayerTopRowReads.synackHead_of_log reads0.synack_head hpres.state hagreed
          hproto
        shift_off := TcpLayerTopRowReads.shiftOff_of_same reads0.shift_off hpres.state
          (by rw [hpres.agreed]) (by rw [hpres.agreed])
        recv_fin_state := TcpLayerTopRowReads.recvFinState_of_same reads0.recv_fin_state
          hpres.state (by rw [hpres.recv])
        closing_no_text := TcpLayerTopRowReads.closingNoText_of_same reads0.closing_no_text
          hpres.state (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send_buffer])
        synack_ack := TcpLayerTopRowReads.synAckAck_of_same reads0.synack_ack hpres.state hagreed
          hproto (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.ack_owed])
          (by rw [hpres.send])
        seat_reads := TcpLayerTopRowReads.seatReads_of_same reads0.seat_reads hpres.state
          (by rw [hpres.send]) (by rw [hpres.send]) hstep.ecn_red (by rw [hpres.isn])
          hkept.first_handoff
        syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_same reads0.syn_recv_fresh
          hpres.state (by rw [hpres.congestion]) (by rw [hpres.agreed]) (by rw [hpres.congestion])
          (by rw [hsc]) (by rw [hpres.congestion]) (by rw [hpres.recv_cold])
        rto_armed := TcpLayerTopRowReads.rtoArmed_of_same reads0.rto_armed hpres.state hstep.ecn_th
          (by rw [hpres.send]) (by rw [hpres.send]) hpres.timer_retx (by rw [hpres.rtt]) hnow_ge
        syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_same reads0.syn_recv_lost
          hpres.state (by rw [hpres.congestion]) (by rw [hpres.congestion]) (by rw [hpres.send])
          (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hproto]) (by rw [hproto])
        fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_same reads0.fw1_syn_cong
          hpres.state (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.congestion])
          (by rw [hpres.agreed]) (by rw [hpres.congestion]) (by rw [hsc]) (by rw [hpres.congestion])
          (by rw [hpres.send]) (by rw [hproto]) (by rw [hproto]) }
  · exact path0.of_append (TcpLayerTopRowPath.RowPathCong.same_state hpres.state)
      (by rw [hpres.ends]) (by rw [hsc]) (by rw [hpres.congestion]) (by rw [hpres.agreed])
      hlog (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
  · exact sack0.of_append (fun hf => hpres.state ▸ hf) (by rw [hpres.sacked])
      hagreed hlog
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.sacked])

/-- `TcpTopInvPlus` lift for `TcpLayerTopHandshakeStatusSet.step_local_setting`
when `row' = { row with now := row'.now }` (covers both `R1Ms` and `HopLimit (Set 0)`). -/
private theorem step_local_setting_bump_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (row : conn.Conn Bf Rn) (i_now : U64)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = nm.row then ok (some { row with now := i_now })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hwf : TcpLayerTopHandshakeStatusSet.SettingWf { row with now := i_now } { row with now := i_now } setting)
    (hnow_ge : row.now.val ≤ i_now.val) (hnow_le : i_now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))]
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeStatusSet.step_local_setting
    now eff nm setting data out row { row with now := i_now } H.toRel heff hslot hgen hne_cl
    hfields hcnt_eq hrow_eq hwf hnow_ge hnow_le hask
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
  refine ⟨?_, hAt, hOT⟩
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ s'.clock.val := by rw [hf_clk, heff]; exact Nat.le_max_left _ _
  have hstep : TcpLayerTopCloseFrame.Step mem s s' :=
    { key := hf_k, owed := hf_o, owed_len := hf_ol, owed_start := hf_os, turn := hf_t,
      deferred_mask := hf_dm, deferred_at := hf_da, reports_owed := hf_rep, advice_owed := hf_adv,
      clock_le := hclk_le, count := hcnt_eq,
      back := fun j r' hr' => by
        rw [hrow_eq j] at hr'
        by_cases hj : j = nm.row
        · subst hj; simp only [↓reduceIte] at hr'
          obtain rfl := Option.some.inj (ok_inj hr')
          exact ⟨row, slotSome_row hslot, rfl, hnow_ge, by rw [hf_clk]; exact hnow_le⟩
        · simp only [hj, ↓reduceIte] at hr'
          refine ⟨r', hr', rfl, Nat.le_refl _, ?_⟩
          have hsj : SlotSome mem s j r' := by
            obtain ⟨n, hn, _⟩ := hRows.count_ok
            refine ⟨n, hn, ?_, hr'⟩
            by_contra hge
            have h0 := laws.rows.2.2.1 s.rows n j hn (Nat.le_of_not_lt hge)
            rw [hr'] at h0; cases ok_inj h0
          exact Nat.le_trans (H.clock_inv.row_now_le j r' hsj) hclk_le,
      fwd := fun j r0 hr0 => by
        by_cases hj : j = nm.row
        · subst hj
          have hr_eq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans (slotSome_row hslot)))
          subst r0
          exact ⟨{ row with now := i_now }, by rw [hrow_eq nm.row]; simp, rfl, hnow_ge, by rw [hf_clk]; exact hnow_le⟩
        · refine ⟨r0, by rw [hrow_eq j]; simp [hj, hr0], rfl, Nat.le_refl _, ?_⟩
          have hsj : SlotSome mem s j r0 := by
            obtain ⟨n, hn, _⟩ := hRows.count_ok
            refine ⟨n, hn, ?_, hr0⟩
            by_contra hge
            have h0 := laws.rows.2.2.1 s.rows n j hn (Nat.le_of_not_lt hge)
            rw [hr0] at h0; cases ok_inj h0
          exact Nat.le_trans (H.clock_inv.row_now_le j r0 hsj) hclk_le }
  have hneu : TcpLayerTopCloseLog.Neutral ev := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hlatle : r.latest l ≤ r.latest (l ++ [ev]) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hrecBack : r.Recoverable (l ++ [ev]) (r.latest (l ++ [ev])) → r.Recoverable l (r.latest l) :=
    TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle
  have hRec' : RecordsInv laws s' cs := recordsInv_of_closeStep hRec hstep
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ ∃ x, r' = { r0 with now := x } ∧ r0.now.val ≤ x.val := by
    intro j r' hs'
    obtain ⟨r0, hs0, hb⟩ := TcpLayerTopCloseFrame.slot_back hstep hs'
    obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
    exact ⟨r0, hs0, x, rfl, hx⟩
  -- Use `TcpLayerTopCloseFrame.frame`? Wait: `frame` hides `cs`, whereas `recordsInv_of_closeStep`
  -- needs `RowsInv`, `NotBeforeInv`, `DueInv` for the SAME `cs`! Build them cleanly from `hstep`:
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ x, SlotSome mem s' j { r0 with now := x } ∧ r0.now.val ≤ x.val := by
    intro j r0 ⟨n, hn, hj, hr0⟩
    obtain ⟨r', hr', hb⟩ := hstep.fwd j r0 hr0
    obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
    exact ⟨x, ⟨n, hcnt_eq.trans hn, hj, hr'⟩, hx⟩
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) j r' inc →
      ∃ r0 x, r' = { r0 with now := x } ∧ r0.now.val ≤ x.val ∧ ActiveRowInc mem laws s cs l j r0 inc := by
    intro j r' inc ⟨hsl, hst, hlast, _⟩
    obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hsl
    have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc := by
      have hwf := hRows.slot_wf j r0 hs0
      change (cs (slotRecordId j r0)).getLast? = some inc at hlast
      cases hst0 : r0.state with
      | Closed => exact absurd hst0 hst
      | Listen =>
        obtain ⟨_, inc0, hlast0, hm0, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst0
        rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0; exact hm0
      | _ =>
        have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst0]
        obtain ⟨inc0, hlast0, hm0, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0; exact hm0
    exact ⟨r0, x, rfl, hx, hs0, hst, hlast, hrm0⟩
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ [ev]) :=
    fun _ _ hx => List.mem_append_left _ hx
  refine ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
    hRel'.no_wire_close, hRel'.open_first⟩
  · rw [hsame]; exact hR
  · refine
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
        gen_mono := fun j r' g hs hnm => by
          rw [hsame] at hnm
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs
          exact hRows.gen_mono j r0 g hs0 hnm
        cold_mask_sound := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.cold_mask_sound j r0 hs0
        live_no_reset := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.live_no_reset j r0 hs0
        live_no_close_report := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.live_no_close_report j r0 hs0
        est_fin_none := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.est_fin_none j r0 hs0
        est_recv_fin := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.est_recv_fin j r0 hs0
        rx_shift_eq := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.rx_shift_eq j r0 hs0
        retrans_limits_wf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.retrans_limits_wf j r0 hs0
        syn_una_iss_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.syn_una_iss_sync j r0 hs0
        ts_offset_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.ts_offset_sync j r0 hs0
        receive_shift_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.receive_shift_sync j r0 hs0
        pre_sync_clean := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.pre_sync_clean j r0 hs0
        send_max_le_buf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.send_max_le_buf j r0 hs0
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hs
          exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r0 hs0) hsame hx
        closed_inc_ended := fun nm0 hnm0 inc0 hinc0 hno => by
          rw [hsame] at hnm0
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm0 hnm0 inc0 hinc0 (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            obtain ⟨x, hs', hx⟩ := hslot_fwd j r0 hs0
            exact hno ⟨j, { r0 with now := x }, hs', hst, hid, TcpLayerTopCloseFrame.rmi_now hm hsame x hx⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 => by
          obtain ⟨o1, h1, _, rfl, _⟩ := hslot_back j1 r1 hs1
          obtain ⟨o2, h2, _, rfl, _⟩ := hslot_back j2 r2 hs2
          exact hRows.unique_tcb j1 j2 o1 o2 hij h1 h2
        unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 => by
          obtain ⟨o1, h1, _, rfl, _⟩ := hslot_back j1 r1 hs1
          obtain ⟨o2, h2, _, rfl, _⟩ := hslot_back j2 r2 hs2
          exact hRows.unique_listen j1 j2 o1 o2 hij h1 h2
        reopen_saved_sync := fun j r' inc ha hftw => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ := hRows.reopen_saved_sync j r0 inc ha0 hftw
          exact ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, TcpLayerTopTimersTickSlot.reopenBody_now_mono hbody hx⟩ }
  · exact
      { rto_floor := fun j r' inc ha hne => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨ta, hta, hle⟩ := hNB.rto_floor j r0 inc ha0 hne
          exact ⟨ta, Nat.le_trans hta hx, hle⟩
        persist_floor := fun j r' inc ha hne => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨ta, hta, hle⟩ := hNB.persist_floor j r0 inc ha0 hne
          exact ⟨ta, Nat.le_trans hta hx, hle⟩
        persist_at_una := fun j r' inc ha => by
          obtain ⟨r0, x, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact (hNB.persist_at_una j r0 inc ha0).clock_mono hclk_le
        time_wait_exact := fun j r' inc ha => by
          obtain ⟨r0, x, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact hNB.time_wait_exact j r0 inc ha0
        time_wait_only := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.time_wait_only j r0 hs0
        user_timeout_valid := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.user_timeout_valid j r0 hs0
        idle_positive_and_eligible := fun j r' hs hne => by
          obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hs
          obtain ⟨he, ta, hta, hlt⟩ := hNB.idle_positive_and_eligible j r0 hs0 hne
          exact ⟨he, ta, Nat.le_trans hta hx, hlt⟩
        idle_deadlines_exact := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.idle_deadlines_exact j r0 hs0
        rtt_min_floor := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.rtt_min_floor j r0 hs0
        timers_wake_eq := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.timers_wake_eq j r0 hs0 }
  · exact
      { owed_conn_replies := fun j r' inc ha => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha; exact hDue.owed_conn_replies j r0 inc ha0
        active_open_syn_due := fun j r' inc ha hss hnx => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact (hDue.active_open_syn_due j r0 inc ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed j r0 inc idx rx ha0 hrx hna hno
          refine ⟨c1, c2, c3, ?_⟩
          rcases c4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r0 inc t0 ha0 ht0
          refine ⟨h1, ?_⟩
          rcases h2 with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 inc b ha0 hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h1 he with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 he with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_ready := fun j r' inc ha => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha; exact hDue.fin_queued_ready j r0 inc ha0
        fin_queued_progress := fun j r' inc ha hf => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          rcases hDue.fin_queued_progress j r0 inc ha0 hf with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          rcases hDue.unsent_progress j r0 inc ha0 hft hne hbuf huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
        pending_reset_tracked := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hDue.pending_reset_tracked j r0 hs0
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

private theorem closed_ack_of_recoverable_latest_local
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

private theorem snoc_status_or_setting_observers (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (uc : UserCall) (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc) :
    let tr' := tr ++ [.user t uc]
    proj tr' = proj tr ∧
    rtoAfter tcpEndpointConfig.rto a tr' = rtoAfter tcpEndpointConfig.rto a tr ∧
    congestionNow tr' = congestionNow tr ∧
    dupAcks a tr' = dupAcks a tr ∧
    inRecovery a tr' = inRecovery a tr ∧
    lossEpisode a tr' = lossEpisode a tr ∧
    rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
    reducedThisWindow a tr' = reducedThisWindow a tr ∧
    urgentEndOffset tr' = urgentEndOffset tr ∧
    sendStream tr' = sendStream tr ∧
    receivedStream tr' = receivedStream tr ∧
    written tr' = written tr ∧
    sentNew a tr' = sentNew a tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr := by
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hp : proj (tr ++ [.user t uc]) = proj tr :=
    TcpLayerTopHandshakeUserTrace.proj_snoc_user tr t uc hnc
  have hev : (Entry.user (Message := Msg) t uc).event? = none := by
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hrto : rtoAfter tcpEndpointConfig.rto a (tr ++ [.user t uc]) =
      rtoAfter tcpEndpointConfig.rto a tr :=
    TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto a tr
      (.user t uc) hev (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)
  have hfold {α : Type} (step : α → List (Entry Msg) × Entry Msg → α) (init : α)
      (hstep : ∀ acc p, step acc (p, .user t uc) = acc) :
      (prefixes (tr ++ [.user t uc])).foldl step init = (prefixes tr).foldl step init := by
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
  have hurg : urgentEndOffset (tr ++ [.user t uc]) = urgentEndOffset tr := by
    unfold urgentEndOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hss : sendStream (tr ++ [.user t uc]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hrs : receivedStream (tr ++ [.user t uc]) = receivedStream tr := by
    unfold receivedStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hwr : written (tr ++ [.user t uc]) = written tr := by
    simp [written, hss]
  have hsn : sentNew a (tr ++ [.user t uc]) = sentNew a tr := by
    unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.user t uc]) = lastReductionOffset a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hred : reducedThisWindow a (tr ++ [.user t uc]) = reducedThisWindow a tr := by
    unfold reducedThisWindow; rw [hlro, hp, hsn]
  refine ⟨hp, hrto, by simp [congestionNow, List.reverse_append],
    hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl),
    hfold _ _ (fun _ _ => rfl), hred, hurg, hss, hrs, hwr, hsn,
    TcpLayerTopHandshakeStatusSet.openedPassively_snoc_status_or_setting tr t uc huc,
    TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting tr t uc huc⟩

private theorem startPrefix_snoc_user_of_ne_start_local {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall)
    (hph_snoc : phase a (proj (entries (xs ++ [Ev.entry (Entry.user t c)]))) ≠ .start) :
    startPrefix a (xs ++ [Ev.entry (Entry.user t c)]) = startPrefix a xs := by
  unfold startPrefix
  have hlen : (xs ++ [Ev.entry (Entry.user t c)]).length + 1 = (xs.length + 1) + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append]
  have hlast_f : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take (xs.length + 1)))) == .start) = false := by
    rw [List.take_of_length_le (by simp)]
    exact beq_eq_false_iff_ne.mpr hph_snoc
  have hfc : (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take n))) == .start) =
      (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries (xs.take n))) == .start) := by
    apply List.filter_congr; intro n hn
    rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp (List.mem_range.mp hn))]
  rw [hfc]
  simp only [List.filter_cons, hlast_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
  set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
  have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
    cases hgl : flt.getLast? with
    | none => simp
    | some k => exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
  rw [List.take_append_of_le_length hk_le]

private theorem listenCarried_snoc_user_of_ne_start_local {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall)
    (hph_snoc : phase a (proj (entries (xs ++ [Ev.entry (Entry.user t c)]))) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.user t c)]) =
      if isListenerSetting c then listenCarried a xs ++ [Ev.entry (Entry.user t c)] else listenCarried a xs := by
  unfold listenCarried; dsimp only
  rw [startPrefix_snoc_user_of_ne_start_local a xs t c hph_snoc,
      List.drop_append_of_le_length (by unfold startPrefix; simp), List.filter_append]
  cases his : isListenerSetting c with
  | true => simp [his, List.append_assoc]
  | false => simp [his]

private theorem mem_entries_listenCarried_local {M : Type} (a : Agreed) (xs : List (Ev M)) (e : Entry M)
    (he : e ∈ entries (listenCarried a xs)) : e ∈ entries xs := by
  have hmem_ev : ∀ x ∈ listenCarried a xs, x ∈ xs := fun x hx => by
    unfold listenCarried at hx
    rcases List.mem_append.mp hx with h1 | h2
    · unfold startPrefix at h1; exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop (List.mem_filter.mp h2).1
  have hfwd : ∀ (ys : List (Ev M)), e ∈ entries ys →
      Ev.entry e ∈ ys ∨ ∃ t0 s0 er0, e = Entry.optionReset t0 s0.bytes er0 ∧ Ev.reset t0 s0 er0 ∈ ys := by
    intro ys h; induction ys with
    | nil => cases h
    | cons y rest ih =>
      cases y with
      | entry e0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inl List.mem_cons_self
        · rcases ih h' with h1 | ⟨t0, s0, er0, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t0, s0, er0, h1, List.mem_cons_of_mem _ h2⟩
      | dropped _ _ _ =>
        simp only [entries] at h
        rcases ih h with h1 | ⟨t0, s0, er0, h1, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨t0, s0, er0, h1, List.mem_cons_of_mem _ h2⟩
      | reset t0 s0 er0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inr ⟨t0, s0, er0, rfl, List.mem_cons_self⟩
        · rcases ih h' with h1 | ⟨t1, s1, er1, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t1, s1, er1, h1, List.mem_cons_of_mem _ h2⟩
  have hback : ∀ (ys : List (Ev M)),
      (Ev.entry e ∈ ys ∨ ∃ t0 s0 er0, e = Entry.optionReset t0 s0.bytes er0 ∧ Ev.reset t0 s0 er0 ∈ ys) →
      e ∈ entries ys := by
    intro ys h; induction ys with
    | nil => rcases h with h1 | ⟨_, _, _, _, h2⟩ <;> cases ‹_ ∈ []›
    | cons y rest ih =>
      rcases h with h1 | ⟨t0, s0, er0, rfl, h2⟩
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact List.mem_cons_self
        · cases y <;> simp only [entries] <;> first | exact List.mem_cons_of_mem _ (ih (Or.inl h1')) | exact ih (Or.inl h1')
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_cons_self
        · cases y <;> simp only [entries] <;> first | exact List.mem_cons_of_mem _ (ih (Or.inr ⟨t0, s0, er0, rfl, h2'⟩)) | exact ih (Or.inr ⟨t0, s0, er0, rfl, h2'⟩)
  exact hback xs ((hfwd _ he).imp (hmem_ev _) (fun ⟨t0, s0, er0, h1, h2⟩ => ⟨t0, s0, er0, h1, hmem_ev _ h2⟩))

private theorem rmi_snoc_status_or_setting_cong {l : List (CallsEv Msg)} {i : Usize}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc) :
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
    HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
    rowCongestionHistory row' inc' := by
  intro inc' hft hest
  have hpres := hstep.preserves
  have hst : row'.state = row.state := hpres.state
  have hent : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, _, _, _, _, hlep, _, _, _, _, _, _, _, _, _⟩ :=
    snoc_status_or_setting_observers inc.agreed (entries inc.log) t uc huc
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
    congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer })
      hpres.send_cold
  rw [hproto] at hest
  have before := (hrm.cong_sync (hst ▸ hft) hest).2.2.2.2.2.2.2.2.2.2.2
  unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before ⊢
  obtain ⟨c12, c13, c14⟩ := before
  have hrep_hist : rowRepairHistory row' inc' :=
    TcpLayerTopInv.rowRepairHistory_append [Entry.user t uc] c14 hent rfl
      (le_of_eq (by rw [hpres.congestion])) (le_of_eq (by rw [hpres.congestion]))
      (Or.inl (by rw [hpres.congestion]))
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hst]; exact id)
      (fun j x m hj => by cases j <;> simp at hj)
      (fun j t' cv pc hj => by cases j <;> simp at hj)
  rw [hent]
  refine ⟨(by
    rw [hlep, hpres.send]
    change match (lossEpisode inc.agreed (entries inc.log)).2 with
      | none => row'.send_cold.prev_loss_end = 0#u64
      | some w => _
    rw [hsc]; exact c12), ?_, hrep_hist⟩
  intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc caSum
  dsimp only [tr] at hidx hget hss
  have hilt : idx < (entries inc.log).length :=
    TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
  rw [List.getElem?_append_left hilt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [hpres.send] at hy1 hy2
  have h13 := c13 idx s0 n0 hilt hget hss y hy1 hy2 hocc
  have hca_eq : caSum =
      (((List.range (entries inc.log).length).filter
          (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
        fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
               caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0).sum := by
    dsimp only [caSum, tr, inc']
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.map_append, List.sum_append]
    have hcond_last : decide (idx < (entries inc.log).length ∧
        (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
    have hget_last : (entries inc.log ++ [Entry.user t uc])[(entries inc.log).length]? =
        some (Entry.user t uc) := by simp
    simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hfeq : (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
        (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
      apply List.filter_congr; intro k hk
      have hklt := List.mem_range.mp hk
      simp only [decide_eq_decide]; omega
    rw [hfeq]
    congr 1
    apply List.map_congr_left; intro k hk
    have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left hklt, List.take_append_of_le_length (Nat.le_of_lt hklt)]
    cases (entries inc.log)[k]? with
    | none => rfl
    | some ek => cases ek <;> rfl
  rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
    TcpLayerTopHandshakeStatusSet.maxSmssInRange_snoc_user_pub _ _ _ idx hilt, hpres.congestion]
  exact h13

private theorem rmi_snoc_status_or_setting
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s i row)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t uc]) inc.start.isReopened)
    (hset_new : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log ++ [.user t uc]) row')
    (hreads_new : TcpLayerTopHandshakeStatusSet.SettingsReads (entries inc.log ++ [.user t uc]) row')
    (hinc_time_le : ∀ e ∈ entries inc.log, e.time ≤ t) :
    let nm := slotRecordId i row
    let ev : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.user t uc)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by
  intro nm ev inc'
  have hpres := hstep.preserves
  have hst : row'.state = row.state := hpres.state
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hent : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, hrto, hcong, hdup, hinr, hlep, hrrp, hred, hurg, hss, hrs, hwr, hsn, hop, hlis⟩ :=
    snoc_status_or_setting_observers inc.agreed (entries inc.log) t uc huc
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm ⟨none, none, .entry (.user t uc)⟩] := by
    rw [toHostLog_append]; rfl
  have haw : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    rw [hthl]
    exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨none, none, .entry (.user t uc)⟩
      (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
  have hnot_open : ∀ t0 la, (Ev.entry (Message := Msg) (.user t uc)) ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
    congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer })
      hpres.send_cold
  have hlive' : connectionLive inc.agreed (entries inc'.log) inc.start.isReopened =
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold connectionLive; rw [hent, hp]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.openCall] at huc ⊢
  have habort' : (entries inc'.log).any Entry.abortCall = (entries inc.log).any Entry.abortCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.abortCall] at huc ⊢
  have hclose' : (entries inc'.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.closeCall] at huc ⊢
  have hlastSend (y : UInt32) : lastSend tcpEndpointConfig.rto inc.agreed (entries inc'.log) y =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y := by
    rw [hent]; unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hquiet_e : TcpLayerTopRowRecovery.Quiet (Entry.user (Message := Msg) t uc) :=
    ⟨Or.inl (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
     fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hmem_proto_time : ∀ e ∈ inc.proto, e.time ≤ t := by
    intro e he
    obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 he
    have het : ent.time = e.time := by
      cases ent with
      | sent x _ => cases hent_eq; rfl
      | received x _ => cases hent_eq; rfl
      | wire ev0 => cases ev0 <;> cases hent_eq <;> rfl
      | user _ c => cases c <;> cases hent_eq; rfl
      | _ => cases hent_eq
    rw [← het]; exact hinc_time_le ent hent_mem
  refine
    { hrm with
      in_names := by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrm.in_names
      not_ended := by rw [hproto]; exact hrm.not_ended
      not_awaiting_rst := by rw [hproto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hproto]; exact hrm.not_pending_abort
      no_abort_call := by rw [habort']; exact hrm.no_abort_call
      no_pending_obl := by show NoPendingEndpointObligations _ inc.agreed (entries inc'.log) _; rw [hent]; exact hno'
      sent_le_now := fun t0 ht0 => by
        rw [hproto]
        have h1 := hrm.sent_le_now t0 (Nat.le_trans hnow_ge ht0)
        have h2 := hrm.sent_le_now row'.now.val hnow_ge
        exact h1.trans h2.symm
      listening_eq := by rw [hent, hlis, hst]; exact hrm.listening_eq
      no_owed_rst := fun o => by rw [hproto]; exact hrm.no_owed_rst o
      agreed_scaling_sync := fun hft hns => by rw [hproto, hpres.agreed]; exact hrm.agreed_scaling_sync (hst ▸ hft) (hst ▸ hns)
      agreed_sack_sync := fun hft hns htw => by
        rw [hproto, hpres.agreed]; exact hrm.agreed_sack_sync (hst ▸ hft) (hst ▸ hns) (hst ▸ htw)
      live_sync := fun hft => by
        rw [hlive', show listens inc'.log = listens inc.log by
          show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
          rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; rfl, hst]
        exact hrm.live_sync (hst ▸ hft)
      state_sync := fun hft => by rw [hproto, hst]; exact hrm.state_sync (hst ▸ hft)
      fin_called_iff := fun hft => by rw [hclose', hpres.send]; exact hrm.fin_called_iff (hst ▸ hft)
      fin_in_closing := fun hcl => by rw [hpres.send]; exact hrm.fin_in_closing (by rw [hst] at hcl; exact hcl)
      fin_sent_iff := fun hft => by rw [hproto, hpres.send]; exact hrm.fin_sent_iff (hst ▸ hft)
      phase_eq := by unfold rowPhase; rw [hproto, hst, hpres.send]; exact hrm.phase_eq
      pair_eq := fun hft => by rw [hpres.ends]; exact hrm.pair_eq (hst ▸ hft)
      listen_sync := fun hli => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.listen_sync (hst ▸ hli)
        refine ⟨by show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
                   rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact a1,
          by rw [hent, hlis]; exact a2, by rw [hproto]; exact a3, by rw [haw, hpres.bound, hpres.ends]; exact a4,
          fun e he => by
            rw [hent, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · rw [hpres.bound]; exact a5 e he
            · cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc ⊢,
          fun x hx => by
            rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_eq] at hx
            have hlen_snoc : (subLog nm (toHostLog l) ++ [Tagged.mk none none (Ev.entry (Entry.user t uc))]).length - inc'.own.length =
                (subLog nm (toHostLog l)).length - inc.own.length := by simp [inc']
            rw [hlen_snoc] at hx
            by_cases hle : (subLog nm (toHostLog l)).length - inc.own.length ≤ (subLog nm (toHostLog l)).length
            · rw [List.drop_append_of_le_length hle, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact a6 x hx
              · rfl
            · omega⟩
      syn_sent_syns := fun hss s0 hs0 => by
        rw [hproto] at hs0
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst ▸ hss]
        have hwf := (hRows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have hiss_le : row.send.iss.val ≤ row.send.max.val := Nat.le_trans hwf.2.1 (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1)
        have hne_max : row.send.max.val ≠ row.send.iss.val := fun heq => by
          have hempty := hrm.unsent_syn_no_syns hft heq
          rw [hempty] at hs0; cases hs0
        have hlt : row'.send.iss < row'.send.max := by
          change row'.send.iss.val < row'.send.max.val; rw [hpres.send]
          exact Nat.lt_of_le_of_ne hiss_le (Ne.symm hne_max)
        obtain ⟨hot, hecn⟩ := hstep.syn_opts_ok
          ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, hlt⟩))
        rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
        exact hrm.syn_sent_syns (hst ▸ hss) s0 hs0
      syn_recv_passive := fun hsr => by rw [hproto, hpres.opened, hpres.reopen]; exact hrm.syn_recv_passive (hst ▸ hsr)
      syn_recv_reopened := fun hsr hre => by rw [hpres.reopen]; exact hrm.syn_recv_reopened (hst ▸ hsr) hre
      syn_recv_not_resumed := fun hsr => hrm.syn_recv_not_resumed (hst ▸ hsr)
      syn_recv_crossing_offer := by
        rw [hproto]
        have hcross : row'.send_cold.crossing = row.send_cold.crossing := by
          rw [hsc]
        intro hsr hcr
        have hoff := (hstep.syn_opts_ok
          ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
        exact TcpLayerTopInv.synRecvCrossingOffer_of_same hrm.syn_recv_crossing_offer hst hcross
          hoff rfl hsr hcr
      syn_recv_listen_carried := fun hsr hop' hftw => by
        have hsr0 : row.state = .SynReceived := hst ▸ hsr
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hrm.syn_recv_listen_carried hsr0 (hpres.opened ▸ hop') (hpres.reopen ▸ hftw)
        have haw' : awaitsAt nm (toHostLog (l ++ [ev])) =
            some ⟨boundToAddr row'.bound, UInt16.ofNat row'.ends.local_port.val, none⟩ := by
          rw [haw, hpres.bound, hpres.ends]; exact b5
        have hloc_back : ∀ (net0 : Network), (∀ a, boundToAddr row'.bound = some a → net0.localAddress = a) →
            ∀ a, boundToAddr row.bound = some a → net0.localAddress = a := by
          intro net0 hloc a ha; exact hloc a (by rw [hpres.bound]; exact ha)
        have hinc'_log_eq : inc'.log = inc.log ++ [Ev.entry (Entry.user t uc)] := by
          simp [Conn.log, inc', List.append_assoc]
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [Ev.entry (Entry.user t uc)]))) ≠ .start := by
          rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, hp]
          change phase inc.agreed inc.proto ≠ .start
          rw [hrm.phase_eq]; simp [rowPhase, hsr0]
        have hlc_eq : listenCarried inc'.agreed inc'.log =
            if isListenerSetting uc then listenCarried inc.agreed inc.log ++ [Ev.entry (Entry.user t uc)]
            else listenCarried inc.agreed inc.log := by
          change listenCarried inc.agreed inc'.log = _
          rw [hinc'_log_eq]
          exact listenCarried_snoc_user_of_ne_start_local inc.agreed inc.log t uc hph_snoc
        cases hls : isListenerSetting uc with
        | false =>
          simp only [hls, Bool.false_eq_true, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          exact ⟨b1, b2, b3, b4, haw', fun e he => by rw [hpres.bound]; exact b6 e he,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)⟩
        | true =>
          simp only [hls, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          have hne_stat : uc ≠ .status := fun h => by rw [h] at hls; cases hls
          refine ⟨b1,
            by rw [TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact b2,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting _ t uc huc]; exact b3,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ t uc hnc]; exact b4,
            haw',
            fun e he => by
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, List.mem_append, List.mem_singleton] at he
              rcases he with hold | rfl
              · rw [hpres.bound]; exact b6 e hold
              · cases uc <;> simp only [isListenerSetting] at hls <;> first | exact Bool.noConfusion hls | rfl,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => by
              obtain ⟨het0, hno0⟩ := b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry]
              exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_or_setting
                cfgOf secret net0 0 tcpEndpointConfig a0 (entries (listenCarried inc.agreed inc.log)) false t uc
                het0 hno0 (fun e he => hinc_time_le e (mem_entries_listenCarried_local inc.agreed inc.log e he)) huc (fun h => absurd h hne_stat)⟩
      snd_sync := fun hft hlt => by rw [hproto, hst, hpres.send]; exact hrm.snd_sync (hst ▸ hft) (hpres.send ▸ hlt)
      unsent_syn_no_syns := fun hft hmax => by rw [hproto]; exact hrm.unsent_syn_no_syns (hst ▸ hft) (hpres.send ▸ hmax)
      rcv_sync := fun hft hns => by
        rw [hproto]
        simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using hrm.rcv_sync (hst ▸ hft) (hst ▸ hns)
      rx_ack_window_sync := fun hft => by rw [hproto, hstep.has_rx_ack, hstep.last_rx_ack]; exact hrm.rx_ack_window_sync (hst ▸ hft)
      rx_urgent_sync := fun hft hns hnf => by
        rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold]
        exact hrm.rx_urgent_sync (hst ▸ hft) (hst ▸ hns) (hpres.recv ▸ hnf)
      ts_sync := fun hft hst_on => by
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hrm.ts_sync (hst ▸ hft) (hpres.agreed ▸ hst_on)
        have htsb : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := by rw [hsc]
        have htsba : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [hsc]
        refine ⟨by rw [hproto, hst]; exact p1,
          by rw [htsb]; exact p2,
          by rw [htsba]; exact Nat.le_trans p3 hnow_ge,
          by rw [hproto]; exact p4,
          by rw [hproto, htsb, htsba]; exact p5,
          by rw [hproto, htsba]; exact p6,
          fun tc htc => ?_⟩
        rw [hproto] at htc
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
        refine ⟨by rw [hpres.ts_recent]; exact q1, by rw [hpres.last_ack_sent]; exact q2,
          by rw [hpres.recv_cold]; exact q3,
          fun hv => by
            have hrp : row'.recv_cold = row.recv_cold := hpres.recv_cold
            rw [hrp]; exact Nat.le_trans (q4 hv) (Nat.sub_le_sub_right hnow_ge _),
          by rw [hpres.last_ack_sent, hpres.recv]; exact q5,
          by rw [hpres.last_ack_sent, hpres.recv]; exact q6⟩
      agreed_sync := fun hft hns => by rw [hproto, hpres.agreed, hpres.ends]; exact hrm.agreed_sync (hst ▸ hft) (hst ▸ hns)
      our_syns_ws := fun hcr => by rw [hproto] at hcr ⊢; exact hrm.our_syns_ws hcr
      owed_sync := fun hft => by rw [hproto, hpres.ack_owed, hpres.recv, hpres.send]; exact hrm.owed_sync (hst ▸ hft)
      receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hrm.receive_mss_ok (hst ▸ hft)
      path_room := fun e he => by rw [hproto] at he; exact hrm.path_room e he
      syn_unacked_no_text := fun hft hu hfw => by rw [hpres.send_buffer]; exact hrm.syn_unacked_no_text (hst ▸ hft) (hpres.send ▸ hu) (hst ▸ hfw)
      syn_ack_peer_sync := fun hft hst' hu => by rw [hproto, hpres.recv]; exact hrm.syn_ack_peer_sync (hst ▸ hft) (hst ▸ hst') (hpres.send ▸ hu)
      ecn_setup_syn_ack := fun hft hecn hu => by rw [hproto]; exact hrm.ecn_setup_syn_ack (hst ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ hu)
      early_above_next := fun hft => by rw [hpres.early, hpres.recv]; exact hrm.early_above_next (hst ▸ hft)
      kept_fin_backed := fun hft => by
        simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using hrm.kept_fin_backed (hst ▸ hft)
      rx_urgent_floor := fun hft hns hnf => by
        rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold]
        exact hrm.rx_urgent_floor (hst ▸ hft) (hst ▸ hns) (hpres.recv ▸ hnf)
      crossing_offers := fun hft hest hcr hns => by
        rw [hproto] at hest hcr hns ⊢; rw [hpres.agreed]
        exact hrm.crossing_offers (hst ▸ hft) hest hcr hns
      cong_sync := fun hft hest => by
        have hhist := rmi_snoc_status_or_setting_cong hrm hstep huc hft hest
        rw [hproto] at hest
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, _⟩ := hrm.cong_sync (hst ▸ hft) hest
        rw [hent, hproto]
        refine ⟨by rw [hcong, hpres.congestion]; exact c1,
          by rw [hpres.agreed, hpres.congestion]; exact c2,
          by rw [hpres.congestion, hpres.ends, hpres.agreed]; exact c3,
          by rw [hdup, hpres.congestion]; exact c4,
          by rw [hdup, hpres.congestion]; exact c5,
          by rw [hinr, hlep, hpres.congestion]; exact c6,
          by rw [hinr, hlep]; exact c7,
          ?_, by rw [hrrp, hpres.send, hpres.congestion]; exact c9,
          by rw [hstep.has_rx_ack]; exact c10,
          by rw [hstep.last_rx_ack]; exact c11, hhist⟩
        intro ep hep
        rw [hlep] at hep
        obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
        rw [hpres.send, hpres.congestion, hsc]
        exact ⟨e1, e2, e3, e4, e5, TcpLayerTopInv.round_part_append (es := [Entry.user t uc])
          (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
          e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
      ecn_sync := fun hft => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync (hst ▸ hft)
        rw [hproto, hent, hred, hpres.agreed, hstep.ecn_ece, hstep.ecn_cwr, hstep.ecn_red, hstep.ecn_th,
          hpres.send, hpres.timer_retx]
        refine ⟨e1, e2, e3, e4, e5, e6, e7,
          (fun hnt idx x m hget hpr hece helig hred0 c hcn hcw hno => by
            have hilt : idx < (entries inc.log).length :=
              TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
            rw [List.getElem?_append_left hilt] at hget
            rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at helig hred0 hcn
            have hno0 : ∀ j, idx < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
                (e'.ecnHoldExpiry? = none) := by
              intro j hij hjl e' hgj
              exact hno j hij (by simp; omega) e' (by rw [List.getElem?_append_left hjl]; exact hgj)
            have hres := e9 (hst ▸ hnt) idx x m hget hpr hece helig hred0 c hcn hcw hno0
            rw [TcpLayerTopHandshakeUserTrace.rtoAtReaction_snoc_user _ _ _ _ _ hilt]
            exact hres),
          TcpLayerTopInv.reductionWindow_keep e10
            (by unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl)
            hsn rfl rfl rfl rfl rfl⟩
      urgent_sync := fun hft => by rw [hent, hurg, hproto, hsc, hpres.send]; exact hrm.urgent_sync (hst ▸ hft)
      settings_sync := by
        rw [hent]
        exact ⟨hset_new.1, hset_new.2.1, hset_new.2.2.1, hset_new.2.2.2.1, hset_new.2.2.2.2.1,
          hset_new.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.2,
          by rw [hop, hpres.opened]; exact hrm.settings_sync.2.2.2.2.2.2.2.2.2⟩
      settings_reads := by rw [hent]; exact hreads_new
      alive_sync := fun hft => by
        obtain ⟨a1, a2, a3⟩ := hrm.alive_sync (hst ▸ hft)
        rw [hproto]
        refine ⟨Nat.le_trans hstep.probes_le a1, fun hon => ⟨?_, ?_, ?_⟩,
          fun live => by rw [hpres.send, hstep.probe_ans_eq]; exact a3 (hst ▸ live)⟩
        · intro r hr
          rcases hstep.last_heard_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle
          · rw [heq]; exact (a2 hon0).1 r hr
        · intro r hr
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle
          · rw [heq]; exact (a2 hon0).2.1 r hr
        · intro t0 ht0
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · obtain ⟨x, hx, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
            rw [← hxt]; exact Nat.le_trans (hmem_proto_time (.sent x) hx) hle
          · rw [heq]; exact (a2 hon0).2.2 t0 ht0
      ack_allowance_sync := fun hft hns => by
        rw [hproto, hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]
        exact hrm.ack_allowance_sync (hst ▸ hft) (hst ▸ hns)
      ack_timer_unacked := fun hft hns hne => by
        rw [hpres.recv]; exact hrm.ack_timer_unacked (hst ▸ hft) (hst ▸ hns) (hpres.timer_ack ▸ hne)
      syn_probe_unanswered := fun hft hu => by
        rw [hstep.probe_ans_eq]; exact hrm.syn_probe_unanswered (hst ▸ hft) (hpres.send ▸ hu)
      tw_una_max := fun htw => by rw [hpres.send]; exact hrm.tw_una_max (hst ▸ htw)
      tw_probe_clear := fun htw => hstep.probe_clear (hrm.tw_probe_clear (hst ▸ htw))
      tw_retransmit_clear := fun htw => by rw [hpres.timer_retx]; exact hrm.tw_retransmit_clear (hst ▸ htw)
      retrans_sync := fun hft hlt => by
        have hft0 : HasFourTuple row.state := hst ▸ hft
        have hlt0 : row.send.una.val < row.send.max.val := hpres.send ▸ hlt
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt0
        have hwf_i := (hRows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
        obtain ⟨hs_iss, hs_una, hs_nxt, _, _, _⟩ := hrm.snd_sync hft0 (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hs_iss]; rfl) hs_una hs_nxt hlt0 hwf_i.2.2.2.2.2.1
        rw [hent, hpres.send]
        have hst_eq : stalledSince inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold stalledSince
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        have hpr_eq : probeTransmissions inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold probeTransmissions
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        refine ⟨by rw [hst_eq, hpres.retrans_una]; exact r1,
          fun hon => hstep.out_sync hft hlt hon,
          by
            rw [TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h)
              (by intro _ _ _ h; cases h) (by intro _ _ h; cases h) hpr_eq, hstep.retrans_probe]
            exact r3, fun hadv hrep_on => ?_⟩
        have hadv0 : row.retrans.r1_advised = true := hpres.retrans_r1_adv hadv
        have hrep_row' : row'.settings.reports = conn.ReportSwitch.On := by
          have := hset_new.2.2.2.2.2.2.1; rw [hrep_on] at this
          cases he : row'.settings.reports <;> simp [he] at this ⊢
        have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
          rw [hrm.settings_sync.2.2.2.2.2.2.1, hstep.r1_adv_reports hadv hrep_row']
        obtain ⟨k, tk, hss0, hreach, hget⟩ := r4 hadv0 hrep0
        have hklt : k < (entries inc.log).length := hss0.1
        refine ⟨k, tk, TcpLayerTopHandshakeStatusSet.sameStall_snoc_user hnc hss0,
          by rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
          by rw [List.getElem?_append_left hklt]; exact hget⟩
      rto_sync := fun hft => by rw [hent, hrto, hpres.rtt]; exact hrm.rto_sync (hst ▸ hft)
      retrans_timer_ge_lastSend := fun hft hne hlt t0 r0 hls => by
        rw [hpres.send, hlastSend] at hls; rw [hpres.timer_retx]
        exact hrm.retrans_timer_ge_lastSend (hst ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt) t0 r0 hls
      last_send_rto := fun hft he y t0 r0 hout hls => by
        rw [hlastSend y] at hls; rw [hent, hrto]; rw [hproto] at he hout
        exact hrm.last_send_rto (hst ▸ hft) he y t0 r0 hout hls
      karn_sync := fun hft => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync (hst ▸ hft)
        rw [hent]
        refine ⟨fun hact => ?_, fun hoff hinact idx s0 n0 hidx hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨a1, a2, idx, s0, n0, hidx, hget, hst0, hss, honce, hocc⟩ := k1 (hstep.karn_eq ▸ hact)
          refine ⟨by rw [hpres.send, hstep.karn_eq]; exact a1, by rw [hpres.send, hstep.karn_eq]; exact a2,
            idx, s0, n0, by simp; omega, by rw [List.getElem?_append_left hidx]; exact hget,
            by rw [hstep.karn_eq]; exact hst0, by rw [List.take_append_of_le_length (Nat.le_of_lt hidx)]; exact hss,
            fun k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand => ?_, by rw [hstep.karn_eq]; exact hocc⟩
          have hk0_old : k0 < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget0 (by simp)
          rw [List.getElem?_append_left hk0_old] at hget0
          rw [List.take_append_of_le_length (Nat.le_of_lt hk0_old)] at hss0
          exact honce k0 hk0_old hne z0 n1 hget0 hss0 y0 hy0 (fun l0 hl1 hl2 => by
            have h0 := hstand l0 hl1 hl2; rwa [List.take_append_of_le_length (by omega)] at h0)
        · have hlt_old : idx < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
          rw [List.getElem?_append_left hlt_old] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt_old)] at hss
          have honce0 : sentOnce inc.agreed (entries inc.log) idx s0 := by
            intro k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand
            exact honce k0 (by simp; omega) hne z0 n1 (by rw [List.getElem?_append_left hk0]; exact hget0)
              (by rw [List.take_append_of_le_length (Nat.le_of_lt hk0)]; exact hss0) y0 hy0
              (fun l0 hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hstand l0 hl1 hl2)
          rw [hpres.send] at hy1 hy2
          rcases k2 (hpres.agreed ▸ hoff) (hstep.karn_eq ▸ hinact) idx s0 n0 hlt_old hget hss honce0 y hy1 hy2 hocc with
            ⟨k, tk, r0, hik, hkl, hgk⟩ | ⟨k, ek, hik, hkl, hgk, hmatch⟩
          · exact Or.inl ⟨k, tk, r0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk⟩
          · refine Or.inr ⟨k, ek, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk, ?_⟩
            cases ek <;> try exact hmatch
            simpa [List.take_append_of_le_length (Nat.le_of_lt hkl)] using hmatch
      sent_before := fun hft => by rw [hproto, textStart, hpres.send, hpres.send_buffer]; exact hrm.sent_before (hst ▸ hft)
      written_eq := fun hft => by rw [hent, hwr, hsn, textStart, hpres.send, hpres.send_buffer]; exact hrm.written_eq (hst ▸ hft)
      send_buf_bytes := fun hft => by rw [hent, hss, textStart, hpres.send, hpres.send_buffer]; exact hrm.send_buf_bytes (hst ▸ hft)
      recv_buf_bytes := fun hft hns => by rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold, hpres.recv_buffer]; exact hrm.recv_buf_bytes (hst ▸ hft) (hst ▸ hns)
      recv_early_bytes := fun hft hns => by rw [hproto, hpres.recv, hpres.recv_buffer, hpres.early]; exact hrm.recv_early_bytes (hst ▸ hft) (hst ▸ hns) }

/-- `TcpTopInvPlus` twin of `TcpLayerTopHandshakeStatusSet.step_status_or_setting_conn`. -/
private theorem reopenBody_latest_settings_local {Bf Rn : Type}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {saved : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now : Nat} {row' : conn.Conn Bf Rn}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
      saved settings prevMax ends stored now)
    (pair : inc'.pair = inc.pair)
    (matched : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc'.log) row')
    (keepAlive : row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (userTimeout : row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
      saved row'.settings prevMax ends stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair]
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩ := matched
  refine ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, ?_⟩
  replace body := body.2.2.2.2.2.2.2.2.2
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  exact ⟨keepAlive, userTimeout, body.2.2⟩

theorem step_status_or_setting_conn_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s i row)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' ((tcpHostForm config.receive_bytes key).clock l now))
    (hkept : SettingRecordsKept row row')
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsMatch tr row →
      TcpLayerTopHandshakeStatusSet.SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hreads_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsReads tr row →
      TcpLayerTopHandshakeStatusSet.SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up)
    (hdown : downs xs = []) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeStatusSet.step_status_or_setting_conn
    now eff i row row' uc H.toRel heff hslot hne_cl hfields hcnt_eq hrow_eq hstep hnow_ge hnow_le
    huc hsettings_new hreads_new hbelow habove hup hdown
  refine ⟨?_, hAt, hOT⟩
  have hpres := hstep.preserves
  have hnc_uc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, H.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hwf_i := hRows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => exact (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, hgp⟩
      exact ⟨inc, hlast, hm, hgp⟩
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hinc_ex
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last
      have hl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc_uc]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have htime_host : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ e ∈ entries inc.log, e.time ≤ t := fun e he0 =>
    Nat.le_trans (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR H.clock_inv.host_time_le hrm.in_names inc hinc_mem e he0)
      (by rw [ht_eq_eff]; exact hclk_le)
  have hlive_uc : uc = .status → connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    intro _
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      have hls := (hrm.listen_sync hst).2.1
      unfold listening at hls
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
      have hopen : (entries inc.log).any Entry.openCall = true := by
        have hlc := hls.1.1.1
        unfold lastCall at hlc
        have hx := List.mem_of_head? hlc
        obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hx
        apply List.any_eq_true.mpr
        refine ⟨e, List.mem_reverse.mp he, ?_⟩
        cases e with
        | user _ c => cases c <;> simp [Entry.openCall] at hmap ⊢
        | _ => simp at hmap
      unfold connectionLive
      simp [hopen, show ended (proj (entries inc.log)) = false from hrm.not_ended]
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_or_setting
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc htrace hrm.no_pending_obl hent_le huc hlive_uc
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, fun x hx => by
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial,
     by show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
        rw [hinc'_entries]; exact htrace'⟩
  have hres_own_proj : ∀ bs : List (Inc Msg),
      proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc'])))) =
      proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc])))) := by
    intro bs
    cases bs with
    | nil =>
      simp only [List.nil_append, List.map_singleton, resumedOwn, Inc.toConn, inc']
      split
      · rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry,
            TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc_uc]
      · rfl
    | cons b rest => rfl
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    generalize init = xs at h0 ⊢
    induction xs with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at h0 ⊢
        refine ⟨fun hst0 net0 hnet0 => ?_, trivial⟩
        obtain ⟨r1, r2, r3, r4, r5⟩ := h0.1 hst0 net0 hnet0
        exact ⟨r1, by rw [hinc'_proto]; exact r2, by rw [hinc'_proto]; exact r3,
          by rw [hinc'_proto]; exact r4, by simpa only [hinc'_proto] using r5⟩
      | cons b bs =>
        simp only [List.cons_append, IncReopens] at h0 ⊢
        refine ⟨fun hst0 net0 hnet0 => ?_, ih h0.2⟩
        rw [hres_own_proj bs]
        exact h0.1 hst0 net0 hnet0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
      (awaitsAt nm (toHostLog l ++ [he])) = recordAt cs (toHostLog l) nm := by
    have haw : awaitsAt nm (toHostLog l ++ [he]) = awaitsAt nm (toHostLog l) :=
      TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg
        (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    rw [haw]; unfold recordAt stateOf; rw [hcs_nm]
    have hge_init : TcpLayerTopHandshakeHostLog.totalOwn init ≤ (subLog nm (toHostLog l)).length := by
      rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append]; omega
    rw [TcpLayerTopHandshakeHostLog.current_append_right init [inc'] (by simp) (by omega),
        TcpLayerTopHandshakeHostLog.current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm (toHostLog l)).length - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length := by
      rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
        TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
    have hsub1 : (subLog nm (toHostLog l)).length + 1 - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    rw [List.take_of_length_le (by simp)]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.proj_entries_snoc_user _ _ _ hnc_uc]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]
    have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = activeOpen (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.activeOpen_snoc_status_or_setting _ t uc huc]
    simp [hp1, hl1, ha1]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    exact TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hR nm tg init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto] at hend; exact absurd hend (by rw [hrm.not_ended]; decide))
      hreop'
      (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;>
        simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg])
      hinc'_ok (by simp [EvOk, tg]) hnot_open htime_host
      (fun nm' p hne hp => by
        rw [hstate_same] at hp
        have hu := hR.2.2.2.1 (toHostLog l).length nm nm' p hne.symm
        simpa using hu (by simpa using hp))
      (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))
  have hsm0 : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log) row := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, _⟩ := hrm.settings_sync
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rmi_snoc_status_or_setting hRows hslot hrm hstep hnow_ge huc hno'
      (hsettings_new (entries inc.log) hsm0)
      (hreads_new (entries inc.log) hrm.settings_reads) hent_le
  have hRec' : RecordsInv laws s' cs' := by
    refine recordsInv_step (row' := row') hRec hcnt_eq (fun j hj => by rw [hrow_eq j]; simp [hj])
      (fun n hn => by simp [cs', nm, hn]) hslot (by rw [hrow_eq i]; simp) ?_
    intro old
    have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
    rw [hid_eq]; rw [hcs_nm] at old; simp only [cs', ↓reduceIte]
    exact LastRecords.of_snoc old (ReopenKept.of_same hpres.state hpres.reopen hnow_ge)
      (fun hrr => rowRecords_of_rowStepOk hrr hstep hkept hnow_ge huc rfl hinc'_entries)
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append]
    have hns : names [he] = [nm] := by simp [names, he]
    rw [hns, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (i = j ∧ row' = rj) ∨ (j ≠ i ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hi_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt_eq, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow_eq j] at hr'
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact ⟨n_cnt, hcnt_eq.trans hcnt_s, hi_lt, by rw [hrow_eq i]; simp⟩
      · exact ⟨n', hcnt_eq.trans hn', hjlt, by rw [hrow_eq j]; simp [hj, hr']⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hn : n = nm
    · subst hn; exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg
        (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    · exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hn) (toHostLog l) tg
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq]; exact h4, h5, by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq]; exact h5, h6, h7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq] at h4; exact h4, h5, by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at h6; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq] at h5; exact h5, h6, h7⟩ }
  have hslot_ne_nm : ∀ j rj, j ≠ i → slotRecordId j rj ≠ nm := fun j rj hji heq =>
    hji (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
  have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ i ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne_j, hlast_j, hrm_j⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
    · rw [hid_eq] at hlast_j
      simp only [cs', ↓reduceIte, List.getLast?_concat, Option.some.injEq] at hlast_j
      exact Or.inl ⟨rfl, rfl, hlast_j⟩
    · have hne_n := hslot_ne_nm j rj hji
      simp only [cs', hne_n, ↓reduceIte] at hlast_j
      exact Or.inr ⟨hji, hsj0, hne_j, hlast_j, hrm_other_back _ _ _ hne_n hrm_j⟩
  have hreop_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllReopenClean (cs' n) := by
    intro n hn c0 hc0 y m hre
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) y m hre
      · exact hRows.reopen_no_syn_data nm hn inc hinc_mem y m hre
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.reopen_no_syn_data n hn c0 hc0 y m hre
  have hlis_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hns
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.listen_start_clean nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hns
      · have hns0 : nextStart inc.toConn = .listen := by
          unfold nextStart Conn.proto at hns ⊢
          rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto] at hns
          exact hns
        have hsp := hRows.listen_start_clean nm hn inc hinc_mem hns0
        rw [Uniq.startPrefix_proj_eq_takeWhile] at hsp ⊢
        rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto]
        exact hsp
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.listen_start_clean n hn c0 hc0 hns
  have hws' : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs' n, Uniq.SynsWsConsistent c0.proto := by
    intro n hn c0 hc0
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci)
      · rw [hinc'_proto]; exact hRows.all_syns_ws nm hn inc hinc_mem
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.all_syns_ws n hn c0 hc0
  have hRows' : RowsInv mem laws config key s' cs' (l ++ [ev]) :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
      gen_mono := fun j rj g hsj hnm => by
        rw [hnames_iff] at hnm
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.generation]; exact hRows.gen_mono i row g hslot hnm
        · exact hRows.gen_mono j rj g hsj0 hnm
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.cold_mask_sound
        · exact hRows.cold_mask_sound j rj hsj0
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.reset]; exact hRows.live_no_reset i row hslot (hpres.state ▸ hne)
        · exact hRows.live_no_reset j rj hsj0 hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.reports_close]; exact hRows.live_no_close_report i row hslot (hpres.state ▸ hne)
        · exact hRows.live_no_close_report j rj hsj0 hne
      est_fin_none := fun j rj hsj hst => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.send]; exact hRows.est_fin_none i row hslot (hpres.state ▸ hst)
        · exact hRows.est_fin_none j rj hsj0 hst
      est_recv_fin := fun j rj hsj hst => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.recv]; exact hRows.est_recv_fin i row hslot (hpres.state ▸ hst)
        · exact hRows.est_recv_fin j rj hsj0 hst
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.recv_buffer]; exact hRows.rx_shift_eq i row hslot
        · exact hRows.rx_shift_eq j rj hsj0
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hstep.retrans_r2_syn]; exact hRows.retrans_limits_wf i row hslot
        · exact hRows.retrans_limits_wf j rj hsj0
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.state, hpres.send]; exact hRows.syn_una_iss_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.syn_una_iss_sync j rj hsj0 hft
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
            congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer }) hpres.send_cold
          rw [hsc, hpres.ends]; exact hRows.ts_offset_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.ts_offset_sync j rj hsj0 hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.agreed, hpres.state]; exact hRows.receive_shift_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.receive_shift_sync j rj hsj0 hft
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.state, hpres.send, hpres.recv, hpres.recv_buffer, hpres.agreed, hpres.early]
          exact hRows.pre_sync_clean i row hslot
        · exact hRows.pre_sync_clean j rj hsj0
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · unfold textStart; rw [hpres.send, hpres.send_buffer]
          exact hRows.send_max_le_buf i row hslot (hpres.state ▸ hft)
        · exact hRows.send_max_le_buf j rj hsj0 hft
      reopen_no_syn_data := hreop_clean'
      listen_start_clean := hlis_clean'
      all_syns_ws := hws'
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
        · refine ⟨hpres.recv_buffer ▸ hwf_i.1, hpres.send_buffer ▸ hwf_i.2.1,
            hpres.recv_buffer ▸ hwf_i.2.2.1, hpres.send_buffer ▸ hwf_i.2.2.2.1,
            hpres.early ▸ hwf_i.2.2.2.2.1, hpres.sacked ▸ hwf_i.2.2.2.2.2.1,
            by unfold TcpLayerSackInv.SackBoardInv
               change TcpLayerSackInv.RunsInv (runsLaw laws) row'.sacked row'.send.una.val row'.send.max.val
               rw [hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
            by rw [hpres.early, hpres.recv, hpres.recv_buffer]; exact hwf_i.2.2.2.2.2.2.2.1,
            hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms,
            hstep.idle_off_iff, fun hcl => absurd (hpres.state ▸ hcl) hne_cl,
            fun hli => ⟨hstep.listen_wake hli, inc', by rw [hid_eq]; simp [cs'], by rw [hid_eq]; exact hrm',
              by rw [hpres.generation]; exact hgen_pos⟩,
            fun hft => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _, _, _, _⟩ :=
            hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hpres.state ▸ hft)
          have ht := hstep.idle_times_le hft
          refine ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2, by rw [hpres.send]; exact a3,
            by rw [hpres.send]; exact a4, by rw [hpres.send]; exact a5, by rw [hpres.send]; exact a6,
            by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8, by rw [hpres.agreed]; exact a9,
            by rw [hpres.agreed]; exact a10, by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
            by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14, by rw [hpres.recv, hpres.agreed]; exact a15,
            by rw [hpres.recv]; exact a16, by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
            by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20, ht.1,
            by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, ht.2.1, ht.2.2,
            by unfold TxChecksumAndMtuOk; rw [hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
            by unfold CongestionWf; rw [hpres.congestion]; exact a26,
            fun at' hat => by unfold textStart; rw [hpres.send, hpres.send_buffer]; exact a27 at' (hpres.send ▸ hat),
            by rw [hpres.recv, hpres.recv_buffer]; exact a28,
            by rw [hstep.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
            inc', by rw [hid_eq]; simp [cs'], by rw [hid_eq]; exact hrm', by rw [hpres.generation]; exact hgen_pos⟩
        · have hne_n := hslot_ne_nm j rj hji
          have hwf := hRows.slot_wf j rj hsj0
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨w, c0, hlast, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨w, c0, by simp [cs', hne_n, hlast], hrm_other _ _ _ hne_n hm, hg⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hg⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, by simp [cs', hne_n, hlast],
              hrm_other _ _ _ hne_n hm, hg⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        have hn0 := (hnames_iff n).mp hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hci | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hci
            · exact absurd ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hpres.state]; exact hne_cl, hid_eq, hrm'⟩ hnot_own
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
          by_cases hji : j = i
          · subst hji
            have hr_eq : rj = row := Option.some.inj (ok_inj ((slotSome_row hsj).symm.trans (slotSome_row hslot)))
            subst hr_eq; subst hid
            have hc0' : c0 ∈ cs' nm := hc0
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0'
            rcases hc0' with hci | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm] at hlink
              have hend0 := TcpLayerTopTimersTickFrameLog.ended_of_dropLast none (init ++ [inc]) hlink c0 (by simpa using hci)
              rw [hrm_j.not_ended] at hend0; cases hend0
            · exact hnot_own ⟨j, row', (hslot_cases j row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hpres.state]; exact hne_cl, hid_eq, hrm'⟩
          · have hne_n : n ≠ nm := hid ▸ hslot_ne_nm j rj hji
            exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hne_j, hid,
              hrm_other _ _ _ hne_n hrm_j⟩
        obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' =>
          closed_ack_of_recoverable_latest_local hR' (hreop_clean' n hn) (hlis_clean' n hn)
            (hws' n hn c0 hc0)
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn hc0 hend⟩
      unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 hf1 hf2 => by
        rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
          rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hij
        · rw [hpres.ends]; exact hRows.unique_tcb i j2 row r2 hij hslot h2 (hpres.state ▸ hf1) hf2
        · rw [hpres.ends]; exact hRows.unique_tcb j1 i r1 row hij h1 hslot hf1 (hpres.state ▸ hf2)
        · exact hRows.unique_tcb j1 j2 r1 r2 hij h1 h2 hf1 hf2
      unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
        rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
          rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hij
        · rw [hpres.bound]; exact hRows.unique_listen i j2 row r2 hij hslot h2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp')
        · rw [hpres.bound]; exact hRows.unique_listen j1 i r1 row hij h1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp')
        · exact hRows.unique_listen j1 j2 r1 r2 hij h1 h2 hl1 hl2 hp'
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hji, ha0⟩
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ :=
            hRows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
          have hpre_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by rw [← hcs_nm, hcs_eq]; simp
            exact (List.append_inj' h1 rfl).1
          refine ⟨by rw [hpres.state]; exact r1, r2, sv, pre, prev, by rw [hpres.reopen]; exact hsv,
            by rw [hid_eq]; simp [cs', hpre_eq], ?_⟩
          have hbody1 := TcpLayerTopTimersTickSlot.reopenBody_now_mono hbody hnow_ge
          have hbody2 := reopenBody_latest_settings_local (inc' := inc') (row' := row')
            hbody1 rfl (by rw [hinc'_entries]; exact hsettings_new (entries inc.log) hsm0)
            hstep.keep_alive_ms hstep.user_timeout_ms
          simpa [hpres.reopen, hpres.ends, hpres.recv_buffer] using hbody2
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ := hRows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨r1, r2, sv, pre, prev, hsv, by simp [cs', hslot_ne_nm j rj hji, hcs_eq], hbody⟩ }
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · obtain ⟨ta, hta, hle⟩ := hNB.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.timer_retx ▸ hne)
          exact ⟨ta, Nat.le_trans hta hnow_ge, by rw [hpres.rtt, hpres.timer_retx]; exact hle⟩
        · exact hNB.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · obtain ⟨ta, hta, hle⟩ := hNB.persist_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.timer_persist ▸ hne)
          exact ⟨ta, Nat.le_trans hta hnow_ge, by rw [hpres.timer_persist]; exact hle⟩
        · exact hNB.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · have hw := (hNB.persist_at_una i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono (after := s'.clock) (by rw [hf_clk]; exact hclk_le)
          simpa [PersistWake, hpres.timer_persist, hpres.send, hpres.agreed] using hw
        · exact (hNB.persist_at_una j rj c0 ha0).clock_mono (after := s'.clock) (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto, hpres.timer_tw]
          change _ ∧ row'.incarnation.tw_at_far = _
          rw [hpres.tw_at_far]
          exact hNB.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
        · exact hNB.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.timer_tw]
          change _ ∧ row'.incarnation.tw_at_far = false
          rw [hpres.tw_at_far]; exact hNB.time_wait_only i row hslot (hpres.state ▸ hne)
        · exact hNB.time_wait_only j rj hsj0 hne
      user_timeout_valid := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.ut_valid
        · exact hNB.user_timeout_valid j rj hsj0
      idle_positive_and_eligible := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.idle_pos_elig
        · exact hNB.idle_positive_and_eligible j rj hsj0
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.idle_deadlines
        · exact hNB.idle_deadlines_exact j rj hsj0
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.rtt_config]; exact hNB.rtt_min_floor i row hslot
        · exact hNB.rtt_min_floor j rj hsj0
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · have hw0 := hNB.timers_wake_eq i row hslot
          have hw_set := hpres.timers_settled (by simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
          simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
        · exact hNB.timers_wake_eq j rj hsj0 }
  have hDue' : DueInv mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hne
          rcases hDue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with d1 | d2
          · exact Or.inl (hpres.owes_mono d1)
          · exact Or.inr (by rw [hpres.cold_deferred]; exact d2)
        · exact hDue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.active_open_syn_due i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.state ▸ hss) (hpres.send ▸ hnx) with (d1 | d2) | ⟨hlt, hr | hfar⟩
          · exact Or.inl (Or.inl (hpres.owes_mono d1))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact d2))
          · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
          · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _))⟩
        · exact (hDue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hrx hna hno
          obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed i row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hrx hna hno
          refine ⟨by rw [hpres.state]; exact c1, by rw [hpres.state]; exact c2, by rw [hpres.state]; exact c3, ?_⟩
          rcases c4 with ⟨ha1, ho⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
          · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho⟩
          · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, by rw [hpres.cold_deferred]; exact hcd,
              by rw [hid_eq, hf_clk]; exact hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
        · obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed j rj c0 idx rx ha0 hrx hna hno
          refine ⟨c1, c2, c3, ?_⟩
          rcases c4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, by rw [hf_clk]; exact d2c.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at ht0
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ ht0
          refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
          rcases hdisj with (ho | hcd) | hr | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
          · exact Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le))
        · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 ha0 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      zwp_armed := fun j rj c0 b ha hpw hpos => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw (hpres.send_buffer ▸ hpos)
          refine ⟨fun hu => ?_, fun hu => ?_⟩
          · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
            · exact Or.inl (Or.inl (hpres.owes_mono ho))
            · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
            · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
            · exact Or.inr (Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le)))
          · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
            · exact Or.inl (Or.inl (hpres.owes_mono ho))
            · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
            · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
            · exact Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le))
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b ha0 hpw hpos
          refine ⟨fun hu => ?_, fun hu => ?_⟩
          · rcases h1 hu with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hu with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      fin_queued_ready := fun j rj c0 ha hq hum hbl => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.fin_queued_ready i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.send ▸ hq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl) with d1 | d2
          · exact Or.inl (hpres.owes_mono d1)
          · exact Or.inr (by rw [hpres.cold_deferred]; exact d2)
        · exact hDue.fin_queued_ready j rj c0 ha0 hq hum hbl
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.fin_queued_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hq) with
            (ho | hcd) | hne | hp | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
          · exact Or.inr (Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp)))
          · exact Or.inr (Or.inr (Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _))))
        · rcases hDue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
      unsent_progress := fun j rj c0 ha hft hns hpos hum => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.unsent_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
            (ho | hcd) | hp | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
          · exact Or.inr (Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _)))
        · rcases hDue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
      pending_reset_tracked := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hpres.owes_mono (hDue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
        · exact hDue.pending_reset_tracked j rj hsj0 hne
      pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hRel'.no_wire_close, hRel'.open_first⟩

/-- **Field 6 (`call_status`) — EXACT `RecordsPreserved.call_status` signature.** -/
theorem call_status_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h) :
    CallOblPlus mem laws config key s l h now (.Status nm, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ans, hans, hcases⟩ := TcpLayerTopHandshakeSpecs.host_status_spec laws.rows s1 nm
  rcases hcases with ⟨row, ho, hgen, hne_cl, st, _, rfl⟩ | ⟨href, rfl⟩
  · obtain ⟨cs, _, hRows, hNB, _⟩ := H.witness
    obtain ⟨n, hn, _⟩ := hRows.1.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (Nat.le_of_not_lt hge)
      rw [ho] at hnone; cases ok_inj hnone
    have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
    have hwf_i := hRows.1.slot_wf nm.row row hslot
    have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
    have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) = ok ((.Status st, out), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hans, bind_ok])
    have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
    have hstep_stat : TcpLayerTopHandshakeStatusSet.RowStepOk row row
        ((tcpHostForm config.receive_bytes key).clock l now) :=
      { preserves := TcpLayerTopHandshakeRowSpecs.settingPreserves_refl row
        reports_urg_rem := rfl, retrans_probe := rfl, has_rx_ack := rfl, last_rx_ack := rfl,
        ecn_ece := rfl, ecn_cwr := rfl, ecn_red := rfl, ecn_th := rfl, karn_eq := rfl,
        probe_ans_eq := rfl, probes_le := Nat.le_refl _, probe_clear := id,
        last_heard_ok := fun hon => Or.inr ⟨hon, rfl⟩,
        ka_from_ok := fun hon => Or.inr ⟨hon, rfl⟩,
        out_sync := fun hft hlt hon => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt).2.1 hon,
        r1_adv_reports := fun _ h0 => h0,
        cold_mask_sound := hRows.1.cold_mask_sound nm.row row hslot,
        ack_delay_le := hwf_i.2.2.2.2.2.2.2.2.1,
        challenge_le := hwf_i.2.2.2.2.2.2.2.2.2.1,
        keep_alive_ms := hwf_i.2.2.2.2.2.2.2.2.2.2.1,
        user_timeout_ms := hwf_i.2.2.2.2.2.2.2.2.2.2.2.1,
        idle_off_iff := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1,
        listen_wake := fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1,
        idle_times_le := fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
          exact ⟨t1, t2, t3⟩,
        idle_deadlines := hNB.idle_deadlines_exact nm.row row hslot,
        ut_valid := hNB.user_timeout_valid nm.row row hslot,
        idle_pos_elig := hNB.idle_positive_and_eligible nm.row row hslot,
        syn_opts_ok := fun _ => ⟨rfl, rfl⟩,
        retrans_r2_syn := rfl }
    obtain ⟨hPlus', hAt, hOT⟩ := step_status_or_setting_conn_plus (s' := s1)
      (xs := [.above (.call (.Status nm, data, out)), .up (.answer (.Status st, out))])
      now eff nm.row row row .status H heff hslot hne_cl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl (fun j => by by_cases hji : j = nm.row <;> simp [hji, s1, ho])
      hstep_stat (settingRecordsKept_refl row)
      (Nat.le_refl _) (Nat.le_trans (H.clock_inv.row_now_le nm.row row hslot) hclk_le)
      trivial
      (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h1
        · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h2
        · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h3
        · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h4
        · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h5
        · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h6 hne
        · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h7
        · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h8
        · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl]; exact h9)
      (fun tr prior => TcpLayerTopHandshakeStatusSet.settingsReads_snoc_other rfl (by simp [Entry.setting, UserCall.isSetting]) prior)
      (by simp [tookBelow])
      (by simp [tookAbove, tcpReading, hnm_eq, UserCall.toAsk])
      (by simp only [ups, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
      (by simp [downs])
    exact ⟨(.Status st, out), s1, _, hcall, hPlus', hAt, hOT⟩
  · have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hans, bind_ok])
    exact callOblPlus_of_refused_rowsEquiv now eff (.Status nm) data out .ConnectionDoesNotExist
      .connectionDoesNotExist H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial

private theorem rowStepOk_of_settingWf_local {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {t : Nat}
    (hwf : TcpLayerTopHandshakeStatusSet.SettingWf { row with now := row'.now } row' setting)
    (ht_le : t ≤ row'.now.val) :
    TcpLayerTopHandshakeStatusSet.RowStepOk row row' t where
  preserves := hwf.preserves
  reports_urg_rem := hwf.reports_urg_rem
  retrans_probe := hwf.retrans_probe
  has_rx_ack := hwf.has_rx_ack
  last_rx_ack := hwf.last_rx_ack
  ecn_ece := hwf.ecn_ece
  ecn_cwr := hwf.ecn_cwr
  ecn_red := hwf.ecn_red
  ecn_th := hwf.ecn_th
  karn_eq := hwf.karn_eq
  probe_ans_eq := hwf.probe_ans_eq
  probes_le := hwf.probes_le
  probe_clear := hwf.probe_clear
  last_heard_ok := fun hon => (hwf.last_heard_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  ka_from_ok := fun hon => (hwf.ka_from_eq hon).imp (fun heq => by rw [heq]; exact ht_le) id
  out_sync := hwf.out_sync
  r1_adv_reports := hwf.r1_adv_reports
  cold_mask_sound := hwf.cold_mask_sound
  ack_delay_le := hwf.ack_delay_le
  challenge_le := hwf.challenge_le
  keep_alive_ms := hwf.keep_alive_ms
  user_timeout_ms := hwf.user_timeout_ms
  idle_off_iff := hwf.idle_off_iff
  listen_wake := hwf.listen_wake
  idle_times_le := hwf.idle_times_le
  idle_deadlines := hwf.idle_deadlines
  ut_valid := hwf.ut_valid
  idle_pos_elig := hwf.idle_pos_elig
  syn_opts_ok := hwf.syn_opts_ok
  retrans_r2_syn := hwf.preserves.retrans_r2_syn

private theorem tos_mask_div4_local (v : U8) : (v &&& 252#u8).val / 4 = v.val / 4 := by
  have hbv : (v.bv &&& 252#8) >>> 2 = v.bv >>> 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases h : 2 + i < 8
    · have h252 : (252#8 : BitVec 8).getLsbD (2 + i) = true := by
        match k : 2 + i with
        | 0 | 1 => omega
        | 2 | 3 | 4 | 5 | 6 | 7 => rfl
        | _ + 8 => omega
      simp [h252]
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]; simp
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
  change (v.bv &&& 252#8).toNat / 2 ^ 2 = v.bv.toNat / 2 ^ 2
  exact hnat

/-- **Field 7 (`call_set`) — EXACT `RecordsPreserved.call_set` signature.**
Modular on `SettingPreserves` / `SettingWf` / `RowStepOk` / `SettingRecordsKept`
(using `TcpLayerUser.set_timestamps_readback` cleanly for `.Timestamps`). -/
theorem call_set_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h) :
    CallOblPlus mem laws config key s l h now (.Set nm setting, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    have hb := laws.rows.2.2.2 s1.rows nm.row back hmut
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [Tcp.host_set, s1, hmut, bind_ok, uncurry_apply_pair, hb])
    exact callOblPlus_of_refused_rowsEquiv now eff (.Set nm setting) data out
      .ConnectionDoesNotExist .connectionDoesNotExist H heff hcall
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | some row =>
    by_cases hbad : row.generation ≠ nm.generation ∨ row.state = .Closed
    · have hset : Tcp.host_set mem s1 eff nm setting =
          ok (.Refused .ConnectionDoesNotExist, { s1 with rows := back (some row) }) := by
        unfold Tcp.host_set; rw [hmut, bind_ok]; simp only [uncurry_apply_pair]
        cases hst : row.incarnation.state with
        | Closed => simp only [bind_ok, Bool.true_or, ↓reduceIte]
        | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hg : row.generation ≠ nm.generation := hbad.resolve_right (by change row.incarnation.state ≠ .Closed; rw [hst]; simp)
          simp only [bind_ok, Bool.false_or, bne_iff_ne, hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
          ok ((.Refused .ConnectionDoesNotExist, out), { s1 with rows := back (some row) }) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset, bind_ok]; simp only [uncurry_apply_pair])
      obtain ⟨hc1, hr1⟩ := laws.rows.2.1 s1.rows nm.row row back hmut row
      have heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem
          { s1 with rows := back (some row) } { s with clock := eff } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc1, fun j => by
          rw [hr1 j]; by_cases hj : j = nm.row <;> simp [hj, s1, ho]⟩
      exact callOblPlus_of_refused_rowsEquiv now eff (.Set nm setting) data out
        .ConnectionDoesNotExist .connectionDoesNotExist H heff hcall heq trivial
    · push Not at hbad
      obtain ⟨hgen, hne_cl⟩ := hbad
      obtain ⟨cs, _, hRows, hNB, _⟩ := H.witness
      obtain ⟨n, hn, _⟩ := hRows.1.count_ok
      have hlt : nm.row.val < n.val := by
        by_contra hge
        have hnone := laws.rows.2.2.1 s.rows n nm.row hn (Nat.le_of_not_lt hge)
        rw [ho] at hnone; cases ok_inj hnone
      have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
      have hwf_i := hRows.1.slot_wf nm.row row hslot
      have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
      let i_now : U64 := if eff > row.now then eff else row.now
      have hi_now_eq : (if eff > row.now then ok eff else ok row.now) = ok i_now := by
        dsimp only [i_now]; split <;> rfl
      have hnow_ge : row.now.val ≤ i_now.val := by dsimp only [i_now]; split <;> scalar_tac
      have hnow_le : i_now.val ≤ eff.val := by
        have := Nat.le_trans (H.clock_inv.row_now_le nm.row row hslot) hclk_le
        dsimp only [i_now]; split <;> scalar_tac
      have heff_le_now : eff.val ≤ i_now.val := by dsimp only [i_now]; split <;> scalar_tac
      have ht_eq_eff : (tcpHostForm config.receive_bytes key).clock l now = eff.val := by
        rw [heff, H.clock_inv.clock_eq]; exact Nat.max_comm _ _
      let row_now : conn.Conn Bf Rn := { row with now := i_now }
      have hiss_row : HasFourTuple row_now.state → row_now.send.iss.val ≤ row_now.send.una.val :=
        fun hft => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
      obtain ⟨row1, happly, hwf1, hreads1⟩ := TcpLayerTopHandshakeStatusSet.apply_setting_wf
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_now setting
        (hRows.1.cold_mask_sound nm.row row hslot)
        hwf_i.2.2.2.2.2.2.2.2.1 hwf_i.2.2.2.2.2.2.2.2.2.1 hwf_i.2.2.2.2.2.2.2.2.2.2.1
        hwf_i.2.2.2.2.2.2.2.2.2.2.2.1 hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun hlis => (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1)
        (hNB.timers_wake_eq nm.row row hslot) hiss_row
        (fun hft => Nat.le_trans (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge)
        (fun hft => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
          exact ⟨Nat.le_trans t1 hnow_ge, Nat.le_trans t2 hnow_ge, Nat.le_trans t3 hnow_ge⟩)
        (fun hft hlt0 hon => by
          rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
          exact (hm.retrans_sync hft hlt0).2.1 hon)
        (hNB.idle_deadlines_exact nm.row row hslot) (hNB.user_timeout_valid nm.row row hslot)
        (fun hne => let ⟨he0, ta, hta, hlt'⟩ := hNB.idle_positive_and_eligible nm.row row hslot hne
          ⟨he0, ta, Nat.le_trans hta hnow_ge, hlt'⟩)
      have hkept1 : SettingRecordsKept row row1 := by
        obtain ⟨f1, f2, f3, f4, f5⟩ := apply_setting_records_fields
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row_now row1 setting hiss_row happly
        exact ⟨f1, f2, f3, f4, f5⟩
      have hset_res : Tcp.host_set mem s1 eff nm setting = ok (.Taken, { s1 with rows := back (some row1) }) := by
        unfold Tcp.host_set
        have hne_gen : (row.generation != nm.generation) = false := by simp [hgen]
        rw [hmut, bind_ok]; simp only [uncurry_apply_pair]
        cases hst : row.incarnation.state with
        | Closed => exact absurd hst hne_cl
        | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          simp only [hst, bind_ok, hne_gen, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            hi_now_eq, show ({ row with now := i_now } : conn.Conn Bf Rn) = row_now from rfl, happly]
      have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
          ok ((.Taken, out), { s1 with rows := back (some row1) }) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1, hset_res, bind_ok]; simp only [uncurry_apply_pair])
      obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
      have hrow1_now : row1.now = i_now := hwf1.preserves.now
      have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [hgen]
      have hstep1 : TcpLayerTopHandshakeStatusSet.RowStepOk row row1
          ((tcpHostForm config.receive_bytes key).clock l now) :=
        rowStepOk_of_settingWf_local (by simpa [row_now, hrow1_now] using hwf1)
          (by rw [ht_eq_eff, hrow1_now]; exact heff_le_now)
      have hdispatch_rfc : ∀ (uc : UserCall),
          TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc → uc ≠ .status →
          uc.toAsk = tcpSettingAsk setting →
          (∀ tr, TcpLayerTopHandshakeStatusSet.SettingsMatch tr row →
            TcpLayerTopHandshakeStatusSet.SettingsMatch
              (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row1) →
          CallOblPlus mem laws config key s l h now (.Set nm setting, data, out) := by
        intro uc huc hne_stat htoask hsyn
        obtain ⟨hPlus', hAt, hOT⟩ := step_status_or_setting_conn_plus
          (s' := { s1 with rows := back (some row1) })
          (xs := [.above (.call (.Set nm setting, data, out)), .up (.answer (.Taken, out))])
          now eff nm.row row row1 uc H heff hslot hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' hrow' hstep1 hkept1
          (by rw [hrow1_now]; exact hnow_ge) (by rw [hrow1_now]; exact hnow_le)
          huc hsyn (fun tr prior => TcpLayerTopHandshakeStatusSet.settingsReads_snoc_setting hreads1 htoask prior)
          (by simp [tookBelow]) (by simp [tookAbove, tcpReading, hnm_eq, htoask])
          (by
            have hup_uc : (HostEv.conn (Message := Msg) (slotRecordId nm.row row)
                ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up =
                [.user (slotRecordId nm.row row) .taken] := by
              cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc
              · exact absurd rfl hne_stat
              all_goals rfl
            rw [hup_uc]; simp only [ups, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
          (by simp [downs])
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hPlus', hAt, hOT⟩
      have hdispatch_typed (uc : UserCall)
          (other : match uc with
            | .setTimestampOffer _ | .setEcnOffer _ | .setAckDelay _
            | .setChallengeLimit _ | .setChallengeInterval _ => True | _ => False)
          (ask : uc.toAsk = tcpSettingAsk setting)
          (preserved : row1.nagle = row.nagle ∧ row1.settings.algorithm = row.settings.algorithm ∧
            row1.settings.r2_ms = row.settings.r2_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
            row1.keep_alive_ms = row.keep_alive_ms ∧ row1.settings.reports = row.settings.reports ∧
            row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit) :
          CallOblPlus mem laws config key s l h now (.Set nm setting, data, out) := by
        apply hdispatch_rfc uc
        · cases uc <;> first | contradiction | trivial
        · cases uc <;> first | contradiction | exact fun eq => nomatch eq
        · exact ask
        · intro tr prior
          obtain ⟨hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl⟩ := preserved
          unfold TcpLayerTopHandshakeStatusSet.SettingsMatch at prior ⊢
          cases uc <;> try contradiction
          all_goals
            simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
              ttlNow, settingsNow, Settings.read, lastCall, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.filterMap_cons] at prior ⊢
            rw [hnagle, hcubic, hr2, huserTimeout, hkeepAlive, hreports, htos, httl]
            exact prior
      have hdispatch_local_bump (hask : tcpSettingAsk setting = .setLocal) (hrow1_eq : row1 = row_now) :
          CallOblPlus mem laws config key s l h now (.Set nm setting, data, out) := by
        obtain ⟨hPlus', hAt, hOT⟩ := step_local_setting_bump_plus
          (s' := { s1 with rows := back (some row1) })
          now eff nm setting data out row i_now H heff hslot hgen hne_cl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hcnt' (by simpa [hrow1_eq] using hrow') (by simpa [row_now, hrow1_eq] using hwf1)
          hnow_ge hnow_le hask
        exact ⟨(.Taken, out), { s1 with rows := back (some row1) }, _, hcall, hPlus', hAt, hOT⟩
      have hfar_val : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
      cases setting with
      | Nagle on =>
        exact hdispatch_rfc (.setNagle on) trivial (by simp) rfl (fun tr ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.nagle_eq]; cases on <;> rfl
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Cubic on =>
        exact hdispatch_rfc (.setCubic on) trivial (by simp) rfl (fun tr ⟨h1, _, h3, h4, h5, h6, h7, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.cubic_eq]; cases on <;> rfl
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | R2Ms ms =>
        have hr2_ms_eq : row1.settings.r2_ms = ms := hwf1.r2_eq
        exact hdispatch_rfc (.setR2 (if ms.val = U64.max then none else some (.elapsed ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]
              rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (.elapsed ms.val)) rfl, hr2_ms_eq]
              by_cases hfar : ms = seq.FAR
              · simp [hfar, hfar_val, r2AboveR1]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                simp [hne, hfar, r2AboveR1, tcpEndpointConfig]
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | UserTimeoutMs ms =>
        obtain ⟨hut_iff, hut_fin⟩ := hwf1.ut_ms_set ms rfl
        exact hdispatch_rfc (.setUserTimeout (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val))) trivial (by simp) rfl
          (fun tr ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]
              rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ _ _ (if ms.val = U64.max then none else some (tcpClampIdleMs ms.val)) rfl]
              by_cases hfar : ms = seq.FAR
              · simp [hut_iff.mpr hfar, hfar, hfar_val]
              · have hne : ms.val ≠ U64.max := fun hv => hfar (UScalar.eq_of_val_eq (by rw [hv, hfar_val]))
                have h1ne : row1.user_timeout_ms ≠ seq.FAR := fun hf => hfar (hut_iff.mp hf)
                simp [hne, h1ne, hut_fin hfar]
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | KeepAliveMs ms =>
        obtain ⟨hka_iff, hka_fin⟩ := hwf1.ka_ms_set ms rfl
        by_cases hmax : ms.val = U64.max
        · have hfar : ms = seq.FAR := UScalar.eq_of_val_eq (by rw [hmax, hfar_val])
          have h1f := hka_iff.mpr hfar
          exact hdispatch_rfc (.setKeepAlive false U64.max) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (false, U64.max) rfl, h1f]; simp
              · intro hne; exact False.elim (hne h1f)
              · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
        · have hfar : ms ≠ seq.FAR := fun hf => hmax (by rw [hf, hfar_val])
          have h1ne : row1.keep_alive_ms ≠ seq.FAR := fun hf => hfar (hka_iff.mp hf)
          exact hdispatch_rfc (.setKeepAlive true (tcpClampIdleMs ms.val)) trivial (by simp) (by simp [tcpSettingAsk, hmax, UserCall.toAsk])
            (fun tr ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
              · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
              · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
              · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
              · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; simp [h1ne]
              · intro _; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (true, tcpClampIdleMs ms.val) rfl]; exact (hka_fin hfar).symm
              · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
              · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
              · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Reports on =>
        exact hdispatch_rfc (.setReports on) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ on rfl, hwf1.reports_en_eq]; cases on <;> rfl
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | Tos v =>
        exact hdispatch_rfc (.setDiffserv (v.val / 4)) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
          · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
          · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
          · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
          · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
          · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
            exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
          · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
          · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ (v.val / 4) rfl, hwf1.tos_eq]; exact (tos_mask_div4_local v).symm
          · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.hop_limit_eq]; exact h9)
      | HopLimit hl =>
        cases hl with
        | Default =>
          exact hdispatch_rfc (.setTtl 64) trivial (by simp) rfl (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
            · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
            · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
            · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
            · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
            · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
              exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
            · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
            · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
            · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some tr _ (.setTtl 64) _ (64 : Nat) rfl, hwf1.hop_limit_eq]; rfl)
        | Set v =>
          by_cases hv : v = 0#u8
          · have hrow1_eq : row1 = row_now := by
              unfold conn.Conn.apply_setting conn.Conn.set_hop_limit at happly
              simp only [hv, ↓reduceIte, bind_ok] at happly; exact (ok_inj happly).symm
            exact hdispatch_local_bump (by simp [tcpSettingAsk, hv]) hrow1_eq
          · have hv0 : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq h0)
            exact hdispatch_rfc (.setTtl v.val) trivial (by simp) (by simp [tcpSettingAsk, hv0, UserCall.toAsk])
              (fun tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [nagleOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.nagle_eq]; exact h1
                · simp only [cubicOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.cubic_eq]; exact h2
                · simp only [r2Now, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.r2_eq]; exact h3
                · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ut_ms_other (fun _ h0 => by cases h0)]; exact h4
                · simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]; exact h5
                · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.ka_ms_other (fun _ h0 => by cases h0)]
                  exact h6 (hwf1.ka_ms_other (fun _ h0 => by cases h0) ▸ hne)
                · simp only [reportsOn, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.reports_en_eq]; exact h7
                · simp only [diffservNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_none _ _ _ _ rfl, hwf1.tos_eq]; exact h8
                · simp only [ttlNow, settingsNow, Settings.read]; rw [TcpLayerTopHandshakeStatusSet.lastCall_snoc_some _ _ _ _ v.val rfl, hwf1.hop_limit_eq]; simp [hv])
      | R1Ms _ =>
        have hrow1_eq : row1 = row_now := by unfold conn.Conn.apply_setting at happly; exact (ok_inj happly).symm
        exact hdispatch_local_bump rfl hrow1_eq
      | Timestamps on =>
        exact hdispatch_typed (.setTimestampOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq), hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | Ecn on =>
        exact hdispatch_typed (.setEcnOffer on) trivial rfl
          ⟨hwf1.nagle_eq, hwf1.cubic_eq, hwf1.r2_eq,
            hwf1.ut_ms_other (fun _ eq => nomatch eq), hwf1.ka_ms_other (fun _ eq => nomatch eq),
            hwf1.reports_en_eq, hwf1.tos_eq, hwf1.hop_limit_eq⟩
      | AckDelayMs ms =>
        apply hdispatch_typed (.setAckDelay (min ms.val 200)) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_ackDelay_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckLimit limit =>
        apply hdispatch_typed (.setChallengeLimit limit.val) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeLimit_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ChallengeAckIntervalMs ms =>
        apply hdispatch_typed (.setChallengeInterval (if ms.val = 0 then 1 else ms.val)) trivial rfl
        rw [(TcpLayerTopHandshakeRowSpecs.apply_setting_challengeInterval_readback _ _ _ _ _ _).1] at happly
        obtain rfl := ok_inj happly
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end StatusSet

/-! ## Section 6: `call_open_passive` & `call_open_active` (EXACT `RecordsPreserved` signatures) -/

section OpenCalls

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpTopInvPlus` lift for `TcpLayerTopHandshakeOpen.step_flush_row_reset_owed`
(slot `at_` stays `.Closed`, `toHostLog` unchanged, `cs` unchanged). -/
theorem step_flush_row_reset_owed_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
    let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
    ∃ s_fl,
      Tcp.flush_row_reset mem { s with clock := eff } at_ = ok s_fl ∧
      s_fl.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_fl.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_fl.rows j =
        if j = at_ then ok (some row_fl) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      SlotSome mem s_fl at_ row_fl ∧
      TcpTopInvPlus mem laws config key s_fl (l ++ [ev_fl]) h ∧
      OnTime (tcpHostForm config.receive_bytes key) l [ev_fl]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
  let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
    TcpLayerTopHandshakeOpen.step_flush_row_reset_owed now eff at_ row ends sq tos hop ts_p ts_v ts_e
      H.toRel heff hslot hcl hrst hcap
  refine ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, ?_, hOT_fl⟩
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hsame : toHostLog (l ++ [ev_fl]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev_fl]
  have hclk_le : s.clock.val ≤ s_fl.clock.val := by rw [hfl_clk, heff]; exact Nat.le_max_left _ _
  have hslot_cases : ∀ j rj, SlotSome mem s_fl j rj ↔ (at_ = j ∧ row_fl = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hat_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt_fl, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow_fl j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact hslot_fl
      · exact ⟨n', hcnt_fl.trans hn', hjlt, by rw [hrow_fl j]; simp [hj, hr']⟩
  have hact_back : ∀ j rj c0, ActiveRowInc mem laws s_fl cs (l ++ [ev_fl]) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0 := by
    intro j rj c0 ⟨hsj, hne, hlast, hrm⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
    · exact absurd rfl hne
    · exact ⟨hji, hsj0, hne, hlast, rmi_same_host_eq hsame.symm hrm⟩
  have hRec' : RecordsInv laws s_fl cs :=
    recordsInv_gone (row' := row_fl) hRec hcnt_fl (fun j hj => by rw [hrow_fl j]; simp [hj]) hslot
      (by simpa [row_fl] using hrow_fl at_) (by simp [row_fl, HasFourTuple]) (fun _ _ => rfl)
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ [ev_fl]) :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ [ev_fl])
        ((tcpHostForm config.receive_bytes key).latest (l ++ [ev_fl])) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    have hlat : (tcpHostForm config.receive_bytes key).latest l ≤
        (tcpHostForm config.receive_bytes key).clock l now := Nat.le_max_right _ _
    exact TcpLayerTopTimersTickLogParts.recoverable_back_list [ev_fl] l
      (fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩)
      (fun e he => by rw [List.mem_singleton] at he; subst he; rfl) hlat
  refine ⟨hRel_fl.kept, hRel_fl.clock_inv, hRel_fl.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
    hRel_fl.no_wire_close, hRel_fl.open_first⟩
  · rw [hsame]; exact hR
  · refine
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_fl.trans hn, hle⟩
        gen_mono := fun j rj g hsj hnm => by
          rw [hsame] at hnm
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hRows.gen_mono at_ row g hslot hnm
          · exact hRows.gen_mono j rj g hsj0 hnm
        cold_mask_sound := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have hctx : coldTx row_fl = coldTx row := by
              unfold coldTx; simp [row_fl, show row.incarnation.state = .Closed from hcl]
            have hcrx : coldRx row_fl = coldRx row := by
              unfold coldRx; simp [row_fl, show row.incarnation.state = .Closed from hcl]
            exact ⟨fun h => (hRows.cold_mask_sound at_ row hslot).1 (hctx ▸ h),
              fun h => (hRows.cold_mask_sound at_ row hslot).2 (hcrx ▸ h)⟩
          · exact hRows.cold_mask_sound j rj hsj0
        live_no_reset := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hne
          · exact hRows.live_no_reset j rj hsj0 hne
        live_no_close_report := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hne
          · exact hRows.live_no_close_report j rj hsj0 hne
        est_fin_none := fun j rj hsj hst => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · cases hst
          · exact hRows.est_fin_none j rj hsj0 hst
        est_recv_fin := fun j rj hsj hst => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · cases hst
          · exact hRows.est_recv_fin j rj hsj0 hst
        rx_shift_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hRows.rx_shift_eq at_ row hslot
          · exact hRows.rx_shift_eq j rj hsj0
        retrans_limits_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hRows.retrans_limits_wf at_ row hslot
          · exact hRows.retrans_limits_wf j rj hsj0
        syn_una_iss_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.syn_una_iss_sync j rj hsj0 hft
        ts_offset_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.ts_offset_sync j rj hsj0 hft
        receive_shift_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.receive_shift_sync j rj hsj0 hft
        pre_sync_clean := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact ⟨fun _ => (hRows.pre_sync_clean at_ row hslot).1 hcl,
              fun h0 => by simp [row_fl] at h0, fun h0 => by simp [row_fl] at h0⟩
          · exact hRows.pre_sync_clean j rj hsj0
        send_max_le_buf := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.send_max_le_buf j rj hsj0 hft
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have hwf := hRows.slot_wf at_ row hslot
            obtain ⟨_, hw, hcd⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              fun _ => ⟨rfl, hw, hcd⟩, fun h0 => by simp [row_fl] at h0, fun h0 => False.elim h0⟩
          · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j rj hsj0) hsame (Nat.le_refl _)
        closed_inc_ended := fun nm0 hnm0 c0 hc0 hno => by
          rw [hsame] at hnm0
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm0 hnm0 c0 hc0 (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            by_cases hji : j = at_
            · subst hji
              have hr_eq : r0 = row := Option.some.inj (ok_inj ((slotSome_row hs0).symm.trans (slotSome_row hslot)))
              subst hr_eq; exact absurd hcl hst
            · exact hno ⟨j, r0, (hslot_cases j r0).mpr (Or.inr ⟨hji, hs0⟩), hst, hid, rmi_same_host_eq hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 hf1 hf2 => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
          · exact False.elim hf1
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
            · exact False.elim hf2
            · exact hRows.unique_tcb j1 j2 r1 r2 hij h1 h2 hf1 hf2
        unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
          · cases hl1
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
            · cases hl2
            · exact hRows.unique_listen j1 j2 r1 r2 hij h1 h2 hl1 hl2 hp'
        reopen_saved_sync := fun j rj c0 ha =>
          hRows.reopen_saved_sync j rj c0 (hact_back j rj c0 ha).2 }
  · exact
      { rto_floor := fun j rj c0 ha => hNB.rto_floor j rj c0 (hact_back j rj c0 ha).2
        persist_floor := fun j rj c0 ha => hNB.persist_floor j rj c0 (hact_back j rj c0 ha).2
        persist_at_una := fun j rj c0 ha => (hNB.persist_at_una j rj c0 (hact_back j rj c0 ha).2).clock_mono hclk_le
        time_wait_exact := fun j rj c0 ha => hNB.time_wait_exact j rj c0 (hact_back j rj c0 ha).2
        time_wait_only := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.time_wait_only at_ row hslot (by rw [hcl]; simp)
          · exact hNB.time_wait_only j rj hsj0 hne
        user_timeout_valid := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have h0 := hNB.user_timeout_valid at_ row hslot hne
            rw [hcl] at h0; exact False.elim h0.2.1
          · exact hNB.user_timeout_valid j rj hsj0 hne
        idle_positive_and_eligible := fun j rj hsj hid => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have h0 := hNB.idle_positive_and_eligible at_ row hslot hid
            rcases h0.1.2 with hka | hut
            · rcases hka.2.2.2.1 with h1 | h1 | h1 <;> (rw [hcl] at h1; cases h1)
            · rw [hcl] at hut; exact False.elim hut.2.2.1
          · exact hNB.idle_positive_and_eligible j rj hsj0 hid
        idle_deadlines_exact := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · simpa [row_fl, keepAliveDeadline, userTimeoutDeadline, hcl] using hNB.idle_deadlines_exact at_ row hslot
          · exact hNB.idle_deadlines_exact j rj hsj0
        rtt_min_floor := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.rtt_min_floor at_ row hslot
          · exact hNB.rtt_min_floor j rj hsj0
        timers_wake_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.timers_wake_eq at_ row hslot
          · exact hNB.timers_wake_eq j rj hsj0 }
  · exact
      { owed_conn_replies := fun j rj c0 ha => hDue.owed_conn_replies j rj c0 (hact_back j rj c0 ha).2
        active_open_syn_due := fun j rj c0 ha hss hnx =>
          (hDue.active_open_syn_due j rj c0 (hact_back j rj c0 ha).2 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
        fin_queued_ready := fun j rj c0 ha => hDue.fin_queued_ready j rj c0 (hact_back j rj c0 ha).2
        ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
          obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j rj c0 idx rx (hact_back j rj c0 ha).2 hrx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 (hact_back j rj c0 ha).2 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        zwp_armed := fun j rj c0 b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b (hact_back j rj c0 ha).2 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_progress := fun j rj c0 ha hq => by
          rcases hDue.fin_queued_progress j rj c0 (hact_back j rj c0 ha).2 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
        unsent_progress := fun j rj c0 ha hft hns hpos hum => by
          rcases hDue.unsent_progress j rj c0 (hact_back j rj c0 ha).2 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
        pending_reset_tracked := fun j rj hsj hnr => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hnr
          · exact hDue.pending_reset_tracked j rj hsj0 hnr
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

/-- Lift `TcpLayerTopHandshakeOpen.call_open_passive_refused_port_in_use` to `CallOblPlus`
(non-conn `.refused` host event keeps `names`, `subLog`, `awaitsAt`, rows, and `cs` unchanged). -/
private theorem call_open_passive_refused_port_in_use_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok true) :
    CallOblPlus mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok true := by simpa [Tcp.listen_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .PortInUse, out), s1) :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]; simp only [Tcp.host_open_passive, s1, hcb, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let he : HostEv Msg := .refused t aw (tcpBoundAddr bound) .portInUse
  let ev : CallsEv Msg := .host he
  have hnc : ∀ nm x, he ≠ .conn nm x := fun _ _ hc => by simp [he] at hc
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : names (toHostLog (l ++ [ev])) = names (toHostLog l) := by
    rw [hthl]; exact TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (H.clock_inv.host_time_le a ha ta hta) (by rw [H.clock_inv.clock_eq]; exact ht_ge)
  -- Conflict witness from `listen_conflicts = ok true`
  obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.count_ok
  obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
  rw [hconf] at hbc; obtain rfl := ok_inj hbc
  obtain ⟨j, rj, _, hsj, hjl, hjp, hov⟩ := hbc_iff.mp rfl
  obtain ⟨-, inc_j, hlast_j, hrm_j, -⟩ := (hRows.slot_wf j rj hsj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjl
  let nm_j := slotRecordId j rj
  have hrec_j := hR.1 nm_j hrm_j.in_names
  have htot_j : (subLog nm_j (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j) := by
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec_j.2.2.2.2.2.1
  have hne_j : cs nm_j ≠ [] := by obtain ⟨c0, rest, hc0, -⟩ := hrec_j.1; rw [hc0]; simp
  have hsp_j : cs nm_j = (cs nm_j).dropLast ++ [inc_j] := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne_j] at hlast_j
    have hl := Option.some.inj hlast_j
    rw [← hl, List.dropLast_append_getLast hne_j]
  have hcur_j : current (cs nm_j) (subLog nm_j (toHostLog l)).length = some (inc_j, inc_j.log) := by
    rw [htot_j, hsp_j]
    have hle : TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j).dropLast ≤ TcpLayerTopHandshakeHostLog.totalOwn ((cs nm_j).dropLast ++ [inc_j]) := by
      rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega
    rw [TcpLayerTopHandshakeHostLog.current_append_right _ [inc_j] (by simp) hle]
    have hsub : TcpLayerTopHandshakeHostLog.totalOwn ((cs nm_j).dropLast ++ [inc_j]) - TcpLayerTopHandshakeHostLog.totalOwn (cs nm_j).dropLast = inc_j.own.length := by
      rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons, TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
    simp [current, hsub, Conn.log]
  have hne_end : ended inc_j.proto = false := hrm_j.not_ended
  have hph : phase inc_j.agreed inc_j.proto = .start := by rw [hrm_j.phase_eq]; simp [rowPhase, hjl]
  have hlis_j := hrm_j.listen_sync hjl
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, htoL, hpw⟩ := hR
    have hrec_nc : ∀ n, recordAt cs (toHostLog l ++ [he]) n = recordAt cs (toHostLog l) n := fun n => by
      unfold recordAt
      rw [TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn n _ he hnc,
          TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn n _ he hnc]
    refine ⟨fun n hn => by
      rw [TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc] at hn
      rw [TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn n _ he hnc]
      exact hrecs n hn,
      fun i e hi => by
        by_cases hilt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
          exact hev_all i e hi
        · have hieq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst hieq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rfl,
      ⟨fun i nm x hi => by
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have hieq : i = (toHostLog l).length := by omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        intro hopen j0 hj0 x' hj0'
        rw [List.getElem?_append_left (Nat.lt_trans hj0 hilt)] at hj0'
        exact hopen_ok.1 i nm x hi hopen j0 hj0 x' hj0',
       fun i t0 l0 la0 hi => by
        by_cases hilt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hilt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
          exact hopen_ok.2 i t0 l0 la0 hi
        · have hieq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst hieq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          simp only [he, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, -⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          refine ⟨nm_j, hrm_j.in_names, inc_j, inc_j.log, hcur_j, hne_end,
            by change phase inc_j.agreed inc_j.proto ≠ _; rw [hph]; decide,
            by change phase inc_j.agreed inc_j.proto ≠ _; rw [hph]; decide,
            Or.inl ⟨hph, hlis_j.1, ⟨boundToAddr rj.bound, UInt16.ofNat rj.ends.local_port.val, none⟩,
              hlis_j.2.2.2.1, by simp [aw, hjp]⟩⟩⟩,
      fun i nm1 nm2 p hne => by
        by_cases before : i ≤ (toHostLog l).length
        · rw [List.take_append_of_le_length before]; exact huniq_all i nm1 nm2 p hne
        · rw [List.take_of_length_le (by simp; omega), hrec_nc nm1, hrec_nc nm2]
          simpa only [List.take_length] using huniq_all (toHostLog l).length nm1 nm2 p hne,
      fun i nm x t0 l0 b0 r0 p hi hx hp nm' hne => by
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have hieq : i = (toHostLog l).length := by omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi; simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hp ⊢
        exact hact_all i nm x t0 l0 b0 r0 p hi hx hp nm' hne,
      fun i nm1 nm2 aw1 aw2 hne => by
        by_cases before : i ≤ (toHostLog l).length
        · rw [List.take_append_of_le_length before]; exact hlis_all i nm1 nm2 aw1 aw2 hne
        · rw [List.take_of_length_le (by simp; omega), hrec_nc nm1, hrec_nc nm2]
          simpa only [List.take_length] using hlis_all (toHostLog l).length nm1 nm2 aw1 aw2 hne,
      fun n hn idx inc0 hget hend hns => by
        rw [TcpLayerTopHandshakeHostSpecs.names_snoc_non_conn _ he hnc] at hn
        have horig := htoL n hn idx inc0 hget hend hns
        dsimp only at horig ⊢
        have hbl := TcpLayerTopHandshakeHostSpecs.blocked_insert_iff (toHostLog l) [] he hnc cs n
          (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
        simp only [List.append_nil] at hbl
        cases hsuc : (cs n)[idx + 1]? with
        | none => rw [hsuc] at horig; exact hbl.mpr horig
        | some d => rw [hsuc] at horig; exact ⟨horig.1.trans hbl.symm, horig.2.trans (not_congr hbl.symm)⟩,
      by rw [List.pairwise_append]
         exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
           rw [List.mem_singleton] at hb; subst hb
           simp only [he, HostEv.time, Option.some.injEq] at htb; subst htb
           exact hhost_le a ha ta hta⟩⟩
  have hrm_mp : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn _ _ he hnc]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc]; exact b5, b6, b7⟩ }
  have hrm_mpr : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [← hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostSpecs.subLog_snoc_non_conn _ _ he hnc] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostSpecs.awaitsAt_snoc_non_conn _ _ he hnc] at b5; exact b5, b6, b7⟩ }
  have hact_mp : ∀ j r0 c0, ActiveRowInc mem laws s1 cs (l ++ [ev]) j r0 c0 →
      ActiveRowInc mem laws s cs l j r0 c0 := fun j r0 c0 ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hlat_eq : r.latest (l ++ [ev]) = t := TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, H.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev H.clock_inv.non_decreasing rfl ht_ge
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev])
      (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := H.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := H.kept.above
    refine ⟨⟨⟨cs, hR'⟩, by rw [howed_eq]; exact H.kept.allowed.2.1,
      by rw [hrep_eq]; exact H.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append H.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below =
        tookBelow tcpReading [] (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))])
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, CallsEv.below, HostEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above =
        tookAbove tcpReading [] (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))])
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, aw, CallsEv.above, HostEv.above, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up
        (ups (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]))
        ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.up
        (by simp only [ups, ev, he, CallsEv.up, HostEv.up, List.flatMap_singleton]; exact .cons (Or.inl ⟨.portInUse, trivial, rfl⟩) .nil)
    · show List.Forall₂ tcpReading.down
        (downs (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]))
        ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.down (by simp [downs, ev, he, CallsEv.down, HostEv.down])
  have hRows' : RowsInv mem laws config key s1 cs (l ++ [ev]) :=
    { count_ok := hRows.count_ok
      gen_mono := fun j r0 g hs hmem => hRows.gen_mono j r0 g hs (by rwa [hnames] at hmem)
      cold_mask_sound := hRows.cold_mask_sound
      live_no_reset := hRows.live_no_reset
      live_no_close_report := hRows.live_no_close_report
      est_fin_none := hRows.est_fin_none
      est_recv_fin := hRows.est_recv_fin
      rx_shift_eq := hRows.rx_shift_eq
      retrans_limits_wf := hRows.retrans_limits_wf
      syn_una_iss_sync := hRows.syn_una_iss_sync
      ts_offset_sync := hRows.ts_offset_sync
      receive_shift_sync := hRows.receive_shift_sync
      pre_sync_clean := hRows.pre_sync_clean
      send_max_le_buf := hRows.send_max_le_buf
      reopen_no_syn_data := fun n hn => hRows.reopen_no_syn_data n (by rwa [hnames] at hn)
      listen_start_clean := fun n hn => hRows.listen_start_clean n (by rwa [hnames] at hn)
      all_syns_ws := fun n hn => hRows.all_syns_ws n (by rwa [hnames] at hn)
      slot_wf := fun j r0 hs => by
        have hwf := hRows.slot_wf j r0 hs
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun hl => ?_, fun hft => ?_⟩
        · obtain ⟨w, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
          exact ⟨w, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩ :=
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hna => by
        have hn0 : n ∈ names (toHostLog l) := by rwa [hnames] at hn
        obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0
          (fun ⟨j, r0, h1, h2, h3, h4⟩ => hna ⟨j, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩)
        exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR'
          (hRows.reopen_no_syn_data n hn0) (hRows.listen_start_clean n hn0) (hRows.all_syns_ws n hn0 c0 hc0)
          (fun e he' ta hta => by
            rw [hlat_eq]; rw [hthl, List.mem_append, List.mem_singleton] at he'
            rcases he' with hmem | rfl
            · exact hhost_le e hmem ta hta
            · simp only [he, HostEv.time, Option.some.injEq] at hta; omega)
          hrec' hn hc0 hend⟩
      unique_tcb := hRows.unique_tcb
      unique_listen := hRows.unique_listen
      reopen_saved_sync := fun j r0 c0 ha => hRows.reopen_saved_sync j r0 c0 (hact_mp j r0 c0 ha) }
  have hClock' : ClockInv mem laws config.receive_bytes key s1 (l ++ [ev]) :=
    { key_eq := H.clock_inv.key_eq, non_decreasing := hnd', clock_eq := hclk_eq,
      host_time_le := fun e he' ta hta => by
        rw [hthl, List.mem_append, List.mem_singleton] at he'
        rcases he' with hmem | rfl
        · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) hclk_le
        · simp only [he, HostEv.time, Option.some.injEq] at hta; subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq],
      owed_cap_pos := H.clock_inv.owed_cap_pos, owed_cap_ok := H.clock_inv.owed_cap_ok,
      owed_len_le := H.clock_inv.owed_len_le, owed_start_lt := H.clock_inv.owed_start_lt,
      turn_bound := H.clock_inv.turn_bound,
      deferred_clock := fun hne => Nat.le_trans (H.clock_inv.deferred_clock hne) hclk_le,
      row_now_le := fun j r0 hs => Nat.le_trans (H.clock_inv.row_now_le j r0 hs) hclk_le
      row_ecn_hold_clock := fun j r0 hs =>
        (H.clock_inv.row_ecn_hold_clock j r0 hs).clock_mono hclk_le }
  have hQueue' : HostQueueInv mem laws s1 (l ++ [ev]) :=
    { owed_match := by rw [howed_eq]; exact H.host_queue.owed_match,
      deferred_rows_sync := H.host_queue.deferred_rows_sync,
      deferred_row_logged := fun j r0 hs hne hcd => List.mem_append_left _ (H.host_queue.deferred_row_logged j r0 hs hne hcd),
      deferred_owed_imp := H.host_queue.deferred_owed_imp,
      deferred_mask_bits := H.host_queue.deferred_mask_bits,
      deferred_at_far := H.host_queue.deferred_at_far,
      reports_owed_sound := H.host_queue.reports_owed_sound,
      advice_owed_sound := H.host_queue.advice_owed_sound,
      pending_reports_match := by rw [hrep_eq]; exact H.host_queue.pending_reports_match }
  have hPlus' : TcpTopInvPlus mem laws config key s1 (l ++ [ev])
      (h ++ [.above (.call (.OpenPassive row lp bound, data, out)), .up (.answer (.Refused .PortInUse, out))]) :=
    ⟨hKept', hClock', hQueue', ⟨cs, hR', ⟨hRows', hRec⟩,
      { rto_floor := fun j r0 c0 ha => hNB.rto_floor j r0 c0 (hact_mp j r0 c0 ha),
        persist_floor := fun j r0 c0 ha => hNB.persist_floor j r0 c0 (hact_mp j r0 c0 ha),
        persist_at_una := fun j r0 c0 ha => (hNB.persist_at_una j r0 c0 (hact_mp j r0 c0 ha)).clock_mono hclk_le,
        time_wait_exact := fun j r0 c0 ha => hNB.time_wait_exact j r0 c0 (hact_mp j r0 c0 ha),
        time_wait_only := hNB.time_wait_only, user_timeout_valid := hNB.user_timeout_valid,
        idle_positive_and_eligible := hNB.idle_positive_and_eligible,
        idle_deadlines_exact := hNB.idle_deadlines_exact,
        rtt_min_floor := hNB.rtt_min_floor, timers_wake_eq := hNB.timers_wake_eq },
      { owed_conn_replies := fun j r0 c0 ha => hDue.owed_conn_replies j r0 c0 (hact_mp j r0 c0 ha),
        active_open_syn_due := fun j r0 c0 ha hss hnx =>
          (hDue.active_open_syn_due j r0 c0 (hact_mp j r0 c0 ha) hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩),
        fin_queued_ready := fun j r0 c0 ha => hDue.fin_queued_ready j r0 c0 (hact_mp j r0 c0 ha),
        ack_deadline_armed := fun j r0 c0 idx rx ha hidx hna hno => by
          obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j r0 c0 idx rx (hact_mp j r0 c0 ha) hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3),
        unacked_rto_armed := fun j r0 c0 t0 ha heo => by
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j r0 c0 t0 (hact_mp j r0 c0 ha) heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le)),
        zwp_armed := fun j r0 c0 b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 c0 b (hact_mp j r0 c0 ha) hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le)),
        fin_queued_progress := fun j r0 c0 ha hq => by
          rcases hDue.fin_queued_progress j r0 c0 (hact_mp j r0 c0 ha) hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _)))),
        unsent_progress := fun j r0 c0 ha hft hns hpos hum => by
          rcases hDue.unsent_progress j r0 c0 (hact_mp j r0 c0 ha) hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _))),
        pending_reset_tracked := hDue.pending_reset_tracked,
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }⟩,
      (by rw [hthl]; exact H.no_wire_close.append (NoWireClose.nonConn (fun _ _ eq => by simp [he] at eq))),
      (by rw [hthl]; exact H.open_first.append (NoActiveOpen.nonConn (by intro _ _ eq; simp [he] at eq)))⟩
  have hOT_ev : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      H.clock_inv hR hRows hClock' hQueue' hR' hRows'
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      exact Or.inl ⟨rfl, (hact_mp j rj c0 active).2.2.2.in_names⟩
    · intro n hn c0 hc0 hna
      exact Or.inl ⟨by rwa [hnames] at hn, hc0, fun ⟨j, r0, h1, h2, h3, h4⟩ => hna ⟨j, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩⟩
    · exact hKept'.allowed.2.2.2.2.1
  exact ⟨(.Refused .PortInUse, out), s1, [ev], hcall, hPlus',
    fun e hm t' ht' => by rw [List.mem_singleton] at hm; subst hm; simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev, he, CallsEv.time, HostEv.time] at ht'; exact ht'.symm,
    hOT_ev⟩

/-- Extra `RowRecords` fields established by `user.Conn.open_active` (on top of
`open_active_full_spec` and `open_active_extra_spec`). -/
theorem open_active_records_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (_hcl : c.state = .Closed)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c')) :
    c'.congestion.recover = c'.send.iss ∧
    c'.retrans.first_handoff = .None ∧
    c'.retrans.probe_seen = false ∧
    c'.send_cold.path_mss = seq.FAR ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.prev_loss_end = 0#u64 ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    c'.congestion.recovery = .None ∧
    c'.send_cold.active_ts_offer = .Current ∧
    c'.send_cold.timer_resent_end = 0#u64 := by
  unfold user.Conn.open_active at h
  rw [href, bind_ok] at h
  obtain ⟨m0, hres, -⟩ := TcpLayerTopHandshakeConnSpecs.reset_settings_spec bR bM eR eM c
  rw [hres, bind_ok] at h
  obtain ⟨pc, hpc, -⟩ := TcpLayerTopHandshakeConnOps.pseudo_const_spec ends.network
  rw [hpc, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨ml, hml, -⟩ := TcpLayerTopHandshakeConnOps.max_segment_len_spec ends.network
  rw [hml, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1_f : s1.retrans.first_handoff = .None ∧ s1.retrans.probe_seen = false ∧
      s1.send_cold.path_mss = seq.FAR ∧ s1.send_cold.ts_bytes = 0#u32 ∧
      s1.send_cold.ts_bytes_at = 0#u64 ∧ s1.send_cold.prev_loss_end = 0#u64 ∧
      s1.recv.unacknowledged = 0#u8 ∧ s1.recv_cold.urgent_signaled = false ∧
      s1.recv_cold.early_fin = seq.FAR ∧ s1.send_cold.active_ts_offer = .Current ∧
      s1.send_cold.timer_resent_end = 0#u64 := by
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, urg, hseat, -, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec bR bM eR eM _ 0#u32
    rw [hseat, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, -, -⟩ := TcpLayerTopHandshakeConnSpecs.shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
    rw [hsh, bind_ok] at hs1
    obtain ⟨tc, htc, -⟩ := ok_of_spec RttProofs.config_default_spec
    rw [htc, bind_ok] at hs1
    have hrt_ex : ∃ rt, fictionet_core.rtt.Tcp.new tc = ok rt := by
      unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨rt, hrt⟩ := hrt_ex
    rw [hrt, bind_ok] at hs1
    obtain ⟨cg0, hcg0, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4])
    rw [hcg0, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    rw [TcpLayerTopHandshakeConnOps.settle_idle_spec, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
    rw [harm, bind_ok] at hs1
    obtain ⟨m1, hm1, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
    rw [hm1] at hs1
    obtain rfl := ok_inj hs1
    exact ⟨by simp [conn.RetransLimits.DEFAULT], rfl,
      by simp [conn.SendCold.EMPTY], by simp [conn.SendCold.EMPTY],
      by simp [conn.SendCold.EMPTY], by simp [conn.SendCold.EMPTY],
      rfl, by simp [conn.RecvCold.EMPTY], by simp [conn.RecvCold.EMPTY], by simp [conn.Conn.send_cold, conn.SendCold.EMPTY],
      by simp [conn.Conn.send_cold, conn.SendCold.EMPTY]⟩
  obtain ⟨⟨rmss, smss⟩, hmss, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨cg1, hcg1, h⟩ := bind_ok_inv h
  have hrec1 : cg1.recover = s1.incarnation.send.iss := by
    unfold congestion.Congestion.opened at hcg1
    obtain ⟨c0, -, hc⟩ := bind_ok_inv hcg1
    obtain rfl := ok_inj hc
    rfl
  have hcg1_rec : cg1.recovery = .None := by
    unfold congestion.Congestion.opened congestion.Congestion.new at hcg1
    obtain ⟨out, hout, hcg1⟩ := bind_ok_inv hcg1
    obtain ⟨_, _, hout⟩ := bind_ok_inv hout
    obtain ⟨_, _, hout⟩ := bind_ok_inv hout
    obtain rfl := ok_inj hout
    obtain rfl := ok_inj hcg1
    rfl
  obtain ⟨m2, hm2, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
  rw [hm2, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hs1_f
  exact ⟨hrec1, f1, f2, f3, f4, f5, f6, f7, f8, f9, hcg1_rec, f10, f11⟩

/-- Every freshly active-opened `SynSent` row satisfies `RowRecords` and `SavedEst`
against any singleton `[inc]` with `inc.carried = []` and
`inc.own = [.entry (.user t (.openActive la b r))]` (for any `inc.agreed`). -/
theorem rowRecords_of_open_active {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c row' : conn.Conn Bf Rn} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {inc : Inc Msg} {t : Nat} {la : Option AddressesRoutes.Address} {b : Bool}
    {rem : Option (List Nat)}
    (hcl : c.state = .Closed)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (hoa : user.Conn.open_active bR bM eR eM c ends eff = ok (.Ok (), row'))
    (hcar : inc.carried = [])
    (hown : inc.own = [.entry (.user t (.openActive la b rem))]) :
    let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
    LastRecords lwE row_ts [inc] := by
  intro row_ts
  obtain ⟨r0, rowFacts, emptyEst⟩ := TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB c ends eff href
  rw [hoa] at rowFacts
  obtain ⟨heq0, hr'_st, _, _, hr'_op, hr'_now, _, _, _, _, _, _, _, hr'_iss, hr'_una, _, hr'_max, _, _, _,
    _, _, _, _, hr'_rnxt, hr'_redg, _, _, _, _, _, _, _, hr'_sl, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hr'_ch, hr'_ecn, _, _, _, _, _, _, _, _, _, hr'_ta, _, _⟩ := rowFacts
  obtain rfl := (Prod.mk.inj (ok_inj heq0)).2
  obtain ⟨_, _, _, _, _, _, hr'_rto_eq, _, _, _, _, _, _, _, hr'_stamps_off, _, _, _, hr'_ps, _, _,
    hr'_prb, hr'_pa, hr'_karn, _, hr'_ecn_off, _⟩ :=
    TcpLayerTopHandshakeOpen.open_active_extra_spec bR bM eR eM lwB c row' ends eff hcl href hoa
  obtain ⟨hr'_rec, hr'_fh, hr'_pseen, hr'_pmss, hr'_tsb, hr'_tsba, hr'_ple, hr'_unack, hr'_urg, hr'_efin, hr'_recovery, hr'_offer, hr'_tre⟩ :=
    open_active_records_fields bR bM eR eM lwB c row' ends eff hcl href hoa
  have hent : entries inc.log = [.user t (.openActive la b rem)] := by
    show entries (inc.carried ++ inc.own) = _; rw [hcar, hown]; rfl
  have hproto : inc.proto = [] := by
    change proj (entries inc.log) = []; rw [hent]; rfl
  have hrts_st : row_ts.state = .SynSent := hr'_st
  have hret' : row'.timers.retransmit = seq.FAR := by
    obtain ⟨row0, hfields, _⟩ :=
      TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB c ends eff href
    have hrun := hfields.1
    have hret0 : row0.timers.retransmit = seq.FAR := by tauto
    obtain ⟨_, h2⟩ := Prod.mk.inj (ok_inj (hrun.symm.trans hoa))
    rw [← h2]; exact hret0
  have hrec : TcpLayerTopRowRecovery.RowRecovery row_ts inc :=
    { newreno_sync := fun _ hlt => by
        change row'.send.iss.val < row'.send.max.val at hlt
        rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      limited_sync := fun _ hest => by rw [hproto] at hest; simp [established, peerSyn, rxs] at hest
      retrans_origin_sync := fun _ hlt => by
        change row'.send.una.val < row'.send.max.val at hlt
        rw [hr'_una, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      rto_sync := fun _ hlt => by
        change row'.send.iss.val < row'.send.max.val at hlt
        rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      handoff_sync := fun _ _ =>
        ⟨(fun hdef => by change row'.retrans.first_handoff = .Deferred at hdef; rw [hr'_fh] at hdef; cases hdef),
         (fun _ => by rw [hent]; rfl)⟩
      syn_resent_timeout := fun _ hgt => by rw [hproto] at hgt; simp [ourSyns, txs] at hgt
      karn_before := TcpLayerTopRowRecovery.karnBefore_of_inactive hr'_karn
      rto_est_sync := fun _ => by
        rw [hent]
        have hrto_init : (rtoAfter tcpEndpointConfig.rto inc.agreed ([Entry.user (Message := Msg) t (.openActive la b rem)])).estimate = none := rfl
        rw [hrto_init]
        change RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate none
        simp [RttProofs.tcp, emptyEst, RttSpec.Precision.ContainsEstimate]
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_none (by
        unfold TcpLayerTopRowRecovery.lastTextSendAt; rw [hent]; rfl)
      karn_after := TcpLayerTopRowRecovery.karnAfter_of_inactive hr'_karn
      deferred_origin := fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_clear hr'_fh
        (Or.inl hret')
        (fun pre hpre => by
          rw [hent] at hpre
          rcases TcpLayerTopRowRecovery.prefix_snoc_cases (tr := []) hpre with hp | rfl
          · rw [List.prefix_nil.mp hp]; rfl
          · rfl)
      una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed hret'
      flight_cover := TcpLayerTopRowRecovery.flightCover_of_idle (Nat.le_of_eq (by
        change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
      resent_sync := TcpLayerTopRowRecovery.ResentSync.of_fresh (Nat.le_of_eq (by
          change row'.send.max.val = row'.send.una.val; rw [hr'_una, hr'_max]))
        (by change row'.send_cold.timer_resent_end.val = 0; rw [hr'_tre]; rfl)
        (by rw [hent]; rfl)
        (by change row'.congestion.recovery ≠ .Timeout; rw [hr'_recovery]; exact fun h0 => nomatch h0) }
  have hreads : TcpLayerTopRowReads.RowReads row_ts inc :=
    { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_zero hr'_prb
      tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_zero hr'_prb
      ecn_off_quiet := TcpLayerTopRowReads.ecnOffQuiet_of_clear (by change row'.ecn.ece_owed = false; rw [hr'_ecn]; simp [conn.EcnState.OFF])
      ecn_may_mark := fun _ hns => absurd hrts_st hns
      tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_not_tw (by rw [hrts_st]; simp)
      challenge_sync := TcpLayerTopRowReads.challengeSync_of_zero
        (by change row'.challenge.window_ms.val ≤ row'.now.val; rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT])
        (by change row'.challenge.count = 0#u32; rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT])
      syn_sent := fun _ =>
        { ack_far := hr'_ta
          unacked_zero := hr'_unack
          urgent_clear := hr'_urg
          no_kept_fin := TcpLayerTopRowReads.noKeptFin_of_far hr'_efin
          no_owed := by rw [hproto]; rfl
          ts_bytes_small := by change row'.send_cold.ts_bytes.val < 2 ^ 31; rw [hr'_tsb]; decide
          ts_bytes_at_le := by change row'.send_cold.ts_bytes_at.val ≤ row'.now.val; rw [hr'_tsba]; exact Nat.zero_le _
          prev_loss_zero := hr'_ple
          ece_clear := by change row'.ecn.ece_owed = false; rw [hr'_ecn]; simp [conn.EcnState.OFF]
          hold_clear := by change row'.ecn.timer_hold = false; rw [hr'_ecn]; simp [conn.EcnState.OFF]
          early_far := hr'_efin
          bytes_zero := fun _ => by rw [hproto]; rfl
          stamps_off := hr'_stamps_off
          probe_far := hr'_ps
          our_syn := fun _ hfind => by rw [hproto] at hfind; cases hfind
          ecn_off := hr'_ecn_off
          active := hr'_op
          recover_iss := hr'_rec
          handoff_sent := fun hlt => by
            change row'.send.iss.val < row'.send.max.val at hlt
            rw [hr'_iss, hr'_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
          not_fast := by
            change row'.congestion.recovery ≠ .Fast
            rw [hr'_recovery]
            exact fun e => nomatch e
          unsent_ts_offer := fun _ => hr'_offer }
      probe_sync := fun _ =>
        ⟨by change row'.retrans.probe_seen = true ↔ _; rw [hr'_pseen, hproto]; simp [withPrefix, withPrefixAux],
         fun hpa => by change row'.probe_answered = .Yes at hpa; rw [hr'_pa] at hpa; cases hpa⟩
      crossing_taken := TcpLayerTopRowReads.crossingTaken_of_not_synRecv (by rw [hrts_st]; simp)
      crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_not_synRecv (by rw [hrts_st]; simp)
      unsent_wnd := (TcpLayerTopRowReads.unsent_of_not (Or.inl (by rw [hrts_st]; simp))).1
      unsent_crossing := (TcpLayerTopRowReads.unsent_of_not (Or.inl (by rw [hrts_st]; simp))).2
      awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_not_synRecv (by rw [hrts_st]; simp)
      reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_not_synRecv (by rw [hrts_st]; simp)
      fin_ack_owed := TcpLayerTopRowReads.finAckOwed_of_far hr'_ta
      awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_not_synRecv (by rw [hrts_st]; simp)
      synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv (by rw [hrts_st]; simp)
      awaited_open := TcpLayerTopRowReads.awaitedOpen_of_not_synRecv (by rw [hrts_st]; simp)
      awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_not_synRecv (by rw [hrts_st]; simp)
      syn_unseen := TcpLayerTopRowReads.synUnseen_of_probe_false
        (by change row'.retrans.probe_seen = false; exact hr'_pseen)
      synack_head := TcpLayerTopRowReads.synackHead_of_head (by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hproto]
        exact TcpLayerTopRowSynUnacked.head_nil _)
      shift_off := TcpLayerTopRowReads.shiftOff_of_synSent hrts_st
      recv_fin_state := TcpLayerTopRowReads.recvFinState_of_state (by rw [hrts_st]; simp)
        (by rw [hrts_st]; simp)
      closing_no_text := TcpLayerTopRowReads.closingNoText_of_not_closing (by rw [hrts_st]; simp)
      fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_not_fw1 (by rw [hrts_st]; simp)
      synack_ack := TcpLayerTopRowReads.synAckAck_of_state (by
        rw [hrts_st]; rintro (e | e | e) <;> cases e)
      seat_reads := TcpLayerTopRowReads.seatReads_of_zero (by
        change row'.ecn.reduced_until = 0#u64; rw [hr'_ecn]; simp [conn.EcnState.OFF])
        (by change row'.retrans.first_handoff = .None; exact hr'_fh)
      syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_not_synRecv (by rw [hrts_st]; simp)
      syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_not_synRecv (by rw [hrts_st]; simp)
      rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max
        (by change row'.send.una = row'.send.max; rw [hr'_una, hr'_max]) }
  have hpath : TcpLayerTopRowPath.RowPathCong row_ts inc :=
    TcpLayerTopRowPath.RowPathCong.fresh hr'_pmss (fun _ => by rw [hproto])
  have hsack : TcpLayerTopRowSack.RowSackCong lwE row_ts inc :=
    TcpLayerTopRowSack.RowSackCong.of_empty (by change row'.sacked.len.val = 0; rw [hr'_sl]; rfl)
      (fun _ => TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed _ _ (by
        change sackAgreed inc.proto = false
        rw [hproto]
        rfl))
  exact LastRecords.snoc (init := []) ⟨hrec, hreads, hpath, hsack⟩
    (SavedEst.of_not_synReceived (by rw [hrts_st]; simp))

/-- **Fresh-open witness splice**: given `H : TcpTopInvPlus ... s l h` (witness `cs`)
and a plain `hRel' : TcpTopRel ... s' (l ++ [ev]) h'` (witness `cs_rel'`) for a fresh
single-slot open (`ev = .host (.conn nm' tg)`, `nm' ∉ names (toHostLog l)`, slot `at_`
replaces `.Closed` `row` with `row'` where `slotRecordId at_ row' = nm'`, and `cs_rel' nm' = [inc']`),
splicing `cs_comb n := if n = nm' then [inc'] else cs n` lifts `hRel'` to `TcpTopInvPlus`
given `HostReads` on `cs_comb` and `LastRecords` on `(row', [inc'])`. -/
private theorem tcpTopInvPlus_of_fresh_open_splice
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h h' : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {nm' : Nat} {tg : Tagged Msg}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hRel' : TcpTopRel mem laws config key s' (l ++ [.host (.conn nm' tg)]) h')
    (hslot : SlotSome mem s at_ row) (hcl : row.state = .Closed)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hid' : slotRecordId at_ row' = nm')
    (hfresh : nm' ∉ names (toHostLog l))
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hnot_open_other : ∀ n, n ≠ nm' → awaitsAt n (toHostLog l ++ [.conn nm' tg]) = awaitsAt n (toHostLog l))
    (hsplice : ∀ cs cs_rel',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l)
        (fun n => if n ∈ names (toHostLog l) then cs n else []) →
      RowsInv mem laws config key s cs l →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.host (.conn nm' tg)])) cs_rel' →
      RowsInv mem laws config key s' cs_rel' (l ++ [.host (.conn nm' tg)]) →
      ∃ inc', cs_rel' nm' = [inc'] ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ [.host (.conn nm' tg)]))
          (fun n => if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []) ∧
        LastRecords (runsLaw laws) row' [inc']) :
    TcpTopInvPlus mem laws config key s' (l ++ [.host (.conn nm' tg)]) h' := by
  let ev : CallsEv Msg := .host (.conn nm' tg)
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨cs_rel', hR_rel', hRows_rel', hNB_rel', hDue_rel'⟩ := hRel'.witness
  have hR_clean : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l)
      (fun n => if n ∈ names (toHostLog l) then cs n else []) :=
    TcpLayerTopHandshakeOnTime.hostReads_clean hR
  obtain ⟨inc', hcs_rel'_nm, hR_comb, hlast_new⟩ := hsplice cs cs_rel' hR_clean hRows hR_rel' hRows_rel'
  let cs_comb : Nat → List (Inc Msg) := fun n =>
    if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm' tg] := by rw [toHostLog_append]; rfl
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hat_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact ⟨n_cnt, hcnt.trans hcnt_s, hat_lt, by rw [hrow at_]; simp⟩
      · exact ⟨n', hcnt.trans hn', hjlt, by rw [hrow j]; simp [hj, hr']⟩
  have hslot_at' : SlotSome mem s' at_ row' := (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩)
  have hother_ne : ∀ j rj, j ≠ at_ → slotRecordId j rj ≠ nm' := fun j rj hja heq =>
    hja (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (heq.trans hid'.symm))
  have hrm_other : ∀ n r0 c0, n ≠ nm' → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, hnot_open_other n hne]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, hnot_open_other n hne]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm' → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hm0
        rcases hm0 with hm0 | hm0
        · exact hm0
        · simp only [names, List.mem_singleton] at hm0; exact absurd hm0 hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, hnot_open_other n hne] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, hnot_open_other n hne] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs_comb (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ ActiveRowInc mem laws s' cs_rel' (l ++ [ev]) at_ row' c0) ∨
      (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne_j, hlast_j, hrm_j⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · rw [hid'] at hlast_j; simp only [cs_comb, ↓reduceIte] at hlast_j
      exact Or.inl ⟨rfl, rfl, hslot_at', hne_j, by rw [hid', hcs_rel'_nm]; exact hlast_j, hrm_j⟩
    · have hne_n := hother_ne j rj hja
      have hrm0 := hrm_other_back _ _ _ hne_n hrm_j
      simp only [cs_comb, hne_n, hrm0.in_names, ↓reduceIte] at hlast_j
      exact Or.inr ⟨hja, hsj0, hne_j, hlast_j, hrm0⟩
  have hRec' : RecordsInv laws s' cs_comb := by
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · rw [hid']; simp only [cs_comb, ↓reduceIte]; exact hlast_new
    · by_cases hft : HasFourTuple rj.state
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, hm, _⟩ := (hRows.slot_wf j rj hsj0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        simp only [cs_comb, hother_ne j rj hja, hm.in_names, ↓reduceIte]
        exact hRec j rj hsj0
      · exact LastRecords.of_not_four hft
  have hreop' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllReopenClean (cs_comb n) := by
    intro n hn
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hRows_rel'.reopen_no_syn_data n hn
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte]
      exact hRows.reopen_no_syn_data n hn0
  have hlis' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs_comb n) := by
    intro n hn
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hRows_rel'.listen_start_clean n hn
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte]
      exact hRows.listen_start_clean n hn0
  have hws' : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs_comb n, Uniq.SynsWsConsistent c0.proto := by
    intro n hn c0 hc0
    by_cases hnn : n = nm'
    · subst hnn; simp only [cs_comb, ↓reduceIte] at hc0
      rw [← hcs_rel'_nm] at hc0; exact hRows_rel'.all_syns_ws n hn c0 hc0
    · have hn0 : n ∈ names (toHostLog l) := by
        rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
        exact hn.resolve_right (by simp [names, hnn])
      simp only [cs_comb, hnn, hn0, ↓reduceIte] at hc0
      exact hRows.all_syns_ws n hn0 c0 hc0
  have hRows' : RowsInv mem laws config key s' cs_comb (l ++ [ev]) :=
    { count_ok := hRows_rel'.count_ok
      gen_mono := hRows_rel'.gen_mono
      cold_mask_sound := hRows_rel'.cold_mask_sound
      live_no_reset := hRows_rel'.live_no_reset
      live_no_close_report := hRows_rel'.live_no_close_report
      est_fin_none := hRows_rel'.est_fin_none
      est_recv_fin := hRows_rel'.est_recv_fin
      rx_shift_eq := hRows_rel'.rx_shift_eq
      retrans_limits_wf := hRows_rel'.retrans_limits_wf
      syn_una_iss_sync := hRows_rel'.syn_una_iss_sync
      ts_offset_sync := hRows_rel'.ts_offset_sync
      receive_shift_sync := hRows_rel'.receive_shift_sync
      pre_sync_clean := hRows_rel'.pre_sync_clean
      send_max_le_buf := hRows_rel'.send_max_le_buf
      reopen_no_syn_data := hreop'
      listen_start_clean := hlis'
      all_syns_ws := hws'
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
        · have hwf := hRows_rel'.slot_wf at_ row' hslot_at'
          simpa only [hid', cs_comb, ↓reduceIte, ← hcs_rel'_nm] using hwf
        · have hne_n := hother_ne j rj hja
          have hwf := hRows.slot_wf j rj hsj0
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨w, c0, hlast, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨w, c0, by simp [cs_comb, hne_n, hm.in_names, hlast], hrm_other _ _ _ hne_n hm, hg⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hg⟩ :=
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, by simp [cs_comb, hne_n, hm.in_names, hlast],
              hrm_other _ _ _ hne_n hm, hg⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        by_cases hnn : n = nm'
        · subst hnn
          simp only [cs_comb, ↓reduceIte] at hc0
          rw [← hcs_rel'_nm] at hc0
          obtain ⟨hend, hrest, _⟩ := hRows_rel'.closed_inc_ended n hn c0 hc0 hnot_own
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR_comb
            (hreop' n hn) (hlis' n hn) (hws' n hn c0 (by simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hc0))
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn (by simp only [cs_comb, ↓reduceIte]; rw [← hcs_rel'_nm]; exact hc0) hend⟩
        · have hn0 : n ∈ names (toHostLog l) := by
            rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
            exact hn.resolve_right (by simp [names, hnn])
          simp only [cs_comb, hnn, hn0, ↓reduceIte] at hc0
          have hnot_own0 : ¬ ActiveRowOwns mem laws s l n c0 := by
            rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
            by_cases hja : j = at_
            · subst hja
              have hr_eq : rj = row := Option.some.inj (ok_inj ((slotSome_row hsj).symm.trans (slotSome_row hslot)))
              subst hr_eq; exact absurd hcl hne_j
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
                hrm_other _ _ _ hnn hrm_j⟩
          obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0 hnot_own0
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hR_comb
            (hreop' n hn) (hlis' n hn) (hws' n hn c0 (by simp [cs_comb, hnn, hn0, hc0]))
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn (by simp [cs_comb, hnn, hn0, hc0]) hend⟩
      unique_tcb := hRows_rel'.unique_tcb
      unique_listen := hRows_rel'.unique_listen
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨hja, ha0⟩
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ := hRows_rel'.reopen_saved_sync at_ row' c0 ha_rel hftw
          rw [hid', hcs_rel'_nm] at hcs_eq
          have := congrArg List.length hcs_eq; simp at this
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody⟩ := hRows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨r1, r2, sv, pre, prev, hsv, by simp [cs_comb, hother_ne j rj hja, ha0.2.2.2.in_names, hcs_eq], hbody⟩ }
  have hNB' : NotBeforeInv mem laws s' cs_comb (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.rto_floor at_ row' c0 ha_rel
        · exact hNB.rto_floor j rj c0 ha0
      persist_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.persist_floor at_ row' c0 ha_rel
        · exact hNB.persist_floor j rj c0 ha0
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.persist_at_una at_ row' c0 ha_rel
        · exact (hNB.persist_at_una j rj c0 ha0).clock_mono hclk_le
      time_wait_exact := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hNB_rel'.time_wait_exact at_ row' c0 ha_rel
        · exact hNB.time_wait_exact j rj c0 ha0
      time_wait_only := hNB_rel'.time_wait_only
      user_timeout_valid := hNB_rel'.user_timeout_valid
      idle_positive_and_eligible := hNB_rel'.idle_positive_and_eligible
      idle_deadlines_exact := hNB_rel'.idle_deadlines_exact
      rtt_min_floor := hNB_rel'.rtt_min_floor
      timers_wake_eq := hNB_rel'.timers_wake_eq }
  have hDue' : DueInv mem laws s' cs_comb (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.owed_conn_replies at_ row' c0 ha_rel
        · exact hDue.owed_conn_replies j rj c0 ha0
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.active_open_syn_due at_ row' c0 ha_rel hss hnx
        · exact (hDue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.ack_deadline_armed at_ row' c0 idx rx ha_rel hrx hna hno
        · obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j rj c0 idx rx ha0 hrx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.unacked_rto_armed at_ row' c0 t0 ha_rel ht0
        · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 ha0 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.zwp_armed at_ row' c0 b ha_rel hpw hlen
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b ha0 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      fin_queued_ready := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.fin_queued_ready at_ row' c0 ha_rel
        · exact hDue.fin_queued_ready j rj c0 ha0
      fin_queued_progress := fun j rj c0 ha hq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.fin_queued_progress at_ row' c0 ha_rel hq
        · rcases hDue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
      unsent_progress := fun j rj c0 ha hft hns hpos hum => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, ha_rel⟩ | ⟨_, ha0⟩
        · exact hDue_rel'.unsent_progress at_ row' c0 ha_rel hft hns hpos hum
        · rcases hDue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
      pending_reset_tracked := hDue_rel'.pending_reset_tracked
      pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs_comb, hR_comb, ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hRel'.no_wire_close, hRel'.open_first⟩

/-- Helper: a `RecReads` on a singleton `[tg]` whose event is a non-protocol user call
forces `cs_rel' nm' = [inc']` with `inc'.start = .fresh`, `inc'.carried = []`, `inc'.own = [tg.ev]`. -/
private theorem recReads_singleton_open
    {cfgOf : Std.Array U8 32#usize → LocalConfig} {secret : Std.Array U8 32#usize}
    {tolPpm : Nat} {cfg : EndpointConfig} {tg : Tagged Msg} {xs : List (Inc Msg)}
    (hrec : RecReads cfgOf secret tolPpm cfg [tg] xs)
    (hno_proto : proj (entries [tg.ev]) = []) :
    ∃ inc', xs = [inc'] ∧ inc'.start = .fresh ∧ inc'.carried = [] ∧ inc'.own = [tg.ev] ∧
      TagOk inc'.pair tg ∧ inc'.Ok cfgOf secret tolPpm cfg := by
  obtain ⟨⟨c0, rest, hxs, hstart, hcar⟩, hlink, -, -, -, hflat, -, htag, hok⟩ := hrec
  rw [hxs] at hlink hflat htag hok
  cases rest with
  | nil =>
    simp only [List.map_singleton, List.flatten_singleton] at hflat
    have hown : c0.own = [tg.ev] := hflat.symm
    have htag0 : TagOk c0.pair tg := by
      obtain ⟨c, hc, htc⟩ := htag 0 tg (by simp)
      simp [incAt, hown] at hc; subst hc; exact htc
    exact ⟨c0, hxs, hstart, hcar, hown, htag0, hok c0 List.mem_cons_self⟩
  | cons d ds =>
    exfalso
    simp only [List.map_cons, Linked] at hlink
    have hend : ended c0.proto = true := hlink.1.1
    have hpref : c0.own = [] ∨ c0.own = [tg.ev] := by
      simp only [List.map_cons, List.flatten_cons] at hflat
      cases hco : c0.own with
      | nil => exact Or.inl rfl
      | cons a rest' =>
        rw [hco] at hflat
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hflat
          obtain ⟨rfl, _⟩ := List.cons.inj hflat
          exact Or.inr rfl
        | cons _ _ => simp at hflat
    have hp0 : c0.proto = [] := by
      show proj (entries (c0.carried ++ c0.own)) = []
      rw [hcar, List.nil_append]
      rcases hpref with h0 | h0 <;> rw [h0]
      · rfl
      · exact hno_proto
    rw [hp0] at hend; cases hend

/-- Fresh passive OPEN (`Closed` slot with `reset = None`) over `TcpTopInvPlus`,
exposing `(row', back, ev)` so both `call_open_passive_fresh_plus` and the
`Reset.Owed` flush+open branch compose cleanly. -/
private theorem step_fresh_open_passive_plus
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := eff })
    (hcb : bound_of bound = ok cb)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_passive
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row lp cb = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopInvPlus mem laws config key { s_in with rows := back (some row') } (l ++ [ev])
        (h ++ [.above (.call (.OpenPassive at_ lp bound, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨res, row', hop, hop_cl, -, -⟩ := TcpLayerTopHandshakeConnSpecs.open_passive_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row lp cb
  obtain ⟨rfl, hr'_st, hr'_lp, hr'_rp, hr'_bnd, hr'_op, hr'_gen, hr'_owes, hr'_now, hr'_nag, hr'_idl,
      hr'_ad, hr'_ka, hr'_ut, hr'_kaa, hr'_uta, hr'_ret, hr'_tos, hr'_hl, hr'_ch, hr'_ecn, hr'_cc,
      hr'_ts, hr'_rst, hr'_rep, hr'_tm, hr'_ack, hr'_sfin, hr'_rfin, hr'_sbs, hr'_sbst, hr'_sbl,
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd, hr'_kow, hr'_ftw, hr'_rcfg⟩ := hop_cl hcl
  obtain ⟨hcms', hr'_suna, hr'_smax, hr'_rnxt, hr'_redg, hr'_twf, hr'_ag, hr'_set⟩ :=
    TcpLayerTopHandshakeOpen.open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row') }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  let nm : Nat := slotRecordId at_ row'
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let la : Option AddressesRoutes.Address := tcpBoundAddr bound
  let tg : Tagged Msg := ⟨none, some (.passive aw), .entry (.user t (.openPassive la))⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive at_ lp bound, data, out)),
    .up (.answer (.Named { row := at_, generation := row'.generation }, out))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t (.openPassive la))],
      agreed := TcpLayerTopHandshakeOpen.defaultAgreed,
      pair := TcpLayerTopHandshakeOpen.passiveDummyPair lp cb }
  have hinc_log : entries inc.log = [.user t (.openPassive la)] := rfl
  have hinc_proto : inc.proto = [] := rfl
  obtain ⟨cs, hreads, ⟨hrows, hRec⟩, hnb, hdue⟩ := H.witness
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hr'_gen]; exact TcpLayerTopHandshakeOpen.wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem
    have hle := hrows.gen_mono at_ row row'.generation hslot hmem
    omega
  have hba_eq : boundToAddr cb = la := TcpLayerTopHandshakeOpen.boundToAddr_of_bound_of hcb
  obtain ⟨net_p, hnet_p, hnet_la⟩ := TcpLayerTopHandshakeOpen.passiveDummyPair_net lp cb
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net_p, hnet_p, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact TcpLayerTopHandshakeTrace.endpointTraceUntimed_openPassive_singleton
      config.receive_bytes key net_p TcpLayerTopHandshakeOpen.defaultAgreed t la
      (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta)
      (by rw [H.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    refine TcpLayerTopHandshakeHostLog.hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by simp [tg, OpensOk, Ev.openCall, aw, la])⟩⟩
      hinc_ok trivial hht_le
      (fun _ p _ hp => by
        have hst_empty : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = true := rfl
          rw [he0, hp0, hl0]
          cases awaitsAt nm (toHostLog l ++ [he]) <;> rfl
        rw [hst_empty] at hp; cases hp)
      (fun _ aw0 _ _ haw0 haw' => by
        have hnew := TcpLayerTopHandshakeSynRecvListenRules.stateOf_listening_some [inc] 1 _ aw0 haw0
        rw [TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl] at hnew
        obtain rfl := Option.some.inj hnew
        have hno := TcpLayerTopHandshakeOpenListen.passive_open_no_overlap hreads hrows hslot hcl hconf haw'
        rw [hba_eq] at hno
        exact hno)
      (fun _ _ _ _ _ h => by simp [tg] at h)
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev H.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t :=
    TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, H.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := H.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := H.kept.above
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact H.kept.allowed.2.1,
      by rw [hrep_eq]; exact H.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append H.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, aw, la, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine TcpLayerTopHandshakeSpecs.forall₂_append H.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := row'.generation }, out)]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append H.kept.down
        (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt'] at hn; rw [hrow' j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt, by rw [hrow' at_]; simp⟩
      · exact ⟨n, hcnt'.trans hn, hj, by rw [hrow' j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hsub_nm : subLog nm (toHostLog (l ++ [ev])) = [tg] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append,
      TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names hfresh]
    simp [he, subLog]
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := H.host_queue.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  have hr'_rep_cl : row'.reports.close = conn.CloseReport.None := by
    have hcl0 : row.reports.close = conn.CloseReport.None := by
      cases h0 : row.reports.close <;> simp [rowPendingReports, h0] at hrow_nil ⊢
    rw [hr'_rep]; exact hcl0
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc :=
    { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
      not_ended := by rw [hinc_proto]; rfl
      not_awaiting_rst := by rw [hinc_proto]; rfl
      not_pending_abort := by rw [hinc_proto]; rfl
      no_abort_call := by rw [hinc_log]; rfl
      no_owed_rst := fun _ h0 => by rw [hinc_proto] at h0; cases h0
      no_pending_obl := (TcpLayerTopHandshakeTrace.endpointFinished_openPassive_singleton
        config.receive_bytes key net_p TcpLayerTopHandshakeOpen.defaultAgreed t la
        (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
      sent_le_now := fun _ _ => by rw [hinc_proto]; rfl
      pair_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st]; rfl
      listening_eq := by rw [hinc_log, hr'_st]; rfl
      listen_sync := fun _ =>
        ⟨rfl, by rw [hinc_log]; rfl, hinc_proto,
         by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
            simp [aw, hr'_bnd, hr'_lp, hba_eq, la],
         by intro e he0; rw [hinc_log, List.mem_singleton] at he0; subst he0; rw [hr'_bnd, hba_eq],
         by intro x hx; rw [hsub_nm] at hx; simp [inc] at hx; subst hx; rfl⟩
      syn_sent_syns := fun h0 => by rw [hr'_st] at h0; cases h0
      syn_recv_passive := fun h0 => by rw [hr'_st] at h0; cases h0
      syn_recv_reopened := fun h0 => by rw [hr'_st] at h0; cases h0
      syn_recv_not_resumed := fun h0 => by rw [hr'_st] at h0; cases h0
      syn_recv_crossing_offer := fun h0 _ => by rw [hr'_st] at h0; cases h0
      syn_recv_listen_carried := fun h0 => by rw [hr'_st] at h0; cases h0
      agreed_scaling_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      agreed_sack_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      live_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      state_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      fin_called_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      fin_in_closing := fun h0 => by rw [hr'_st] at h0; rcases h0 with h0 | h0 | h0 | h0 | h0 <;> cases h0
      fin_sent_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      snd_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      unsent_syn_no_syns := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      rcv_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      rx_ack_window_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      rx_urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      early_above_next := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      kept_fin_backed := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      rx_urgent_floor := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      agreed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
      crossing_offers := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      ts_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      settings_sync := by
        rw [hinc_log]
        simp [nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
          diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall,
          tcpEndpointConfig, conn.Settings.DEFAULT, conn.DEFAULT_R2_MS, hr'_set, hr'_op,
          conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos,
          conn.Conn.hop_limit, TcpLayerTopTimersTickRow.seq_FAR_nat]
      cong_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      ecn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      owed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      receive_mss_ok := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      path_room := fun _ he0 => by rw [hinc_proto] at he0; cases he0
      syn_unacked_no_text := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      syn_ack_peer_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      ecn_setup_syn_ack := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      alive_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      ack_allowance_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      ack_timer_unacked := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      syn_probe_unanswered := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      tw_una_max := fun h0 => by rw [hr'_st] at h0; cases h0
      tw_probe_clear := fun h0 => by rw [hr'_st] at h0; cases h0
      tw_retransmit_clear := fun h0 => by rw [hr'_st] at h0; cases h0
      settings_reads := by
        rw [hinc_log]
        simp [tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
          lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_CHALLENGE_LIMIT,
          conn.DEFAULT_CHALLENGE_INTERVAL_MS]
      retrans_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      rto_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      retrans_timer_ge_lastSend := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      last_send_rto := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      karn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      sent_before := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      written_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      send_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      recv_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
      recv_early_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hr'_rep]
  have hRec' : RecordsInv laws s' cs' := fun j rj hsj => by
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj0⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      exact LastRecords.of_listen hr'_st
    · simp only [cs', hslot_ne_nm j rj hja hsj0, ↓reduceIte]
      exact hRec j rj hsj0
  have hht_le' : ∀ e ∈ toHostLog (l ++ [ev]), ∀ ta, e.time = some ta → ta ≤ r.latest (l ++ [ev]) := by
    intro e he' ta hta
    rw [hlat_eq]
    rw [hthl, List.mem_append, List.mem_singleton] at he'
    rcases he' with hmem | rfl
    · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) (by rw [H.clock_inv.clock_eq]; exact ht_ge)
    · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact Nat.le_of_eq hta.symm
  have hrows' : RowsInv mem laws config key s' cs' (l ++ [ev]) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · rcases hmem with hold | heq
          · have := hrows.gen_mono at_ row g hslot hold; omega
          · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
            dsimp only at hinj; rw [hinj]
        · rcases hmem with hold | heq
          · exact hrows.gen_mono j rj g hsj hold
          · exfalso; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hcms'
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_rst]; exact hrst
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hr'_rep_cl
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj established => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_fin_none j rj hsj established
      est_recv_fin := fun j rj hsj established => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_recv_fin j rj hsj established
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_rbs]; exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_ret]; unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS; rfl
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at hft; exact False.elim hft
        · exact hrows.syn_una_iss_sync j rj hsj hft
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at hft; exact False.elim hft
        · exact hrows.ts_offset_sync j rj hsj hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at hft; exact False.elim hft
        · exact hrows.receive_shift_sync j rj hsj hft
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact ⟨(fun h0 => by rw [hr'_st] at h0; cases h0),
            (fun _ => ⟨hr'_sfin, hr'_rfin, hr'_rbl,
              by rw [hr'_redg, hr'_rnxt]; exact (hrows.pre_sync_clean at_ row hslot).1 hcl⟩),
            (fun h0 => by rw [hr'_st] at h0; cases h0)⟩
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_st] at hft; exact False.elim hft
        · exact hrows.send_max_le_buf j rj hsj hft
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0; simp [inc] at hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n (hn.resolve_right hnn) c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exact ⟨(fun _ h1 => by rw [hinc_proto] at h1; cases h1), (fun _ h1 => by rw [hinc_proto] at h1; cases h1)⟩
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n (hn.resolve_right hnn) c0 hc0 hnc
      listen_start_clean := fun n hn c0 hc0 hns => by
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exfalso; have hfr : nextStart inc.toConn = .fresh := rfl; rw [hfr] at hns; cases hns
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.listen_start_clean n (hn.resolve_right hnn) c0 hc0 hns
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · have hwf := hrows.slot_wf at_ row hslot
          refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.2.2.1), (by rw [hr'_sbs]; exact hwf.2.2.2.1),
            (by rw [hr'_er]; exact hwf.2.2.2.2.1), (by rw [hr'_sck]; exact hwf.2.2.2.2.2.1),
            ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
            Or.inl hr'_ka, Or.inl hr'_ut, (by simp [hr'_idl, hr'_ka, hr'_ut]),
            (fun h0 => by rw [hr'_st] at h0; cases h0),
            (fun _ => ⟨by simp [hr'_tm, conn.Timers.NONE], inc,
              by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm_new, by omega⟩),
            (fun hft => by rw [hr'_st] at hft; exact False.elim hft)⟩
          · refine ⟨by rw [hr'_rbs]; exact hwf.1.1, by rw [hr'_rbl]; exact Nat.zero_le _,
              fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
          · refine ⟨by rw [hr'_sbs]; exact hwf.2.1.1, by rw [hr'_sbl]; exact Nat.zero_le _,
              fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
          · have hsb := hwf.2.2.2.2.2.2.1; unfold TcpLayerSackInv.SackBoardInv at hsb ⊢
            rw [hr'_sck, hr'_suna, hr'_smax]; exact hsb
          · exact { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft
            rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
               a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
              a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hna => by
        have hn_new := hn; have hc0_new := hc0
        rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
          exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
            by rw [hr'_st]; simp, rfl, hrm_new⟩
        · simp only [cs', hnn, ↓reduceIte] at hc0
          have hn_old := hn.resolve_right hnn
          have hcs : cs' n = cs n := by simp [cs', hnn]
          obtain ⟨hend, hrest, -⟩ := hrows.closed_inc_ended n hn_old c0 hc0 (fun ho => hna (hown_mpr n c0 ho))
          exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest_local hreads'
            (by rw [hcs]; exact hrows.reopen_no_syn_data n hn_old)
            (by rw [hcs]; exact hrows.listen_start_clean n hn_old)
            (hrows.all_syns_ws n hn_old c0 hc0) hht_le' hrec' hn_new hc0_new hend⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
        · rw [hr'_st] at hft1; exact False.elim hft1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
          · rw [hr'_st] at hft2; exact False.elim hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt_s at_ lp cb
        rw [hconf] at hbc; obtain rfl := ok_inj hbc
        have hno_conf : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → rj.state = .Listen →
            rj.ends.local_port = lp → bounds_overlap rj.bound cb = ok false := by
          intro j rj hja hsj hjl hjp
          have hov : ∃ b, bounds_overlap rj.bound cb = ok b := by cases rj.bound <;> cases cb <;> exact ⟨_, rfl⟩
          obtain ⟨b, hb⟩ := hov
          cases b with
          | false => exact hb
          | true => exact False.elim (by have := hbc_iff.mpr ⟨j, rj, hja, hsj, hjl, hjp, hb⟩; cases this)
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1a, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨h2a, hs2⟩
          · exact False.elim (hne rfl)
          · rw [hr'_bnd, TcpLayerTopHandshakeOpen.bounds_overlap_symm]
            exact hno_conf i2 r2 h2a hs2 hl2 (hp.symm.trans hr'_lp)
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
          · rw [hr'_bnd]; exact hno_conf i1 r1 h1a hs1 hl1 (hp.trans hr'_lp)
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · rw [hr'_ftw] at hftw; cases hftw
        · have hne_id := hslot_ne_nm j rj hja ha0.1
          simpa [cs', hne_id] using hrows.reopen_saved_sync j rj c0 ha0 hftw }
  have hnb' : NotBeforeInv mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
        · exact hnb.rto_floor j rj c0 ha0
      persist_floor := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
        · exact hnb.persist_floor j rj c0 ha0
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
        · dsimp only [s']; rw [hi_clk]; exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
      time_wait_exact := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; rw [hr'_st] at hc; cases hc
        · exact hnb.time_wait_exact j rj c0 ha0
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact ⟨by simp [hr'_tm, conn.Timers.NONE], hr'_twf⟩
        · exact hnb.time_wait_only j rj hsj hne
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hne hr'_uta)
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hid => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [hr'_tm, conn.Timers.NONE] at hid
        · exact hnb.idle_positive_and_eligible j rj hsj hid
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · refine ⟨by simp [hr'_tm, conn.Timers.NONE, hr'_kaa, hr'_uta],
            fun _ => hr'_kow, fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩, fun h0 => by rw [hr'_idl] at h0; cases h0⟩
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [hr'_rcfg]; exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [hr'_tm, conn.Timers.NONE]
        · exact hnb.timers_wake_eq j rj hsj }
  have hdue' : DueInv mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
        · exact hdue.owed_conn_replies j rj c0 ha0
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_st] at hss; cases hss
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; rw [hi_clk]; dsimp only; omega)⟩)
      fin_queued_ready := fun j rj c0 ha hq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_sfin] at hq; cases hq
        · exact hdue.fin_queued_ready j rj c0 ha0 hq
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at hidx; cases hidx
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp TcpLayerTopHandshakeStatusSet.ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at heo; cases heo
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono hclk_le))
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc_proto] at hpw; cases hpw
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; exact d3.clock_mono hclk_le))
      fin_queued_progress := fun j rj c0 ha hq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_sfin] at hq; cases hq
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega)))
      unsent_progress := fun j rj c0 ha hft hns hpos hum => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_st] at hft; exact False.elim hft
        · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact False.elim (hnr (hr'_rst.trans hrst))
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp hrm_new.no_pending_obl)
        · dsimp only [s']; rw [hi_rep]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }
  have hPlus' : TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ xs) :=
    { kept := hKept'
      no_wire_close := by
        rw [hthl]
        exact H.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hthl]
        exact H.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))
      clock_inv :=
        { key_eq := hi_k.trans H.clock_inv.key_eq
          non_decreasing := hnd'
          clock_eq := by dsimp only [s']; rw [hi_clk]; exact hclk_eq
          host_time_le := fun e he' ta hta => by
            dsimp only [s']; rw [hi_clk]
            rw [hthl, List.mem_append, List.mem_singleton] at he'
            rcases he' with hmem | rfl
            · exact Nat.le_trans (H.clock_inv.host_time_le e hmem ta hta) hclk_le
            · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
              subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
          owed_cap_pos := by dsimp only [s']; rw [hi_o]; exact H.clock_inv.owed_cap_pos
          owed_cap_ok := by dsimp only [s']; rw [hi_o]; exact H.clock_inv.owed_cap_ok
          owed_len_le := by dsimp only [s']; rw [hi_o, hi_ol]; exact H.clock_inv.owed_len_le
          owed_start_lt := by dsimp only [s']; rw [hi_o, hi_os]; exact H.clock_inv.owed_start_lt
          turn_bound := fun n hn hpos => by
            dsimp only [s']; rw [hi_t]; exact H.clock_inv.turn_bound n (hcnt'.symm.trans hn) hpos
          deferred_clock := fun hne => by
            dsimp only [s']; rw [hi_da, hi_clk]
            exact Nat.le_trans (H.clock_inv.deferred_clock (by dsimp only [s'] at hne; rwa [← hi_dm])) hclk_le
          row_now_le := fun j rj hsj => by
            dsimp only [s']; rw [hi_clk]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_now]; exact Nat.le_trans (H.clock_inv.row_now_le at_ row hslot) hclk_le
            · exact Nat.le_trans (H.clock_inv.row_now_le j rj hsj) hclk_le
          row_ecn_hold_clock := fun j rj hsj => by
            dsimp only [s']; rw [hi_clk]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · intro hft; rw [hr'_st] at hft; exact False.elim hft
            · exact (H.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le }
      host_queue :=
        { owed_match := by
            obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := H.host_queue.owed_match
            refine ⟨ost, by rw [howed_eq]; exact h1, by dsimp only [s']; rw [hi_ol]; exact h2,
              fun k hk => by dsimp only [s'] at hk ⊢; rw [hi_o, hi_os]; exact h3 k (by rwa [← hi_ol]),
              h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
            · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
              have hja : j ≠ at_ := by
                intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
              exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse',
                (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
            · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_rst, hrst] at hrst'; cases hrst'
              · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
          deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
            dsimp only [s']; rw [hi_dm]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hcd hr'_cd)
            · exact H.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
          deferred_row_logged := fun j rj hsj hne hcd => by
            dsimp only [s']; rw [hi_da]
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hcd hr'_cd)
            · exact List.mem_append_left _ (H.host_queue.deferred_row_logged j rj hsj hne hcd)
          deferred_owed_imp := fun hne => by
            dsimp only [s'] at hne ⊢; rw [hi_ol]; exact H.host_queue.deferred_owed_imp (by rwa [← hi_dm])
          deferred_mask_bits := by dsimp only [s']; rw [hi_dm]; exact H.host_queue.deferred_mask_bits
          deferred_at_far := fun hz => by
            dsimp only [s'] at hz ⊢; rw [hi_da]; exact H.host_queue.deferred_at_far (by rwa [← hi_dm])
          reports_owed_sound := fun hf j rj hsj => by
            dsimp only [s'] at hf
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rep]; exact hrep0
            · exact H.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
          advice_owed_sound := fun hf j rj hsj => by
            dsimp only [s'] at hf
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_ret]; unfold conn.RetransLimits.DEFAULT; rfl
            · exact H.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
          pending_reports_match := by
            obtain ⟨prs, h1, hnd_p, h2, h3⟩ := H.host_queue.pending_reports_match
            refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
            · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_rep, hpend_eq, hrow_nil, hrep0]; simp
              · exact h2 j rj hsj
            · rw [h3 nm1 r1]; constructor
              · rintro ⟨j, rj, hsj, hid, hrp⟩
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
                exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
              · rintro ⟨j, rj, hsj, hid, hrp⟩
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpend_eq, hrow_nil] at hrp; cases hrp
                · exact ⟨j, rj, hsj, hid, hrp⟩ }
      witness := ⟨cs', hreads', ⟨hrows', hRec'⟩, hnb', hdue'⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      H.clock_inv hreads hrows hPlus'.clock_inv hPlus'.host_queue hreads' hrows'
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, prior⟩
      · right
        refine ⟨?_, ?_⟩
        · simp [AckDeadlinesOkCalls, hinc_proto]
        · intro i rx impossible; rw [hinc_proto] at impossible; cases impossible
      · left
        obtain ⟨slot, _, _, matched⟩ := prior
        have distinct := hslot_ne_nm j rj different slot
        exact ⟨by simp only [cs', distinct, ↓reduceIte], matched.in_names⟩
    · intro n named c0 member inactive
      rw [hnames_eq, List.mem_append, List.mem_singleton] at named
      by_cases same : n = nm
      · subst n
        simp only [cs', ↓reduceIte, List.mem_singleton] at member
        subst c0
        exact False.elim (inactive ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
          by rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        simp only [cs', same, ↓reduceIte] at member
        exact ⟨named.resolve_right same, member, fun active => inactive (hown_mpr n c0 active)⟩
    · exact hPlus'.kept.allowed.2.2.2.2.1
  exact ⟨row', back, ev, hmut, hop, rfl, hPlus', forward⟩

/-- Fresh passive OPEN (`reset = None`) over `TcpTopInvPlus`. -/
theorem call_open_passive_fresh_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hcb : bound_of bound = ok cb) (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed) (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX) (hrep : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    CallOblPlus mem laws config key s l h now (.OpenPassive at_ lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := slotSome_row hslot
  obtain ⟨reuse, reusable, reuse_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s at_
  have canReuse : reuse = true := reuse_iff.mpr ⟨row, read, hgen, hrep, fun imp => absurd hrst imp⟩
  rw [canReuse] at reusable
  obtain ⟨refusal, refused, -, -⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    unfold user.Conn.open_passive_refusal at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, clock, effective, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have noConflict : Tcp.listen_conflicts mem s1 at_ lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
  have reusable1 : Tcp.row_reusable mem s1 at_ = ok true := by simpa [Tcp.row_reusable, s1] using reusable
  obtain ⟨flushed, flush, equivalent⟩ := TcpLayerTopHandshakeConnSpecs.flush_row_reset_none_spec laws.rows s1 at_
    (Or.inr ⟨row, read, hrst⟩)
  obtain ⟨row', back, ev, mutable, opened, atClock, related, forward⟩ :=
    step_fresh_open_passive_plus now eff at_ lp bound cb data out row H
      effective equivalent hcb hslot hcl hrst hgen hrep hconf
  let final : Tcp M Bf Rn Rw Ow := { flushed with rows := back (some row') }
  have call : (tcpHostApi mem).call s now (.OpenPassive at_ lp bound, data, out) =
      ok ((.Named { row := at_, generation := row'.generation }, out), final) :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [clock, bind_ok]; simp only [uncurry_apply_pair]
      have sameClock : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [sameClock]; unfold Tcp.host_open_passive
      simp only [hcb, s1, read, noConflict, refused, reusable1, flush, mutable, opened,
        bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte]
      rfl)
  refine ⟨(.Named { row := at_, generation := row'.generation }, out), final,
    [ev], call, related, ?_, forward⟩
  intro e member t' time
  obtain rfl := List.mem_singleton.mp member
  exact (Option.some.inj (atClock.symm.trans time)).symm

/-- **Field 8 (`call_open_passive`) — EXACT `RecordsPreserved.call_open_passive` signature.** -/
theorem call_open_passive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h) :
    CallOblPlus mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨cb, hcb, -⟩ := TcpLayerTopHandshakeHostSpecs.bound_of_spec bound
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
  cases o with
  | none =>
    obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
    let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
        ok ((.Refused .InsufficientResources, out), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [Tcp.host_open_passive, s1, hcb, ho, bind_ok, uncurry_apply_pair,
          core.option.Option.is_none, Option.isNone, ↓reduceIte])
    exact callOblPlus_of_refused_rowsEquiv now eff (.OpenPassive row lp bound) data out
      .InsufficientResources .insufficientResources H heff hcall
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | some c =>
    obtain ⟨cs, -, hRows, -, -⟩ := H.witness
    obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.1.count_ok
    obtain ⟨bconf, hconf, -⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
    cases bconf with
    | true => exact call_open_passive_refused_port_in_use_plus now row lp bound cb data out c H hcb ho hconf
    | false =>
      obtain ⟨oref, href, href_cl, href_ne⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec c
      cases oref with
      | some e =>
        obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
        let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
        have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
        obtain ⟨te, hte, hmatch_fn, -⟩ := TcpLayerTopHandshakeHostSpecs.tcp_error_of_spec e
        obtain ⟨err, herr⟩ := hmatch_fn (href_ne e rfl)
        have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
            ok ((.Refused te, out), s1) :=
          TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
            unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
            have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
            rw [hs1]; simp only [Tcp.host_open_passive, s1, hcb, ho, hconf1, href, hte, bind_ok,
              uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
        exact callOblPlus_of_refused_rowsEquiv now eff (.OpenPassive row lp bound) data out
          te err H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) herr
      | none =>
        have hcl : c.state = .Closed := href_cl rfl
        obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
        cases breus with
        | false =>
          obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
          have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [Tcp.row_reusable, s1] using hreus
          have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
              ok ((.Refused .InsufficientResources, out), s1) :=
            TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
              unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
              have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
              rw [hs1]; simp only [Tcp.host_open_passive, s1, hcb, ho, hconf1, href, hreus1, bind_ok,
                uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
          exact callOblPlus_of_refused_rowsEquiv now eff (.OpenPassive row lp bound) data out
            .InsufficientResources .insufficientResources H heff hcall
            (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
        | true =>
          obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
          rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
          have hrow_lt : row.val < n_cnt.val := by
            by_contra hge
            have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
            rw [ho] at hnone; cases ok_inj hnone
          have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
          cases hrst : c.reset with
          | None => exact call_open_passive_fresh_plus now row lp bound cb data out c H hcb hslot hcl hrst hgen hrep0 hconf
          | Owed ends sq tos hop ts_p ts_v ts_e =>
            obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
            let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
            have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
            have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [Tcp.row_reusable, s1] using hreus
            have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hrst_cap (by rw [hrst]; simp)
            obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hPlus_fl, hOT_fl⟩ :=
              step_flush_row_reset_owed_plus now eff row c ends sq tos hop ts_p ts_v ts_e H heff hslot hcl hrst hcap
            let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
            let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
            have heff_fl : eff.val = max s_fl.clock.val now.val := by rw [hfl_clk, heff]; omega
            have hconf_fl : Tcp.listen_conflicts mem s_fl row lp cb = ok false := by
              obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row lp cb
              cases bc with
              | false => exact hbc
              | true =>
                exfalso
                obtain ⟨j, rj, hjr, hsj, hjl, hjp, hov⟩ := hbc_iff.mp rfl
                obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                obtain ⟨bc0, hbc0, hbc0_iff⟩ := TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
                rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hjl, hjp, hov⟩) (by decide)
            have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
              cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
            obtain ⟨row', back, ev, hmut, hop2, hev_t, hPlus', hfw⟩ :=
              step_fresh_open_passive_plus now eff row lp bound cb data out row_fl
                hPlus_fl heff_fl (by rw [hs_fl_eq]; exact TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s_fl)
                hcb hslot_fl rfl rfl hgen hrep0 hconf_fl
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
            have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
              have hlat_fl : r.latest (l ++ [ev_fl]) = t :=
                TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev_fl now rfl
              change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
              rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
            rw [hclk_eq_fl] at hev_t hfw
            have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
                ok ((.Named { row := row, generation := row'.generation }, out), s') :=
              TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]; unfold Tcp.host_open_passive
                simp only [hcb, s1, ho, hconf1, href, hreus1, hfl, hmut, hop2, bind_ok, uncurry_apply_pair,
                  core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                rfl)
            have hPlus_comb : TcpTopInvPlus mem laws config key s' (l ++ [ev_fl, ev])
                (h ++ [.above (.call (.OpenPassive row lp bound, data, out)),
                       .up (.answer (.Named { row := row, generation := row'.generation }, out))]) := by
              simpa [List.append_assoc] using hPlus'
            have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
              rcases he' with rfl | rfl
              · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
              · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
            have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
              simpa [List.append_assoc] using hfw (hOT_fl recoverable)
            exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev_fl, ev],
              hcall, hPlus_comb, hAt, hOT⟩

/-- Fresh active OPEN (`Closed` slot with `reset = None`) over `TcpTopInvPlus`,
built directly on public `TcpLayerTopHandshakeOpen.step_fresh_open_active_with_estimator`
+ `tcpTopInvPlus_of_fresh_open_splice` + `rowRecords_of_open_active`. -/
private theorem step_fresh_open_active_plus
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (TcpLayerTopHandshakeArriveBase.netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopInvPlus mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨row', back, ev, ⟨hmut, hoa, hev_t, hRel', hOT⟩, hev_eq, -, -⟩ :=
    TcpLayerTopHandshakeOpen.step_fresh_open_active_with_estimator now eff at_ la lp ra rp net
      data out row H.toRel heff heq_in hnet hslot hcl hrst hgen hrep0 hconf href ts_off hts_sync
  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row'') }
  let nm' : Nat := slotRecordId at_ row'
  let tg : Tagged Msg := ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
    .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩
  have hrow''_facts : row'.state = .SynSent ∧ row'.ends = ends ∧ row'.generation = row.generation.wrapping_add 1#u64 := by
    obtain ⟨r0, rowFacts, -⟩ := TcpLayerTopHandshakeConnOps.open_active_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row ends eff href
    rw [hoa] at rowFacts
    obtain ⟨heq0, hst, hgen', hends, -⟩ := rowFacts
    obtain rfl := (Prod.mk.inj (ok_inj heq0)).2
    exact ⟨hst, hends, hgen'⟩
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hrow''_facts.2.2]; exact TcpLayerTopHandshakeOpen.wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm' ∉ names (toHostLog l) := by
    intro hmem
    obtain ⟨_, _, ⟨hrows, _⟩, _, _⟩ := H.witness
    have hle := hrows.gen_mono at_ row row'.generation hslot hmem
    omega
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row''
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row'') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    change s.clock.val ≤ s_in.clock.val; rw [hi_clk]; change s.clock.val ≤ eff.val; rw [heff]; exact Nat.le_max_left _ _
  rw [hev_eq] at hRel'
  have hPlus' : TcpTopInvPlus mem laws config key s' (l ++ [.host (.conn nm' tg)])
      (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
             .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) := by
    refine tcpTopInvPlus_of_fresh_open_splice H hRel' hslot hcl hcnt' hrow' rfl hfresh hclk_le
      (fun n hne => TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hne) (toHostLog l) tg) ?_
    intro cs cs_rel' hR hRows hR_rel' hRows_rel'
    have hthl : toHostLog (l ++ [.host (.conn nm' tg)]) = toHostLog l ++ [.conn nm' tg] := by
      rw [toHostLog_append]; rfl
    have hnm_in : nm' ∈ names (toHostLog (l ++ [.host (.conn nm' tg)])) := by
      rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; simp [names]
    have hsub_nm : subLog nm' (toHostLog (l ++ [.host (.conn nm' tg)])) = [tg] := by
      rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append,
        TcpLayerTopHandshakeHostLog.subLog_eq_nil_of_not_mem_names hfresh]
      simp [subLog]
    have hrec_nm := hR_rel'.1 nm' hnm_in
    rw [hsub_nm] at hrec_nm
    obtain ⟨inc', hcs_eq, hstart, hcar, hown, htag, hok⟩ := recReads_singleton_open hrec_nm rfl
    obtain ⟨n_cnt, hcnt_s, hat_lt0, hrow_s⟩ := hslot
    have hslot_at' : SlotSome mem s' at_ row'' :=
      ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt0, by rw [hrow' at_]; simp⟩
    have hft_row'' : HasFourTuple row''.state := by change HasFourTuple row'.state; rw [hrow''_facts.1]; trivial
    obtain ⟨inc0, hlast0, hrm0, -⟩ :=
      ((hRows_rel'.slot_wf at_ row'' hslot_at').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_row'').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hinc0_eq : inc0 = inc' := by
      have : (cs_rel' nm').getLast? = some inc0 := hlast0
      rw [hcs_eq, List.getLast?_singleton, Option.some.injEq] at this
      exact this.symm
    subst inc0
    have hpair_eq : inc'.pair = endsToPair ends := by
      have hp := hrm0.pair_eq hft_row''
      change endsToPair row'.ends = inc'.pair at hp
      rw [hrow''_facts.2.1] at hp
      exact hp.symm
    have hinc'_log : inc'.log = [Ev.entry (Entry.user t (.openActive (some (tcpToAddr la)) false none))] := by
      show inc'.carried ++ inc'.own = _; rw [hcar, hown]; rfl
    have hinc'_proto : inc'.proto = [] := by
      change proj (entries inc'.log) = []; rw [hinc'_log]; rfl
    obtain ⟨bc_c, hbc_c, hbc_c_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s at_ ends
    rw [hconf] at hbc_c; obtain rfl := ok_inj hbc_c
    have hno_tcb_ends : ∀ nm0, nm0 ≠ nm' →
        endsToPair ends ∉ (recordAt (fun n => if n ∈ names (toHostLog l) then cs n else []) (toHostLog l) nm0).tcbs := by
      intro nm0 _ hmem_tcb
      by_cases hnm0_in : nm0 ∈ names (toHostLog l)
      · have hrec0 := hR.1 nm0 hnm0_in
        simp only [hnm0_in, ↓reduceIte] at hrec0
        have htot : (subLog nm0 (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (cs nm0) := by
          simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec0.2.2.2.2.2.1
        have hne_cs : cs nm0 ≠ [] := by obtain ⟨c0, rest, hc0, -⟩ := hrec0.1; rw [hc0]; simp
        let init0 := (cs nm0).dropLast
        let c_last := (cs nm0).getLast hne_cs
        have hsp : cs nm0 = init0 ++ [c_last] := (List.dropLast_append_getLast hne_cs).symm
        have hcur : current (cs nm0) (subLog nm0 (toHostLog l)).length = some (c_last, c_last.log) := by
          rw [htot, hsp, TcpLayerTopHandshakeHostLog.current_append_right init0 [c_last] (by simp)
            (by rw [TcpLayerTopHandshakeHostLog.totalOwn_append]; omega)]
          have hsub : TcpLayerTopHandshakeHostLog.totalOwn (init0 ++ [c_last]) - TcpLayerTopHandshakeHostLog.totalOwn init0 = c_last.own.length := by
            rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
              TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
          simp [current, hsub, Conn.log]
        unfold recordAt stateOf at hmem_tcb
        simp only [hnm0_in, ↓reduceIte] at hmem_tcb
        rw [hcur] at hmem_tcb; dsimp only at hmem_tcb
        split at hmem_tcb
        · cases hmem_tcb
        · rename_i hne_end
          have hne_end' : ended c_last.proto = false := by cases h0 : ended c_last.proto <;> simp_all [Conn.proto]
          have hc_in : c_last ∈ cs nm0 := by rw [hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hown : ActiveRowOwns mem laws s l nm0 c_last := by
            by_contra hno
            have hend := (hRows.closed_inc_ended nm0 hnm0_in c_last hc_in hno).1
            rw [hend] at hne_end'; cases hne_end'
          obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
          split at hmem_tcb
          · split at hmem_tcb
            · cases hwa : awaitsAt nm0 (toHostLog l) <;> simp [hwa] at hmem_tcb
            · rename_i hnot_lis
              split at hmem_tcb
              · simp only [List.mem_singleton] at hmem_tcb
                have hft_j : HasFourTuple rj.state := by
                  cases hstj : rj.state with
                  | Closed => exact absurd hstj hne_cl
                  | Listen => exact absurd (hrm_j.listen_sync hstj).1 hnot_lis
                  | _ => trivial
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
                have hends_eq : rj.ends = ends := TcpLayerTopHandshakeOpen.endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
                exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
              · cases hmem_tcb
          · rename_i hne_st
            simp only [List.mem_singleton] at hmem_tcb
            have hft_j : HasFourTuple rj.state := by
              cases hstj : rj.state with
              | Closed => exact absurd hstj hne_cl
              | Listen =>
                exfalso; apply hne_st
                change (phase c_last.agreed c_last.proto == .start) = true
                rw [hrm_j.phase_eq]; simp [rowPhase, hstj]
              | _ => trivial
            have hja : j ≠ at_ := by
              intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
              obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
            have hends_eq : rj.ends = ends := TcpLayerTopHandshakeOpen.endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
            exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
      · unfold recordAt stateOf at hmem_tcb
        simp [hnm0_in, current] at hmem_tcb
    have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
      intro a ha ta tb hta htb
      simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
      exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta)
        (by rw [H.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
    have hR_comb : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.host (.conn nm' tg)]))
        (fun n => if n = nm' then [inc'] else if n ∈ names (toHostLog l) then cs n else []) := by
      rw [hthl]
      refine TcpLayerTopHandshakeHostLog.hostReads_snoc_fresh_conn hR nm' tg inc' hfresh hstart hcar hown
        (fun h0 => by rw [hinc'_proto] at h0; cases h0) htag hok trivial hht_le
        (fun nm0 p hne hp => by
          have hst_eq : (stateOf [inc'] 1 (awaitsAt nm' (toHostLog l ++ [.conn nm' tg]))).tcbs = [endsToPair ends] := by
            unfold stateOf
            have hc : current [inc'] 1 = some (inc', inc'.log) := by
              simp [current, hown, Conn.log, hcar]
            rw [hc]; dsimp only
            have he0 : ended (proj (entries inc'.log)) = false := by rw [hinc'_log]; rfl
            have hp0 : phase inc'.agreed (proj (entries inc'.log)) = .start := by rw [hinc'_log]; rfl
            have hl0 : listens inc'.log = false := by rw [hinc'_log]; rfl
            have ha0 : activeOpen inc'.log = true := by rw [hinc'_log]; rfl
            rw [he0, hp0, hl0, ha0, hpair_eq]; rfl
          rw [hst_eq, List.mem_singleton] at hp; subst hp
          exact hno_tcb_ends nm0 hne)
        (fun _ _ _ _ haw _ => by
          have hl_nil : (stateOf [inc'] 1 (awaitsAt nm' (toHostLog l ++ [.conn nm' tg]))).listening = [] := by
            unfold stateOf
            have hc : current [inc'] 1 = some (inc', inc'.log) := by
              simp [current, hown, Conn.log, hcar]
            rw [hc]; dsimp only
            have he0 : ended (proj (entries inc'.log)) = false := by rw [hinc'_log]; rfl
            have hp0 : phase inc'.agreed (proj (entries inc'.log)) = .start := by rw [hinc'_log]; rfl
            have hl0 : listens inc'.log = false := by rw [hinc'_log]; rfl
            have ha0 : activeOpen inc'.log = true := by rw [hinc'_log]; rfl
            rw [he0, hp0, hl0, ha0]; rfl
          rw [hl_nil] at haw; cases haw)
        (fun _ _ _ _ p _ hp nm0 hne => by
          rcases hp with hx | rfl
          · cases hx
          · rw [hpair_eq]; exact hno_tcb_ends nm0 hne)
    exact ⟨inc', hcs_eq, hR_comb,
      rowRecords_of_open_active (lwB := bufLaw laws) (lwE := runsLaw laws) hcl href hoa hcar hown⟩
  exact ⟨row', back, ev, hmut, hoa, hev_t, hev_eq ▸ hPlus', hOT⟩

/-- Fresh active OPEN (`reset = None`) over `TcpTopInvPlus`. -/
theorem call_open_active_fresh_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s row c)
    (hcl : c.state = .Closed) (hrst : c.reset = conn.Reset.None)
    (hgen : c.generation ≠ core.num.U64.MAX) (hrep0 : c.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s { network := net, local_port := lp, remote_port := rp } = ok false) :
    CallOblPlus mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ho : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c) := slotSome_row hslot
  obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
  have hbreus : breus = true := hreus_iff.mpr ⟨c, ho, hgen, hrep0, fun imp => absurd hrst imp⟩
  rw [hbreus] at hreus
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [Tcp.row_reusable, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by simpa [Tcp.owed_matches_ends, s1] using howed
  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
    rw [← show c.incarnation.state = .Closed from hcl]
  obtain ⟨s_fl, hfl, heq_fl⟩ := TcpLayerTopHandshakeConnSpecs.flush_row_reset_none_spec laws.rows s1 row
    (Or.inr ⟨c, ho, hrst⟩)
  have hkey_fl : s_fl.key = key := heq_fl.2.2.2.1.trans H.clock_inv.key_eq
  obtain ⟨ts_off, hts_off, hts_val⟩ := TcpLayerTopHandshakeOpen.ts_offset_spec s_fl.key ends
  have hts_sync :
      ts_off.val = (tcpTsOffset key (TcpLayerTopHandshakeArriveBase.netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
    rw [hkey_fl] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
  obtain ⟨row', back, ev, hmut, hoa, hev_t, hPlus'', hforward⟩ :=
    step_fresh_open_active_plus now eff row la lp ra rp net data out c
      H heff heq_fl hnet hslot hcl hrst hgen hrep0 hconf href ts_off hts_sync
  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'') }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Named { row := row, generation := row''.generation }, out), s'') :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows row = ok (some c) := ho
      rw [hs1]; unfold Tcp.host_open_active
      rw [hnet, bind_ok]; dsimp only
      rw [hends, hrow1, bind_ok]; dsimp only
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show c.incarnation.state = .Closed from hcl]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [hc_cl_eq, href, bind_ok]; dsimp only
      rw [hreus1, bind_ok]; simp only [↓reduceIte]
      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfl, bind_ok, hts_off, bind_ok, hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hoa, bind_ok]
      simp only [bind_ok, uncurry_apply_pair]
      rfl)
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
  exact ⟨(.Named { row := row, generation := row''.generation }, out), s'', [ev],
    hcall, hPlus'', hAt, hforward⟩

/-- **Field 9 (`call_open_active`) — EXACT `RecordsPreserved.call_open_active` signature.** -/
theorem call_open_active_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h) :
    CallOblPlus mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨onet, hnet⟩ := TcpLayerTopHandshakeOpen.network_of_spec la ra
  cases onet with
  | none =>
    obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
    let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
        ok ((.Refused .InvalidRemote, out), s1) :=
      TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]; simp only [Tcp.host_open_active, hnet, bind_ok, uncurry_apply_pair])
    exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
      .InvalidRemote .invalidRemote H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
  | some net =>
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
    cases o with
    | none =>
      obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
      let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
      have hrows : s1.rows = s.rows := rfl
      have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
          ok ((.Refused .InsufficientResources, out), s1) :=
        TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
          unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
          have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
          rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, bind_ok, uncurry_apply_pair,
            core.option.Option.is_none, Option.isNone, ↓reduceIte])
      exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
        .InsufficientResources .insufficientResources H heff hcall
        (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
    | some c =>
      obtain ⟨cs, -, hRows, -, -⟩ := H.witness
      obtain ⟨n_cnt, hcnt_s, -⟩ := hRows.1.count_ok
      obtain ⟨bconf, hconf, -⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
      cases bconf with
      | true =>
        obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
        let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
        have hrows : s1.rows = s.rows := rfl
        have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
        have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok true := by simpa [Tcp.connect_conflicts, s1] using hconf
        have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
            ok ((.Refused .ConnectionAlreadyExists, out), s1) :=
          TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
            unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
            have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
            rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, bind_ok, uncurry_apply_pair,
              core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
        exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
          .ConnectionAlreadyExists .connectionAlreadyExists H heff hcall
          (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
      | false =>
        by_cases hlis : c.state = .Listen
        · obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hrows : s1.rows = s.rows := rfl
          have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
          have hlis' : c.incarnation.state = .Listen := hlis
          have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
          have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
              ok ((.Refused .InsufficientResources, out), s1) :=
            TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
              unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
              have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
              rw [hs1]; simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hlis', bind_ok, uncurry_apply_pair,
                core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
          exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
            .InsufficientResources .insufficientResources H heff hcall
            (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
        · obtain ⟨oref, href, href_ne⟩ := TcpLayerTopHandshakeOpen.open_active_refusal_spec c ends
          cases oref with
          | some e =>
            obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
            let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
            have hrows : s1.rows = s.rows := rfl
            have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
            have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
            obtain ⟨te, hte, hmatch_fn, -⟩ := TcpLayerTopHandshakeHostSpecs.tcp_error_of_spec e
            obtain ⟨err, herr⟩ := hmatch_fn (href_ne e rfl)
            have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                ok ((.Refused te, out), s1) :=
              TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]
                cases hst : c.incarnation.state with
                | Listen => exact absurd hst hlis
                | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  have hc_eq : ({ c with incarnation.state := c.incarnation.state } : conn.Conn Bf Rn) = c := rfl
                  simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                    bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                  rw [← hst, hc_eq, href, bind_ok]; simp only [hte, bind_ok, uncurry_apply_pair])
            exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
              te err H heff hcall (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) herr
          | none =>
            have hcl : c.state = .Closed :=
              (TcpLayerTopHandshakeTrace.open_active_refusal_none_facts c ends href).1.resolve_right hlis
            obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
            cases breus with
            | false =>
              obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
              let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
              have hrows : s1.rows = s.rows := rfl
              have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
              have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
              have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [Tcp.row_reusable, s1] using hreus
              have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                  ok ((.Refused .InsufficientResources, out), s1) :=
                TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                  unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                  have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                  rw [hs1]
                  have hst : c.incarnation.state = .Closed := hcl
                  have hc_cl : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by rw [← hst]
                  simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                    bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                  rw [hc_cl, href, bind_ok]; simp only [hreus1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
              exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
                .InsufficientResources .insufficientResources H heff hcall
                (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
            | true =>
              obtain ⟨bowed, howed⟩ := TcpLayerTopHandshakeSpecs.owed_matches_ends_spec laws s ends H.clock_inv.owed_cap_ok
              cases bowed with
              | true =>
                obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
                let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                have hrows : s1.rows = s.rows := rfl
                have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
                have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [Tcp.row_reusable, s1] using hreus
                have howed1 : Tcp.owed_matches_ends mem s1 ends = ok true := by simpa [Tcp.owed_matches_ends, s1] using howed
                have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                    ok ((.Refused .InsufficientResources, out), s1) :=
                  TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                    unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                    have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                    rw [hs1]
                    have hst : c.incarnation.state = .Closed := hcl
                    have hc_cl : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by rw [← hst]
                    simp only [Tcp.host_open_active, hrows, hnet, ho, hends, hconf1, hst,
                      bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                    rw [hc_cl, href, bind_ok]; simp only [hreus1, howed1, bind_ok, uncurry_apply_pair, ↓reduceIte])
                exact callOblPlus_of_refused_rowsEquiv now eff (.OpenActive row la lp ra rp) data out
                  .InsufficientResources .insufficientResources H heff hcall
                  (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) trivial
              | false =>
                obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
                rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
                have hrow_lt : row.val < n_cnt.val := by
                  by_contra hge
                  have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
                  rw [ho] at hnone; cases ok_inj hnone
                have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
                cases hrst : c.reset with
                | None =>
                  exact call_open_active_fresh_plus now row la lp ra rp data out net c H
                    hnet hslot hcl hrst hgen hrep0 hconf href howed
                | Owed ends_o sq tos hop ts_p ts_v ts_e =>
                  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
                  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by simpa [Tcp.connect_conflicts, s1] using hconf
                  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [Tcp.row_reusable, s1] using hreus
                  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by simpa [Tcp.owed_matches_ends, s1] using howed
                  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
                    rw [← show c.incarnation.state = .Closed from hcl]
                  have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hrst_cap (by rw [hrst]; simp)
                  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hPlus_fl, hOT_fl⟩ :=
                    step_flush_row_reset_owed_plus now eff row c ends_o sq tos hop ts_p ts_v ts_e H heff hslot hcl hrst hcap
                  let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
                  let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
                  have heff_fl : eff.val = max s_fl.clock.val now.val := by rw [hfl_clk, heff]; omega
                  have hconf_fl : Tcp.connect_conflicts mem s_fl row ends = ok false := by
                    obtain ⟨bc, hbc, hbc_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row ends
                    cases bc with
                    | false => exact hbc
                    | true =>
                      exfalso
                      obtain ⟨j, rj, hjr, hsj, hft, heq⟩ := hbc_iff.mp rfl
                      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                      rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                      obtain ⟨bc0, hbc0, hbc0_iff⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
                      rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                      exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hft, heq⟩) (by decide)
                  have href_fl : user.Conn.open_active_refusal row_fl ends = ok none := by
                    unfold user.Conn.open_active_refusal at href ⊢; simpa [row_fl, hcl] using href
                  have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
                    cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
                  obtain ⟨ts_off, hts_off, hts_val⟩ := TcpLayerTopHandshakeOpen.ts_offset_spec s_fl.key ends
                  have hts_sync :
                      ts_off.val = (tcpTsOffset key (TcpLayerTopHandshakeArriveBase.netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
                    rw [hPlus_fl.clock_inv.key_eq] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
                  obtain ⟨row', back, ev, hmut, hoa, hev_t, hPlus'', hfw⟩ :=
                    step_fresh_open_active_plus now eff row la lp ra rp net data out row_fl
                      hPlus_fl heff_fl (by rw [hs_fl_eq]; exact TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s_fl)
                      hnet hslot_fl rfl rfl hgen hrep0 hconf_fl href_fl ts_off hts_sync
                  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
                  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'') }
                  have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
                    have hlat_fl : r.latest (l ++ [ev_fl]) = t :=
                      TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev_fl now rfl
                    change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
                    rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
                  rw [hclk_eq_fl] at hev_t hfw
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                      ok ((.Named { row := row, generation := row''.generation }, out), s'') :=
                    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
                      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows row = ok (some c) := ho
                      rw [hs1]; unfold Tcp.host_open_active
                      rw [hnet, bind_ok]; dsimp only
                      rw [hends, hrow1, bind_ok]; dsimp only
                      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [show c.incarnation.state = .Closed from hcl]
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hfl, bind_ok, hts_off, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hPlus_comb : TcpTopInvPlus mem laws config key s'' (l ++ [ev_fl, ev])
                      (h ++ [.above (.call (.OpenActive row la lp ra rp, data, out)),
                             .up (.answer (.Named { row := row, generation := row''.generation }, out))]) := by
                    simpa [List.append_assoc] using hPlus''
                  have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with rfl | rfl
                    · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
                    · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
                    simpa [List.append_assoc] using hfw (hOT_fl recoverable)
                  exact ⟨(.Named { row := row, generation := row''.generation }, out), s'', [ev_fl, ev],
                    hcall, hPlus_comb, hAt, hOT⟩

end OpenCalls

#print axioms tcpTopInvPlus_of_same_rows_same_hostLog
#print axioms callOblPlus_of_refused_rowsEquiv
#print axioms clear_deferred_plus
#print axioms unblocked_step_plus_at
#print axioms records_unblocked
#print axioms unblocked_step_plus
#print axioms release_of_same_hostLog
#print axioms refused_of_same_hostLog
#print axioms refused_upperRefusal_plus
#print axioms pull_core_plus
#print axioms pull_step_plus
#print axioms pull_of_same_hostLog
#print axioms deferred_nothing_plus
#print axioms deferred_reset_plus
#print axioms deferred_row_unarmed_plus
#print axioms deferred_row_plus
#print axioms timerRowDeferred_live_plus
#print axioms deferred_of_same_hostLog
#print axioms apply_setting_records_fields
#print axioms rowRecords_of_rowStepOk
#print axioms step_status_or_setting_conn_plus
#print axioms call_status_plus
#print axioms call_set_plus
#print axioms step_flush_row_reset_owed_plus
#print axioms open_active_records_fields
#print axioms rowRecords_of_open_active
#print axioms call_open_passive_fresh_plus
#print axioms call_open_passive_plus
#print axioms call_open_active_fresh_plus
#print axioms call_open_active_plus

end TcpLayerTopRowsInvPlusHost
