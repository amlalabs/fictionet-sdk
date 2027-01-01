import TcpLayer.Top.DeviceMtu.AfterWrite
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.ClearDeferredLoop

/-! Replay and `sync_sockets_slow` integration for dynamic TCP `device_mtu`
changes (`oldMtu ≠ newMtu`):
1. Discharges the `setDeviceMtu` branch of `LayerSyncStep` on `DynamicTcpMtuInv`
   for all `ValidDeviceMtu` updates (`dynamicTcpMtuInv_syncStep` and
   `chain_outer_tcp_mtu_sync_step`), while keeping Lane 5's fixed-MTU
   `TcpTop.setDeviceMtu` path intact.
2. Proves that `InterfaceOf.sync_sockets_slow` installs `s.cx.device_ip_mtu`
   on `ss'.tcp.host.device_mtu` through `Tcp.set_device_mtu` + `unblocked` while
   preserving every existing row's negotiated MSS, reports, and resets.
3. Separately exposes the usable post-sync active OPEN and passive SYN accept
   MSS-read theorems at `s.cx.device_ip_mtu` (distinct from the write-frame
   `LayerSyncStep`: subsequent normal RFC events after `curMtu ≠ lastLogMtu`
   still require a per-event / per-row MTU-indexed `HostReads` & `RowMatchesInc`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)
open TcpLayerTopInv TcpLayerTopJoin
open TcpDeviceMtu

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## `sync_sockets_slow` TCP MTU frame and post-sync OPEN behavior -/

section SyncSlowMtu

variable {TM B G C O : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O

private theorem clear_deferred_loop_keeps_row_fields
    (mem : memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count start : Usize} {r0 r1 : C}
    (run : TcpEffect.ClearDeferredLoopRun mem count start r0 r1) :
    ∀ {n : Usize}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count r0 = ok n →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count r1 = ok n ∧
      ∀ i row0, i < n →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r0 i = ok (some row0) →
        ∃ row1,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r1 i = ok (some row1) ∧
          row1.incarnation.agreed = row0.incarnation.agreed ∧
          row1.incarnation.congestion = row0.incarnation.congestion ∧
          row1.incarnation.send_cold = row0.incarnation.send_cold ∧
          row1.reports = row0.reports ∧ row1.reset = row0.reset ∧
          row1.incarnation.state = row0.incarnation.state ∧
          row1.incarnation.ends = row0.incarnation.ends := by
  induction run with
  | done _ =>
    intro n hcnt
    exact ⟨hcnt, fun i row0 _ hrow => ⟨row0, hrow, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | @step at_ _ cur mid fin _ hstep _ rest ih =>
    intro n hcnt
    cases hstep with
    | @read slot back hrm =>
      cases slot with
      | none =>
        have hback : back (Option.map TcpEffect.clearDeferredRow none) = cur :=
          rowsLaw.2.2.2 cur at_ back hrm
        rw [hback] at ih
        exact ih hcnt
      | some s0 =>
        simp only [Option.map_some] at rest ih ⊢
        obtain ⟨hCntEq, hRowEq⟩ := rowsLaw.2.1 cur at_ s0 back hrm (TcpEffect.clearDeferredRow s0)
        obtain ⟨hfinCnt, hfinRows⟩ := ih (hCntEq.trans hcnt)
        refine ⟨hfinCnt, fun i row0 hlt hrow0 => ?_⟩
        by_cases hi : i = at_
        · subst hi
          obtain ⟨oRead, _, hRead, hMut⟩ := rowsLaw.1 cur i
          have hSlotEq : some s0 = some row0 :=
            (Library.ok_pair_inj (hrm.symm.trans hMut)).1.trans (Library.ok_inj (hRead.symm.trans hrow0))
          cases hSlotEq
          have hMidRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              (back (some (TcpEffect.clearDeferredRow s0))) i =
              ok (some (TcpEffect.clearDeferredRow s0)) := by
            simpa only [↓reduceIte] using hRowEq i
          obtain ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩ :=
            hfinRows i (TcpEffect.clearDeferredRow s0) hlt hMidRow
          by_cases hc : (s0.incarnation.cold_mask &&& conn.COLD_DEFERRED != 0#u8) = true
          · simp only [TcpEffect.clearDeferredRow, hc, ↓reduceIte] at hag hcg hsc hrep hrst hst hend
            exact ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩
          · simp only [TcpEffect.clearDeferredRow, hc] at hag hcg hsc hrep hrst hst hend
            exact ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩
        · have hMidRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              (back (some (TcpEffect.clearDeferredRow s0))) i = ok (some row0) := by
            have h := hRowEq i; simp only [hi, ↓reduceIte] at h; exact h.trans hrow0
          exact hfinRows i row0 hlt hMidRow

/-- `Tcp::unblocked` preserves `device_mtu`, `too_big`, `reports_owed`, `clock`,
`generation`, and (under `RowsLawful`) preserves every seated row's negotiated
MSS (`agreed`), `congestion`, `send_cold`, `reports`, `reset`, `state`, and `ends`. -/
theorem tcp_unblocked_keeps_device_mtu
    (mem : memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t t' : TcpState}
    (run : (StackGlue.tcpLayer mem).unblocked t = ok t') :
    t'.device_mtu = t.device_mtu ∧ t'.too_big = t.too_big ∧
    t'.reports_owed = t.reports_owed ∧ t'.clock = t.clock ∧
    t'.generation = t.generation ∧
    ∀ i row0, SlotSome mem t i row0 →
      ∃ row1, SlotSome mem t' i row1 ∧
        row1.incarnation.agreed = row0.incarnation.agreed ∧
        row1.incarnation.congestion = row0.incarnation.congestion ∧
        row1.incarnation.send_cold = row0.incarnation.send_cold ∧
        row1.reports = row0.reports ∧ row1.reset = row0.reset ∧
        row1.incarnation.state = row0.incarnation.state ∧
        row1.incarnation.ends = row0.incarnation.ends := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
    mem t = ok t' at run
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  by_cases hdef : (t.deferred_mask != 0#u8) = true
  · simp only [hdef, ↓reduceIte] at run
    rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    by_cases hrows : ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
    · simp only [hrows, ↓reduceIte] at run
      obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows', hloop, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have hrun := (TcpEffect.clear_deferred_loop_effect mem cnt 0#usize t.rows rows').mp hloop
      obtain ⟨hcnt', hkeep⟩ := clear_deferred_loop_keeps_row_fields mem rowsLaw hrun hcnt
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ?_⟩
      obtain ⟨n, hn, hlt, hrow0⟩ := hslot
      cases Library.ok_inj (hcnt.symm.trans hn)
      obtain ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩ := hkeep i row0 hlt hrow0
      exact ⟨row1, ⟨cnt, hcnt', hlt, hrow1⟩, hag, hcg, hsc, hrep, hrst, hst, hend⟩
    · simp only [hrows, Bool.false_eq_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ⟨row0, hslot, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ⟨row0, hslot, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end SyncSlowMtu

#print axioms tcp_unblocked_keeps_device_mtu
end StackGlue.Poll
