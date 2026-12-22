import TcpLayer.Top.Join.InPlace.Names
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import CoreProofs.Lemmas.RowsAgree

/-! # The TCP relation over tables that read the same

A native write back of a row table may give another table with the same count and the same
rows. The relation of the TCP host reads the rows alone, so it holds of either. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M Bf Rn Rw Ow : Type}

/-- Replacing a TCP host's row table with an observationally equivalent table
(`RowsAgree`) preserves `TcpTopInvPlus` without changing the RFC log or history. -/
theorem tcpTopInvPlus_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {h : List TcpLayerTopInv.LayerEv}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with rows := rows' } l h := by
  let s' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow := { s with rows := rows' }
  have hslot : ∀ i r, TcpLayerTopInv.SlotSome mem s' i r ↔ TcpLayerTopInv.SlotSome mem s i r :=
    TcpLayerTopRowsInvPlusHost.slotSome_iff_of_rows (s := s) (s' := s') hAgree.count hAgree.row
  have hClock : TcpLayerTopInv.ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l :=
    { key_eq := H.clock_inv.key_eq
      non_decreasing := H.clock_inv.non_decreasing
      clock_eq := H.clock_inv.clock_eq
      host_time_le := H.clock_inv.host_time_le
      owed_cap_pos := H.clock_inv.owed_cap_pos
      owed_cap_ok := H.clock_inv.owed_cap_ok
      owed_len_le := H.clock_inv.owed_len_le
      owed_start_lt := H.clock_inv.owed_start_lt
      turn_bound := fun n hcnt hpos => H.clock_inv.turn_bound n (hAgree.count.symm.trans hcnt) hpos
      deferred_clock := H.clock_inv.deferred_clock
      row_now_le := fun i row hs => H.clock_inv.row_now_le i row ((hslot i row).mp hs)
      row_ecn_hold_clock := fun i row hs =>
        H.clock_inv.row_ecn_hold_clock i row ((hslot i row).mp hs)
      row_fresh_isn := fun i row hs => H.clock_inv.row_fresh_isn i row ((hslot i row).mp hs)
      clock_lt_far := H.clock_inv.clock_lt_far
      cookie_key_sync := H.clock_inv.cookie_key_sync
      cookie_ack_mtu_zero := H.clock_inv.cookie_ack_mtu_zero
      device_mtu_eq := H.clock_inv.device_mtu_eq
      device_mtu_range := H.clock_inv.device_mtu_range }
  have hQueue : TcpLayerTopInv.HostQueueInv mem laws s' l := by
    obtain ⟨ost, host1, host2, host3, host4, host5, host6⟩ := H.host_queue.owed_match
    obtain ⟨prs, hprs1, hprs2, hprs3, hprs4⟩ := H.host_queue.pending_reports_match
    refine
      { owed_match := ⟨ost, host1, host2, host3, host4, ?_, ?_⟩
        deferred_rows_sync := fun ⟨i, row, hs, hst, hcm⟩ =>
          H.host_queue.deferred_rows_sync ⟨i, row, (hslot i row).mp hs, hst, hcm⟩
        deferred_row_logged := fun i row hs hst hcm =>
          H.host_queue.deferred_row_logged i row ((hslot i row).mp hs) hst hcm
        deferred_tw_live := fun i row hs hst hcm =>
          H.host_queue.deferred_tw_live i row ((hslot i row).mp hs) hst hcm
        deferred_owed_imp := H.host_queue.deferred_owed_imp
        deferred_mask_bits := H.host_queue.deferred_mask_bits
        deferred_at_far := H.host_queue.deferred_at_far
        reports_owed_sound := fun hf i row hs =>
          H.host_queue.reports_owed_sound hf i row ((hslot i row).mp hs)
        advice_owed_sound := fun hf i row hs =>
          H.host_queue.advice_owed_sound hf i row ((hslot i row).mp hs)
        pending_reports_match := ⟨prs, hprs1, hprs2,
          fun i row hs => hprs3 i row ((hslot i row).mp hs),
          fun nm r => (hprs4 nm r).trans
            ⟨fun ⟨i, row, hs, hid, hmem⟩ => ⟨i, row, (hslot i row).mpr hs, hid, hmem⟩,
             fun ⟨i, row, hs, hid, hmem⟩ => ⟨i, row, (hslot i row).mp hs, hid, hmem⟩⟩⟩ }
    · intro nm entry hmem
      obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hid, hr, hm⟩ :=
        host5 nm entry hmem
      exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslot i row).mpr hs, hid, hr, hm⟩
    · intro i row ends seqNo tos hop ts_p ts_v ts_e hs hr
      exact host6 i row ends seqNo tos hop ts_p ts_v ts_e ((hslot i row).mp hs) hr
  obtain ⟨cs, hw⟩ := H.witness
  have hw' := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s := s) (s' := s') hw hAgree.count hslot rfl (Nat.le_refl _) (fun _ _ hm => hm) id rfl
  exact ⟨H.kept, hClock, hQueue, ⟨cs, hw'⟩, H.no_wire_close, H.no_rtt_cleared, H.open_first⟩

/-- Row-agreement transfer of `OpenResolutionRelOf`. -/
theorem openResolutionRel_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {h : List TcpLayerTopInv.LayerEv}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    {settled : Nat → Nat → Prop}
    (H : TcpLayerTopJoin.OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s l h) :
    TcpLayerTopJoin.OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled
      { s with rows := rows' } l h := by
  obtain ⟨base, names, waits, trace, agrees, accounted⟩ := H
  have hslot := TcpLayerTopRowsInvPlusHost.slotSome_iff_of_rows
    (s := s) (s' := { s with rows := rows' }) hAgree.count hAgree.row
  refine ⟨tcpTopInvPlus_of_rowsAgree hAgree base, names.of_same_log
    ⟨fun i row slot => ⟨row, (hslot i row).mp slot, rfl, rfl, id⟩,
      fun i row slot => ⟨row, (hslot i row).mpr slot, rfl, rfl⟩⟩,
    waits, trace, agrees, ?_⟩
  intro i row hs hnz
  exact accounted i row ((hslot i row).mp hs) hnz

/-- Row-agreement transfer of `OpenResolutionRelWithSettle`. -/
theorem openResolutionRelWithSettle_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {log : List TcpLayerTopJoin.TcpSettleEv}
    {h : List TcpLayerTopJoin.LayerEvSettle}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    (H : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := rows' } log h := by
  obtain ⟨hk, hBase, baseRel⟩ := H
  exact ⟨hk, hBase, openResolutionRel_of_rowsAgree hAgree baseRel⟩

#print axioms openResolutionRelWithSettle_of_rowsAgree

end StackGlue.Poll
