import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Top.Calls.WaitsBelow

/-! # A row put off after a `prepare` that has no segment was put off at this time

`Tcp::maybe_clear_deferred` clears what was put off earlier. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h : List LayerEv}

/-- `Tcp::waits_below` is true as soon as anything is put off. -/
theorem waits_of_mask (some_ : s.deferred_mask ≠ 0#u8) : Tcp.waits_below mem s = ok true := by
  rw [TcpEffect.Tcp.waits_below_eq]
  exact congrArg ok (bne_iff_ne.mpr some_)

/-- The row was put off at the time of the call, the log says so, and `Tcp::waits_below` is true. -/
theorem put_off_now (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) (queue : HostQueueInv mem laws s' l')
    {at_ : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s' at_ row) (open_ : row.state ≠ .Closed)
    (putOff : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) :
    s'.deferred_at.val = max s.clock.val (callTime now) ∧ Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred (max s.clock.val (callTime now)) (slotRecordId at_ row) ∈ l' := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have mask : s'.deferred_mask ≠ 0#u8 := fun zero =>
    queue.deferred_rows_sync ⟨at_, row, slot, open_, putOff⟩ (by rw [zero]; simp)
  obtain ⟨-, -, -, none_⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s' now none count
    counted rel.clock_inv.clock_lt_far (TcpLayerTopTimersProgress.prepare_none_inv mem laws.rows s s' now
      count counted rel.clock_inv.clock_lt_far run)
  obtain ⟨clock, at'⟩ := (none_ rfl).2.2.1 mask
  have time : s'.deferred_at.val = max s.clock.val (callTime now) := by rw [at', clock]
  exact ⟨time, waits_of_mask mask, time ▸ queue.deferred_row_logged at_ row slot open_ putOff⟩

end TcpLayerLetGo
