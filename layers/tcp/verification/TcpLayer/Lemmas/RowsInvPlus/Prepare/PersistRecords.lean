import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.Timers.Waited

/-! # The records of a row whose persist timer moved -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- Before the SYN is acknowledged the persist timer may not move (`synced`). -/
theorem rowRecords_persist_moved (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (acked : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss)
    {now persist wake : U64} (later : row.now.val ≤ now.val)
    (synced : persist = row.timers.persist ∨ row.send.una > row.send.iss) :
    RowRecords deviceMtu (runsLaw laws)
      { row with now, incarnation.timers := { row.timers with persist, wake } } inc :=
  rowRecords_of_same_fields
    (hsynTimers := fun quiet syn => by
      rcases synced with same | past
      · rw [show persist = row.timers.persist from same]
        exact quiet syn
      · rw [acked syn] at past
        exact absurd past (lt_irrefl _))
    old rfl later rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun sent => (old.2.1.syn_sent sent).ack_far) (fun sent => (old.2.1.syn_sent sent).hold_clear)
    rfl rfl (fun owed => TcpLayerTopRowReads.finAckOwed_of_same owed rfl rfl rfl id) rfl rfl rfl
    (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp))
    (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
    (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl later)

/-- The records against the last log, for a row that starts its wait. -/
theorem lastRecords_waited {L : List (Inc Msg)} (old : LastRecords deviceMtu (runsLaw laws) row L)
    (acked : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) :
    LastRecords deviceMtu (runsLaw laws) (TcpEffect.waitedRow row) L := by
  rcases TcpEffect.waitTimers_cases row with same | ⟨-, past, -, moved⟩
  · rwa [TcpEffect.waitedRow, same]
  · rw [TcpEffect.waitedRow, moved]
    exact old.of_kept fun _ _ records => rowRecords_persist_moved records acked le_rfl (.inr past)

end TcpLayerTopRowsInvPlusPrepare
