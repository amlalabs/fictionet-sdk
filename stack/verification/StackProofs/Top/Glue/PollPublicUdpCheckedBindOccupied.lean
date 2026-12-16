import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative
import UdpLayer.Effect.BindAt

/-! The checked bind on a table containing retiring sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Mem" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem bind_row_frame
    (rows : RowsLawful (udpRowsOf udp)) {before after : UdpState}
    {slot : Usize} {req : BindRequest} {answer : BindOutcome}
    (ran : UdpLayerSim.BindRowRun Mem before slot req answer after) :
    (udpRowsOf udp).count after.rows = (udpRowsOf udp).count before.rows ∧
      ∀ i, i ≠ slot → (udpRowsOf udp).row after.rows i = (udpRowsOf udp).row before.rows i := by
  cases ran with
  | missing read =>
    have same := rows.2.2.2 _ _ _ read
    exact ⟨by simp only [same], fun _ _ => by simp only [same]⟩
  | @wrote back sock bound checked _ read _ _ =>
    have written := rows.2.1 _ _ _ _ read checked
    refine ⟨written.1, fun i other => ?_⟩
    rw [written.2 i, ite_eq_right (fun same => (other same).elim)]

/-- Checked bind may update the selected row and ephemeral cursor. It keeps
physical capacity and every row other than the selected one. -/
theorem udp_bind_at_keeps_other_rows
    (rows : RowsLawful (udpRowsOf udp)) {before after : UdpState}
    {slot : Usize} {req : BindRequest} {answer : BindOutcome}
    (ran : Udp.bind_at Mem before slot req = ok (answer, after)) :
    (udpRowsOf udp).count after.rows = (udpRowsOf udp).count before.rows ∧
      ∀ i, i ≠ slot → (udpRowsOf udp).row after.rows i = (udpRowsOf udp).row before.rows i := by
  cases (UdpLayerSim.bind_at_effect Mem _ _ _ _ _).mp ran with
  | drawn _ _ _ _ _ _ write =>
    exact bind_row_frame rows (before := UdpLayerSim.drewPort before) write
  | named _ _ _ _ _ write => exact bind_row_frame rows write
  | _ => exact ⟨rfl, fun _ _ => rfl⟩

/-- Literal public bind keeps the occupied table at its actual return. Other
rows may already be retiring with data pending, and remain as they were. -/
theorem public_udp_checked_bind_occupied
    (rows : RowsLawful (udpRowsOf udp)) {before after : Socks} {capacity : Usize}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    PublicUdpCheckedBindRun udp before handle endpoint answer after ∧
      UdpSocketOccupiedTable udp after capacity ∧ after = { before with udp := after.udp } := by
  have native := udpSockets_checked_bind_of_run ran
  refine ⟨native, ?_⟩
  cases native with
  | invalidHandle _ _ | missingRow _ _ _ | occupiedRow _ _ _ _ _ => exact ⟨table, rfl⟩
  | checked slot _ _ next lookup _ _ layer =>
    obtain ⟨entries, selected, readEntries, _, _, selectedAt, named, _⟩ :=
      table.named_of_lookup minted lookup
    obtain ⟨count, otherRows⟩ := udp_bind_at_keeps_other_rows rows layer
    obtain ⟨oldEntries, oldRead, length, countOccupied, facts⟩ := table.backing
    have sameEntries := Library.ok_inj (oldRead.symm.trans readEntries)
    subst oldEntries
    refine ⟨⟨count.trans table.rowCount, entries, readEntries, length, countOccupied, ?_⟩, rfl⟩
    intro i entry inside at_
    have old := facts i entry inside at_
    cases entryState : entry.state with
    | Named => simpa only [entryState] using old
    | Leaving => simpa only [entryState] using old
    | Free =>
      have other : i ≠ slot := by
        intro same
        subst i
        have sameEntry := Option.some.inj (selectedAt.symm.trans at_)
        rw [← sameEntry, named] at entryState
        cases entryState
      rw [entryState] at old
      exact ⟨old.1, fun sock read => old.2 sock ((otherRows i other).symm.trans read)⟩

#print axioms udp_bind_at_keeps_other_rows
#print axioms public_udp_checked_bind_occupied

end StackGlue.Poll
