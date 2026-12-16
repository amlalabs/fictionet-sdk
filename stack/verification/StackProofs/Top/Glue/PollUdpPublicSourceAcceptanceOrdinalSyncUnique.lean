import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSyncInitialReport

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The original ledger ID of a single actual removed queue position is unique. -/
theorem PublicSourceSynced.drop_ordinal_functional
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k a b : Nat} {d : PublicSourceDrop}
    (dropped : (publicSourceDropsAt (pre ++ post) slot)[k]? = some d)
    (left : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger slot k d a)
    (right : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger slot k d b) :
    a = b := by
  obtain ⟨ea, _, _, _, _, idA, rowA, viewA, _, leftClass⟩ := left.accepted
  obtain ⟨eb, _, _, _, _, idB, rowB, viewB, _, rightClass⟩ := right.accepted
  rcases leftClass with ⟨srcA, srcReadA, kindA, slotA, rankA, _⟩ | ⟨_, plainA, packetA, _, _, countA⟩
  · rcases rightClass with ⟨srcB, srcReadB, _, slotB, rankB, _⟩ | ⟨_, plainB, _⟩
    · exact aligned.queued_source_id_unique state.body.ordered idA idB srcReadA srcReadB
        (slotA.trans slotB.symm) (rankA.trans rankB.symm)
    · cases kindA.symm.trans plainB
  · rcases rightClass with ⟨_, _, kindB, _⟩ | ⟨_, _, packetB, _, _, countB⟩
    · cases kindB.symm.trans plainA
    · obtain rfl := Option.some.inj (Library.ok_inj (rowA.symm.trans rowB))
      obtain ⟨rfl, rfl, rfl⟩ := view_det viewA viewB
      have member : d ∈ pre ++ post := (List.mem_filter.mp (List.mem_of_getElem? dropped)).1
      have atSlot := (synced.drop_original_position dropped).1
      obtain ⟨inside, _⟩ := synced.original_drop_row member
      rw [atSlot] at inside
      obtain ⟨_, _, _, _, id, _, _, _, _, _, _, unique⟩ :=
        synced.ordinary_drop_ordinal state aligned inside rowA viewA dropped plainA
      have sameA : id = a := unique a ea idA (by simp [packetA]) countA
      have sameB : id = b := unique b eb idB (by simp [packetB]) countB
      exact sameA.symm.trans sameB

/-- A literal chronological removal in the actual native pull trace has one
and only one original acceptance ID in its reached ledger. -/
theorem PublicSourceSynced.sync_report_turn_ordinal_unique
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {turn : Nat} {d : PublicSourceDrop} (atTurn : (pre ++ post)[turn]? = some d) :
    ∃! id, PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger d.slot
      (publicSourceDropRowRank (pre ++ post) d.slot turn) d id := by
  have atRow := publicSourceDropsAt_of_turn atTurn
  obtain ⟨id, selected⟩ := synced.drop_ordinal state aligned atRow
  exact ⟨id, selected, fun _ other => synced.drop_ordinal_functional state aligned atRow other selected⟩

#print axioms PublicSourceSynced.drop_ordinal_functional
#print axioms PublicSourceSynced.sync_report_turn_ordinal_unique

end StackGlue.Poll
