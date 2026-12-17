import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSyncTurn
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalExclusive
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryUnsent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem PublicUdpSyncDropOrdinal.live
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss : Sockets} {c₀ : Cfg} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {history : PublicSourceHistory}
    {ledger : List PublicUdpOrdinalEntry} {slot : Usize} {k id : Nat} {d : PublicSourceDrop}
    (drop : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger slot k d id) :
    ∃ entry, ledger[id]? = some entry ∧ entry.queued ≠ none := by
  obtain ⟨entry, _, _, _, _, read, _, _, _, kind⟩ := drop.accepted
  refine ⟨entry, read, fun retired => ?_⟩
  rcases kind with ⟨_, source, _⟩ | ⟨_, _, ordinary, _⟩
  · simp [PublicUdpOrdinalEntry.sourceEntry, retired] at source
  · simp [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.ordinaryEntry, retired] at ordinary

theorem PublicUdpSyncDropOrdinal.ne_retired
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss : Sockets} {c₀ : Cfg} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {history : PublicSourceHistory}
    {ledger : List PublicUdpOrdinalEntry} {slot : Usize} {k dropId owedId : Nat} {d : PublicSourceDrop}
    (drop : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger slot k d dropId)
    {entry : PublicUdpOrdinalEntry} (read : ledger[owedId]? = some entry) (retired : entry.queued = none) :
    owedId ≠ dropId := by
  intro sameId
  obtain ⟨other, atDrop, live⟩ := drop.live
  rw [sameId, atDrop] at read
  obtain rfl := Option.some.inj read
  exact live retired

/-- The source refusal already in the native slot is reported before any
newly removed datagram and its ordinal cannot own a new report. -/
theorem PublicSourceSynced.first_source_report_ne_all_drops
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) (exclusive : PublicUdpOrdinalExclusive ledger)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (addrs' : Addr)
      (uPre uSized uDrained uChecked : Udp UM U P Rows Addr) (tMtu : fictionet_layer_tcp.Tcp TM B G C O),
      ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        (.IpResult (some occ.slot) (.Refused why) :: pre.map (·.report)) (post.map (·.report)) ∧
      ∀ (run : RunWithConfig) (slot : Usize) (k dropId : Nat) (d : PublicSourceDrop),
        PublicUdpSyncDropOrdinal udp ss c₀ run tagged history ledger slot k d dropId → id ≠ dropId := by
  obtain ⟨id, entry, addrs', uPre, uSized, uDrained, uChecked, tMtu, read, report, _, native⟩ :=
    synced.first_source_ordinal_report initial aligned owed
  have retired := exclusive entry (List.mem_iff_getElem?.mpr ⟨id, read⟩) (by rw [report]; simp)
  exact ⟨id, entry, addrs', uPre, uSized, uDrained, uChecked, tMtu, read, report, native,
    fun _ _ _ _ _ drop => drop.ne_retired read retired⟩

/-- An ordinary refusal owed by literal native unsent is the first native
report, remains attached to its retired original ordinal, and cannot also
belong to any removal newly reported by this synchronization. -/
theorem PublicSourceSynced.first_ordinary_report_ne_all_drops
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend} {why : fictionet_interface_datagrams.SendRefusal}
    {id : Nat} {entry : PublicUdpOrdinalEntry}
    (owed : PublicUdpOrdinaryOwedOrdinal ss.udp.udp q ledger slot packet why id entry) :
    ∃ (addrs' : Addr) (uPre uSized uDrained uChecked : Udp UM U P Rows Addr)
      (tMtu : fictionet_layer_tcp.Tcp TM B G C O),
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        (.IpResult (some slot) (.Refused why) :: pre.map (·.report)) (post.map (·.report)) ∧
      ∀ (newSlot : Usize) (k dropId : Nat) (d : PublicSourceDrop),
        PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger newSlot k d dropId → id ≠ dropId := by
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, _, _, _, _, _, native, _⟩ := synced.stages
  have first : udpSlotReports ss.udp.udp = [.IpResult (some slot) (.Refused why)] := by
    unfold udpSlotReports
    rw [owed.pending]
    change [udpSlotReport ss.udp.udp why] = _
    unfold udpSlotReport
    rw [ite_eq_right owed.noUnfit, owed.reportRow]
  rw [first] at native
  exact ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, native,
    fun _ _ _ _ drop => drop.ne_retired owed.atId rfl⟩

#print axioms PublicUdpSyncDropOrdinal.live
#print axioms PublicUdpSyncDropOrdinal.ne_retired
#print axioms PublicSourceSynced.first_source_report_ne_all_drops
#print axioms PublicSourceSynced.first_ordinary_report_ne_all_drops

end StackGlue.Poll
