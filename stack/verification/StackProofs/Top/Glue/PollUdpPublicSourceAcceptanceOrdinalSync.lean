import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The slow sync keeps the datagram of every acceptance number at its row and index, with its
source checked again at the new settings. The report owed stays with its number, and the ledger
agrees with the history the sync left. -/
theorem PublicSourceSyncedTo.source_ordinal_kept
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history final : PublicSourceHistory} (synced : PublicSourceSyncedTo tcp udp c₀ facts₀ n s history ss final ss')
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {id : Nat} {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (atId : ledger[id]? = some entry) (tracked : entry.sourceEntry = some e) :
    let live := udpSyncLive s.stack
    let check := fun e : PublicSourceEntry => e.rechecked live.s4 live.s6 live.addrs
    let next := ledger.map (PublicUdpOrdinalEntry.mapSource check)
    (check e).occ = e.occ ∧ (check e).slot = e.slot ∧ (check e).pos = e.pos ∧
    next[id]? = some (entry.mapSource check) ∧ (entry.mapSource check).sourceEntry = some (check e) ∧
    next.map (·.reportOwed) = ledger.map (·.reportOwed) ∧
    PublicUdpOrdinalAlignment next final tagged := by
  obtain ⟨_, rfl⟩ := synced
  refine ⟨e.rechecked_occ .., e.rechecked_slot .., e.rechecked_pos .., ?_, ?_, ?_, aligned.of_source_map _ rfl rfl ?_⟩
  · rw [List.getElem?_map, atId]; rfl
  · rw [PublicUdpOrdinalEntry.mapSource_source, tracked]; rfl
  · rw [List.map_map]; rfl
  · simp only [PublicSourceHistory.next, PublicUdpLog.sends_append, publicSourceSyncRechecks_sends, List.append_nil]

#print axioms PublicSourceSyncedTo.source_ordinal_kept

end StackGlue.Poll
