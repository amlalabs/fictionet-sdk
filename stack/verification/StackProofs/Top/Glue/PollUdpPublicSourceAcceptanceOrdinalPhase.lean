import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRecord

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.mapSource (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun
      | .source source => .source (f source)
      | ordinary => ordinary }

@[simp] theorem PublicUdpOrdinalEntry.mapSource_source (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) :
    (entry.mapSource f).sourceEntry = entry.sourceEntry.map f := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    rcases queued with _ | ⟨source | slot, pos, packet | slot, pos⟩ <;> rfl

@[simp] theorem PublicUdpOrdinalEntry.mapSource_ordinary (f : PublicSourceEntry → PublicSourceEntry)
    (entry : PublicUdpOrdinalEntry) :
    (entry.mapSource f).ordinaryEntry = entry.ordinaryEntry := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    rcases queued with _ | ⟨source | slot, pos, packet | slot, pos⟩ <;> rfl

theorem PublicUdpOrdinalAlignment.of_source_map {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (f : PublicSourceEntry → PublicSourceEntry)
    (sources : after.entries = history.entries.map f)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    PublicUdpOrdinalAlignment (ledger.map (PublicUdpOrdinalEntry.mapSource f)) after ordinary := by
  have filterSources : ∀ entries : List PublicUdpOrdinalEntry,
      (entries.map (PublicUdpOrdinalEntry.mapSource f)).filterMap PublicUdpOrdinalEntry.sourceEntry =
        (entries.filterMap PublicUdpOrdinalEntry.sourceEntry).map f := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons, List.filterMap_cons, PublicUdpOrdinalEntry.mapSource_source]
      cases entry.sourceEntry <;> simp [ih]
  refine ⟨by rw [filterSources, aligned.sources, sources], ?_, ?_, ?_⟩
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource_ordinary] using aligned.ordinary
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource, owed] using aligned.owed
  · simpa only [List.map_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource, sends] using aligned.sends

theorem PublicUdpOrdinalAlignment.source_frame {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (f : PublicSourceEntry → PublicSourceEntry)
    (keeps : ∀ entry, (f entry).occ = entry.occ ∧ (f entry).pos = entry.pos)
    (sources : after.entries = history.entries.map f)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    let next := ledger.map (PublicUdpOrdinalEntry.mapSource f)
    PublicUdpOrdinalAlignment next after ordinary ∧
    PublicUdpOrdinalSourceAlignment next (history.entries.map fun entry => (entry.occ, entry.pos))
      (history.refusal.map Prod.fst) ∧
    next.length = ledger.length ∧
    ∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.mapSource f) := by
  have samePositions : after.entries.map (fun entry => (entry.occ, entry.pos)) =
      history.entries.map (fun entry => (entry.occ, entry.pos)) := by
    rw [sources, List.map_map]
    exact List.map_congr_left fun entry _ => Prod.ext (keeps entry).1 (keeps entry).2
  have next := aligned.of_source_map f sources owed sends
  exact ⟨next, by simpa only [samePositions, owed] using next.source_positions, List.length_map _,
    fun id => List.getElem?_map⟩

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The exact native source check changes queued phases while preserving all
original acceptance indices, source FIFO ranks and the existing report owner. -/
theorem publicSource_check_keeps_ordinals {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {a : UdpEffect.AddressLists}
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (initial : history.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp :=
      { set.udp.udp with source4 := old4, source6 := old6, addresses := oldAddrs } } })
    (reads : UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive set.udp.udp a))))
    (run : Udp.check_sources (udpMemOf udp) set.udp.udp = ok u') :
    let cfg := udpCheckedLive set.udp.udp a
    let f := fun e : PublicSourceEntry => e.rechecked cfg.s4 cfg.s6 a
    let after := history.next [.refresh cfg] (publicSourceRechecks (cfgWithLive c₀ (some cfg)) 0 history.entries)
      (history.entries.map f) history.refusal history.lookups
    let next := ledger.map (PublicUdpOrdinalEntry.mapSource f)
    after.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := u' } } ∧
    PublicUdpOrdinalAlignment next after ordinary ∧
    PublicUdpOrdinalSourceAlignment next (history.entries.map fun entry => (entry.occ, entry.pos))
      (history.refusal.map Prod.fst) ∧
    next.length = ledger.length ∧
    ∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.mapSource f) := by
  dsimp
  refine ⟨publicSource_check_on_rows storage initial reads installedOk run,
    aligned.source_frame _ (fun entry => ⟨entry.rechecked_occ .., entry.rechecked_pos ..⟩) rfl rfl ?_⟩
  have noSends (c : Cfg) (entries : List PublicSourceEntry) : (publicSourceRechecks c 0 entries).sends = [] := by
    induction entries with
    | nil => rfl
    | cons entry rest ih => rcases entry with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih
  simp only [PublicSourceHistory.next, PublicUdpLog.sends_append, noSends, List.append_nil]

#print axioms PublicUdpOrdinalAlignment.source_frame
#print axioms publicSource_check_keeps_ordinals

end StackGlue.Poll
