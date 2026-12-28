import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicUdpOrdinalEntry.queued_source {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (read : entry.sourceEntry = some e) : entry.queued = some (.source e) := by
  obtain ⟨place, queued, is⟩ := Option.bind_eq_some_iff.mp read
  cases place with
  | source => obtain rfl := Option.some.inj is; exact queued
  | _ => cases is

/-- A native source entry at a given slot and FIFO rank identifies at most one
accepted ID, even when every submitted endpoint and byte is repeated. -/
theorem PublicUdpOrdinalAlignment.queued_source_id_unique
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    {i j : Nat} {a b : PublicUdpOrdinalEntry} {sourceA sourceB : PublicSourceEntry}
    (readA : ledger[i]? = some a) (readB : ledger[j]? = some b)
    (queuedA : a.sourceEntry = some sourceA) (queuedB : b.sourceEntry = some sourceB)
    (slot : sourceA.slot = sourceB.slot) (pos : sourceA.pos = sourceB.pos) : i = j := by
  rw [← aligned.sources, List.pairwise_filterMap] at ordered
  obtain ⟨hi, eqA⟩ := List.getElem?_eq_some_iff.mp readA
  obtain ⟨hj, eqB⟩ := List.getElem?_eq_some_iff.mp readB
  rcases lt_trichotomy i j with earlier | coincides | later
  · have rank := List.pairwise_iff_getElem.mp ordered i j hi hj earlier
    rw [eqA, eqB] at rank
    exact (Nat.lt_irrefl _ (pos ▸ rank sourceA queuedA sourceB queuedB slot)).elim
  · exact coincides
  · have rank := List.pairwise_iff_getElem.mp ordered j i hj hi later
    rw [eqB, eqA] at rank
    exact (Nat.lt_irrefl _ (pos ▸ rank sourceB queuedB sourceA queuedA slot.symm)).elim

theorem PublicUdpOrdinalAlignment.queued_source_id
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    {source : PublicSourceEntry} (present : source ∈ history.entries) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.sourceEntry = some source ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source' : PublicSourceEntry), ledger[j]? = some other → other.sourceEntry = some source' →
        source'.slot = source.slot → source'.pos = source.pos → id = j := by
  rw [← aligned.sources, List.mem_filterMap] at present
  obtain ⟨entry, inLedger, sourceEq⟩ := present
  obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp inLedger
  exact ⟨id, entry, read, sourceEq, fun _ _ _ read' queued' slot pos =>
    aligned.queued_source_id_unique ordered read read' sourceEq queued' slot.symm pos.symm⟩

/-- What waits on row `slot` behind index `k` moves up one place. -/
def PublicUdpOrdinalPosition.closeUp (slot : Usize) (k : Nat) : PublicUdpOrdinalPosition → PublicUdpOrdinalPosition
  | .source e => .source (e.onRow slot fun e => e.at_ (indexLeft k e.pos))
  | .ordinary i pos packet => .ordinary i (if i = slot then indexLeft k pos else pos) packet

def PublicUdpOrdinalEntry.closeUp (slot : Usize) (k : Nat) (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map (·.closeUp slot k) }

theorem PublicUdpOrdinalEntry.closeUp_source (slot : Usize) (k : Nat) (entry : PublicUdpOrdinalEntry) :
    (entry.closeUp slot k).sourceEntry = entry.sourceEntry.map (.onRow slot fun e => e.at_ (indexLeft k e.pos)) := by
  obtain ⟨_, _, _ | _ | _, _⟩ := entry <;> rfl

theorem PublicUdpOrdinalEntry.closeUp_ordinary (slot : Usize) (k : Nat) (entry : PublicUdpOrdinalEntry) :
    (entry.closeUp slot k).ordinaryEntry = entry.ordinaryEntry := by
  obtain ⟨_, _, _ | _ | _, _⟩ := entry <;> rfl

/-- The ledger once the number `id`, whose entry is `entry`, left index `k` of row `slot`. -/
def publicUdpLedgerLeft (ledger : List PublicUdpOrdinalEntry) (slot : Usize) (k id : Nat) (entry : PublicUdpOrdinalEntry) :
    List PublicUdpOrdinalEntry :=
  (ledger.map (·.closeUp slot k)).set id { entry with queued := none }

theorem publicUdpLedgerLeft_split (before behind : List PublicUdpOrdinalEntry) (entry : PublicUdpOrdinalEntry)
    (slot : Usize) (k : Nat) :
    publicUdpLedgerLeft (before ++ entry :: behind) slot k before.length entry =
      before.map (·.closeUp slot k) ++ { entry with queued := none } :: behind.map (·.closeUp slot k) := by
  unfold publicUdpLedgerLeft
  rw [List.map_append, List.map_cons, List.set_append_right _ _ (by simp), List.length_map, Nat.sub_self]
  rfl

theorem publicUdpLedger_split_at {ledger : List PublicUdpOrdinalEntry} {id : Nat} {entry : PublicUdpOrdinalEntry}
    (at_ : ledger[id]? = some entry) : ∃ before behind, ledger = before ++ entry :: behind ∧ before.length = id := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  exact ⟨ledger.take id, ledger.drop (id + 1), by rw [← List.drop_eq_getElem_cons, List.take_append_drop],
    List.length_take_of_le inside.le⟩

/-- What the history reads of the ledger after `entry` left. -/
theorem PublicUdpOrdinalAlignment.left {before behind : List PublicUdpOrdinalEntry} {entry : PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary ordinary' : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment (before ++ entry :: behind) history ordinary) (slot : Usize) (k : Nat)
    (sources : after.entries = ((before ++ behind).filterMap (·.sourceEntry)).map
      (.onRow slot fun e => e.at_ (indexLeft k e.pos)))
    (queue : ordinary' = (before ++ behind).filterMap (·.ordinaryEntry))
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    PublicUdpOrdinalAlignment (publicUdpLedgerLeft (before ++ entry :: behind) slot k before.length entry) after
      ordinary' := by
  rw [publicUdpLedgerLeft_split]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sources, List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_map, List.filterMap_map,
      ← List.filterMap_append, List.map_filterMap]
    exact List.filterMap_congr fun e _ => e.closeUp_source slot k
  · rw [queue, List.filterMap_append, List.filterMap_cons_none rfl, List.filterMap_map, List.filterMap_map,
      ← List.filterMap_append]
    exact List.filterMap_congr fun e _ => e.closeUp_ordinary slot k
  · rw [owed, ← aligned.owed, List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_cons,
      List.filterMap_map, List.filterMap_map]
    rfl
  · rw [sends, ← aligned.sends, List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map]
    rfl

#print axioms PublicUdpOrdinalAlignment.queued_source_id
#print axioms PublicUdpOrdinalAlignment.left

end StackGlue.Poll
