import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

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


private def sourceAfterHead (slot : Usize) (entry : PublicSourceEntry) : Option PublicSourceEntry :=
  if entry.slot = slot ∧ entry.pos = 0 then none
  else some (entry.onRow slot fun e => e.at_ (e.pos - 1))

def PublicUdpOrdinalEntry.sourceHeadLeft (slot : Usize) (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.bind fun
      | .source source => (sourceAfterHead slot source.settled).map .source
      | .ordinary i pos packet => some (.ordinary i (if i = slot then pos - 1 else pos) packet)
      | .bootstrap i pos => some (.bootstrap i (if i = slot then pos - 1 else pos)) }

theorem PublicUdpOrdinalAlignment.source_head_left
    {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary) (slot : Usize)
    (sources : after.entries = publicSourceLeft (history.entries.map (·.settled)) slot)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    let next := ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)
    PublicUdpOrdinalAlignment next after ordinary ∧
    next.length = ledger.length ∧
    ∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.sourceHeadLeft slot) := by
  have sourceStep (entry : PublicUdpOrdinalEntry) :
      (entry.sourceHeadLeft slot).sourceEntry = entry.sourceEntry.bind (sourceAfterHead slot ·.settled) := by
    cases entry with
    | mk accepted acceptedPos queued owed =>
      cases queued with
      | none => rfl
      | some queue =>
        cases queue with
        | ordinary | bootstrap => rfl
        | source tracked =>
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, PublicUdpOrdinalEntry.sourceEntry, Option.bind_some,
            PublicUdpOrdinalPosition.sourceEntry]
          cases sourceAfterHead slot tracked.settled <;> rfl
  have ordinaryStep (entry : PublicUdpOrdinalEntry) :
      (entry.sourceHeadLeft slot).ordinaryEntry = entry.ordinaryEntry := by
    cases entry with
    | mk accepted acceptedPos queued owed =>
      cases queued with
      | none => rfl
      | some queue =>
        cases queue with
        | ordinary | bootstrap => rfl
        | source tracked =>
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, PublicUdpOrdinalEntry.ordinaryEntry, Option.bind_some,
            PublicUdpOrdinalPosition.ordinaryEntry]
          cases sourceAfterHead slot tracked.settled <;> rfl
  have afterSources : ∀ entries : List PublicSourceEntry,
      publicSourceLeft entries slot = entries.filterMap (sourceAfterHead slot) := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      by_cases removed : entry.slot = slot ∧ entry.pos = 0
      · simp only [publicSourceLeft, List.filter_cons, removed, List.filterMap_cons, sourceAfterHead]
        exact ih
      · simp only [publicSourceLeft, List.filter_cons, removed, decide_false, Bool.not_false, ↓reduceIte,
          List.filterMap_cons, sourceAfterHead, List.map_cons]
        exact congrArg (List.cons _) ih
  refine ⟨⟨?_, ?_, ?_, ?_⟩, List.length_map _, fun _ => List.getElem?_map⟩
  · simp only [List.filterMap_map, Function.comp_def, sourceStep, ← List.filterMap_filterMap]
    rw [aligned.sources, sources, afterSources, List.filterMap_map]
    rfl
  · simpa only [List.filterMap_map, Function.comp_def, ordinaryStep] using aligned.ordinary
  · simpa only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.sourceHeadLeft, owed] using aligned.owed
  · simpa only [List.map_map, Function.comp_def, PublicUdpOrdinalEntry.sourceHeadLeft, sends] using aligned.sends


theorem PublicUdpOrdinalEntry.named_head_left {entry : PublicUdpOrdinalEntry} {t : ExplicitUdpTracked}
    (source : entry.sourceEntry = some (.named t)) (head : t.pos = 0) :
    entry.sourceHeadLeft t.occ.slot = { entry with queued := none } := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => cases source
    | some queue =>
      cases queue with
      | ordinary | bootstrap => cases source
      | source tracked =>
        have named : tracked = .named t := Option.some.inj source
        subst tracked
        simp [PublicUdpOrdinalEntry.sourceHeadLeft, sourceAfterHead, PublicSourceEntry.settled, PublicSourceEntry.slot,
          PublicSourceEntry.occ, PublicSourceOccurrence.slot, PublicSourceEntry.pos, head]

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The literal native emission writes the tracked head's application bytes
under the validated named source and retires that one original acceptance ID. -/
theorem publicSource_emit_named_retires_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u₀ s1 u' : UdpState} {t : ExplicitUdpTracked}
    {now tick : U64} {header : fictionet_core.layer.Header Rd} {out wire : Slice U8}
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (initial : history.OnRows udp c₀ facts₀ n set) (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (chosen : set.udp.udp.chosen = t.occ.slot)
    (prepared : UdpPreparedHead (udpMemOf udp) n u₀ s1 set.udp.udp tick header)
    (asked : ExplicitUdpHeader t.occ header) (size : out.length = header.len.val)
    (run : udpEmit (udpMemOf udp) set.udp.udp now out = ok (u', wire)) :
    (∃ addrs : Udp.IpAddrs, SameIp t.occ.source t.occ.remote addrs ∧ UdpHeadEmitted (udpMemOf udp) set.udp.udp u'
      ⟨t.occ.srcPort.val, t.occ.dstPort.val, octs t.occ.payload⟩ addrs wire) ∧
      (history.next [] [.source (.named (.emit t.occ wire.val))]
        (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) history.refusal
        (history.lookups.set t.occ.slot .none)).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.sourceEntry = some (.named t) ∧
        (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source : PublicSourceEntry), ledger[j]? = some other → other.sourceEntry = some source →
          source.slot = t.occ.slot → source.pos = 0 → id = j) ∧
        let after := history.next [] [.source (.named (.emit t.occ wire.val))]
          (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) history.refusal
          (history.lookups.set t.occ.slot .none)
        let next := ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot)
        PublicUdpOrdinalAlignment next after ordinary ∧
        next[id]? = some { entry with queued := none } ∧
        next.length = ledger.length ∧
        ∀ j : Nat, next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot) := by
  obtain ⟨emitted, live⟩ := publicSource_emit_named_on_rows storage initial queued head chosen prepared asked size run
  obtain ⟨_, _, _, st⟩ := initial
  obtain ⟨id, entry, atId, source, unique⟩ := aligned.queued_source_id st.body.ordered queued
  have ⟨alignedAfter, length, all⟩ := aligned.source_head_left
    (after := history.next [] [.source (.named (.emit t.occ wire.val))]
      (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) history.refusal
      (history.lookups.set t.occ.slot .none)) t.occ.slot rfl rfl
    (by simp [PublicSourceHistory.next]; rfl)
  refine ⟨emitted, live, id, entry, atId, source, ?_, alignedAfter, ?_, length, all⟩
  · exact fun j other tracked read source' i pos => unique j other tracked read source' i (pos.trans head.symm)
  · simp only [all, atId, Option.map_some, PublicUdpOrdinalEntry.named_head_left source head]

#print axioms PublicUdpOrdinalAlignment.queued_source_id
#print axioms publicSource_emit_named_retires_ordinal
#print axioms PublicUdpOrdinalAlignment.source_head_left

end StackGlue.Poll
