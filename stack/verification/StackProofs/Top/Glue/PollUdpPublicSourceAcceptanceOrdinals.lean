import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistorySendStep

open Aeneas Aeneas.Std fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The source and ordinary projections of a real UDP acceptance. The
ordinary case retains its native position even though 157's source tracker
keeps it in the ordinary queue instead. -/
inductive PublicUdpOrdinalPosition where
  | source (entry : PublicSourceEntry)
  | ordinary (slot : Usize) (pos : Nat) (packet : Udp.Host.PendingSend)
  | bootstrap (slot : Usize) (pos : Nat)

def PublicUdpOrdinalPosition.sourceEntry : PublicUdpOrdinalPosition → Option PublicSourceEntry
  | .source entry => some entry
  | .ordinary .. | .bootstrap .. => none

def PublicUdpOrdinalPosition.ordinaryEntry : PublicUdpOrdinalPosition → Option (Usize × Udp.Host.PendingSend)
  | .ordinary slot _ packet => some (slot, packet)
  | .source .. | .bootstrap .. => none

def PublicUdpOrdinalPosition.slot : PublicUdpOrdinalPosition → Usize
  | .source entry => entry.slot
  | .ordinary i .. | .bootstrap i _ => i

def PublicUdpOrdinalPosition.fifo : PublicUdpOrdinalPosition → Nat
  | .source entry => entry.pos
  | .ordinary _ pos _ | .bootstrap _ pos => pos

/-- A reached acceptance has a permanent ledger position. Its literal
submitted datagram and original FIFO index are kept independently of its
current queue position and RFC source check. -/
structure PublicUdpOrdinalEntry where
  accepted : PublicUdpSend
  acceptedPos : Nat
  queued : Option PublicUdpOrdinalPosition
  reportOwed : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)

def PublicUdpOrdinalEntry.sourceEntry (entry : PublicUdpOrdinalEntry) : Option PublicSourceEntry :=
  entry.queued.bind PublicUdpOrdinalPosition.sourceEntry

def PublicUdpOrdinalEntry.ordinaryEntry (entry : PublicUdpOrdinalEntry) : Option (Usize × Udp.Host.PendingSend) :=
  entry.queued.bind PublicUdpOrdinalPosition.ordinaryEntry

/-- Positional ordinal alignment, with the separately kept ordinary queue and
the single native source report slot. The chronological accepted-send log
makes ledger IDs independent of equality of repeated packet values. -/
structure PublicUdpOrdinalAlignment (ledger : List PublicUdpOrdinalEntry) (history : PublicSourceHistory)
    (ordinary : List (Usize × Udp.Host.PendingSend)) : Prop where
  sources : ledger.filterMap PublicUdpOrdinalEntry.sourceEntry = history.entries
  ordinary : ledger.filterMap PublicUdpOrdinalEntry.ordinaryEntry = ordinary
  owed : ledger.filterMap PublicUdpOrdinalEntry.reportOwed = history.refusal.toList
  sends : ledger.map (·.accepted) = history.log.sends

/-- This is the check/phase-independent projection needed by 170's fixed
ledger carrier. A change of native phase can leave both fields identical. -/
def PublicUdpOrdinalSourceAlignment (ledger : List PublicUdpOrdinalEntry)
    (queued : List (PublicSourceOccurrence × Nat)) (owed : Option PublicSourceOccurrence) : Prop :=
  (ledger.filterMap PublicUdpOrdinalEntry.sourceEntry).map (fun e => (e.occ, e.pos)) = queued ∧
  (ledger.filterMap PublicUdpOrdinalEntry.reportOwed).map Prod.fst = owed.toList

theorem PublicUdpOrdinalAlignment.source_positions
    {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary) :
    PublicUdpOrdinalSourceAlignment ledger (history.entries.map fun e => (e.occ, e.pos))
      (history.refusal.map Prod.fst) := by
  refine ⟨congrArg (List.map _) aligned.sources, ?_⟩
  rw [aligned.owed]
  cases history.refusal <;> rfl

def publicUdpOrdinalBirth (send : PublicUdpSend) (pos : Nat) (queue : PublicUdpOrdinalPosition) :
    PublicUdpOrdinalEntry :=
  ⟨send, pos, some queue, none⟩

private theorem append_ordinal_birth {ledger : List PublicUdpOrdinalEntry} {before after : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)} (aligned : PublicUdpOrdinalAlignment ledger before ordinary)
    (s : PublicUdpSend) (pos : Nat) (queue : PublicUdpOrdinalPosition)
    (sources : after.entries = before.entries ++ queue.sourceEntry.toList)
    (refusal : after.refusal = before.refusal)
    (sent : after.log.sends = before.log.sends ++ [s]) :
    PublicUdpOrdinalAlignment (ledger ++ [publicUdpOrdinalBirth s pos queue]) after (ordinary ++ queue.ordinaryEntry.toList) := by
  constructor
  · rw [List.filterMap_append, aligned.sources, sources]
    cases h : queue.sourceEntry <;> simp [publicUdpOrdinalBirth, PublicUdpOrdinalEntry.sourceEntry, h]
  · rw [List.filterMap_append, aligned.ordinary]
    cases h : queue.ordinaryEntry <;> simp [publicUdpOrdinalBirth, PublicUdpOrdinalEntry.ordinaryEntry, h]
  · simp [List.filterMap_append, publicUdpOrdinalBirth, aligned.owed, refusal]
  · simp [publicUdpOrdinalBirth, aligned.sends, sent]

/-- Append exactly one original acceptance ID for the actual typed branch.
Only a native source entry extends the source tracker. A Held wildcard
emits the real Held birth and a named datagram keeps its literal check. -/
theorem PublicSendStep.ordinal_birth
    {facts₀ : Udp.Host.Facts} {base live : Cfg} {len : Usize}
    {before after : PublicSourceHistory} {send : PublicUdpSend} {pos : Nat}
    (accepted : PublicSendStep facts₀ base live len before send pos after)
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger before ordinary) :
    ∃ (queue : PublicUdpOrdinalPosition) (event : Option PublicSourceEvent),
      let born := publicUdpOrdinalBirth send pos queue
      let next := ledger ++ [born]
      queue.slot = send.slot ∧ queue.fifo = pos ∧
      after.log.sends = before.log.sends ++ [send] ∧
      after.log.sources = before.log.sources ++ event.toList ∧
      PublicUdpOrdinalAlignment next after (ordinary ++ queue.ordinaryEntry.toList) ∧
      next[ledger.length]? = some born ∧
      (∀ id, id < ledger.length → next[id]? = ledger[id]?) := by
  have liftBirth : ∀ (queue : PublicUdpOrdinalPosition) (event : Option PublicSourceEvent),
      queue.slot = send.slot → queue.fifo = pos →
      after.entries = before.entries ++ queue.sourceEntry.toList →
      after.refusal = before.refusal →
      after.log.sends = before.log.sends ++ [send] →
      after.log.sources = before.log.sources ++ event.toList →
      ∃ (queue : PublicUdpOrdinalPosition) (event : Option PublicSourceEvent),
        let born := publicUdpOrdinalBirth send pos queue
        let next := ledger ++ [born]
        queue.slot = send.slot ∧ queue.fifo = pos ∧
        after.log.sends = before.log.sends ++ [send] ∧
        after.log.sources = before.log.sources ++ event.toList ∧
        PublicUdpOrdinalAlignment next after (ordinary ++ queue.ordinaryEntry.toList) ∧
        next[ledger.length]? = some born ∧
        (∀ id, id < ledger.length → next[id]? = ledger[id]?) := by
    intro queue event slot fifo queueFrame refusal sends sources
    exact ⟨queue, event, slot, fifo, sends, sources, append_ordinal_birth aligned send pos queue queueFrame refusal sends,
      by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
      fun _ inside => List.getElem?_append_left inside⟩
  cases accepted with
  | ordinary q _ _ _ _ _ =>
      apply liftBirth (.ordinary send.slot pos send.packet) none rfl rfl (by simp [PublicUdpOrdinalPosition.sourceEntry,
        PublicSourceHistory.next]) rfl
      · simp [PublicSourceHistory.next, PublicUdpLog.sends, List.filterMap_append, List.filterMap_map]
      · simp [PublicSourceHistory.next, PublicUdpLog.sources, List.filterMap_append, List.filterMap_map]
  | wildcard occ exactSend _ =>
      apply liftBirth (.source (.wildcard ⟨occ, pos, .unchecked⟩)) (some (.wildcard (.enqueueUnchecked occ pos)))
        exactSend.1 rfl rfl rfl
      · simp [PublicSourceHistory.next, PublicUdpLog.sends, List.filterMap_append]
      · simp [PublicSourceHistory.next, PublicUdpLog.sources, List.filterMap_append]
  | wildcardHeld occ exactSend _ held =>
      apply liftBirth (.source (.wildcard ⟨occ, pos, .syncedHeld⟩))
        (some (.enqueueHeld occ pos (coldWildcardResolvedAddr occ.family live.s4 live.s6)))
        exactSend.1 rfl rfl rfl
      · simp [PublicSourceHistory.next, PublicUdpLog.sends, List.filterMap_append]
      · simp [PublicSourceHistory.next, PublicUdpLog.sources, List.filterMap_append]
  | named occ exactSend _ =>
      apply liftBirth (.source (.named ⟨occ, pos, send.check⟩))
        (some (.named (.enqueue occ pos send.check))) exactSend.1 rfl rfl rfl
      · simp [PublicSourceHistory.next, PublicUdpLog.sends, List.filterMap_append]
      · simp [PublicSourceHistory.next, PublicUdpLog.sources, List.filterMap_append]

#print axioms PublicUdpOrdinalAlignment.source_positions
#print axioms PublicSendStep.ordinal_birth

end StackGlue.Poll
