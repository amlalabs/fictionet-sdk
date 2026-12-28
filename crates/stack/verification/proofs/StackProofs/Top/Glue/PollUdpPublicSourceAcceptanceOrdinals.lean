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

def PublicUdpOrdinalPosition.sourceEntry : PublicUdpOrdinalPosition → Option PublicSourceEntry
  | .source entry => some entry
  | .ordinary .. => none

def PublicUdpOrdinalPosition.ordinaryEntry : PublicUdpOrdinalPosition → Option (Usize × Udp.Host.PendingSend)
  | .ordinary slot _ packet => some (slot, packet)
  | .source .. => none

def PublicUdpOrdinalPosition.slot : PublicUdpOrdinalPosition → Usize
  | .source entry => entry.slot
  | .ordinary i .. => i

def PublicUdpOrdinalPosition.fifo : PublicUdpOrdinalPosition → Nat
  | .source entry => entry.pos
  | .ordinary _ pos _ => pos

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

#print axioms PublicUdpOrdinalAlignment.source_positions

end StackGlue.Poll
