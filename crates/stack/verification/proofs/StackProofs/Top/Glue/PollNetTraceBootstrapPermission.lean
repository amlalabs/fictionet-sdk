import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPhase
import StackProofs.Top.Glue.PollNetTraceUdpLedger

/-! # The permission of a datagram from 0.0.0.0 that is first on the chosen row

What native code read of the permission when it chose the datagram, and which accepted
send the datagram is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The queued datagrams from 0.0.0.0 of a history. -/
def publicBootstraps (entries : List PublicSourceEntry) : List BootstrapUdpTracked :=
  entries.filterMap fun
    | .bootstrap t => some t
    | _ => none

theorem mem_publicBootstraps {entries : List PublicSourceEntry} {t : BootstrapUdpTracked} :
    t ∈ publicBootstraps entries ↔ .bootstrap t ∈ entries := by
  unfold publicBootstraps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, here, is_⟩
    cases e <;> cases is_
    exact here
  · exact fun here => ⟨_, here, rfl⟩

/-- The queued datagram `t` is the send accepted as number `id`, and no other number
stands for its place. -/
structure PublicBootstrapSend (accepted : List PublicUdpOrdinalEntry) (t : BootstrapUdpTracked) (id : Nat)
    (entry : PublicUdpOrdinalEntry) : Prop where
  read : accepted[id]? = some entry
  queued : entry.sourceEntry = some (.bootstrap t)
  sends : t.occ.Sends entry.accepted
  unique : ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (e : PublicSourceEntry), accepted[j]? = some other →
    other.sourceEntry = some e → e.slot = t.occ.slot → e.pos = t.pos → id = j

end StackGlue.Poll
