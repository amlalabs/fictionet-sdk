import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollConfiguredBundlePacks

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {cfg : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : Whole.Six} {ctor : Whole.State → Prop}
variable {before after : StackDriven.IpState R MB}
variable {l : List IpNativeRoutedEv} {h : List IpEv}
variable {now : U64} {packet : ToIp (Slice U8)}
variable {record : Up (Datagram (Slice U8)) (Errored (Slice U8))}

private theorem unified_udp_evidence_of_record
    {s : StackDriven.IpState R MB} {events : List IpNativeRoutedEv} {history : List IpEv}
    (rel : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s events history)
    {record : Up (Datagram (Slice U8)) (Errored (Slice U8))}
    (seen : (.up (.record record) : IpEv) ∈ history) :
    Udp.Host.udpArrivalEvidence record :=
  ip_hands_udp_evidence_of_kept (fun related : IpNativeUnifiedRel cfg e4 g4 g6 six ctor _ _ _ =>
    related.kept) s history record ⟨events, rel⟩ seen

/-- The exact directly returned native IP record is an admitted UDP input. -/
theorem IpNativeUnifiedArrives.udp_evidence_up
    (receipt : IpNativeUnifiedArrives cfg e4 g4 g6 six ctor before l h now packet)
    (native : (ipTakes R MB).arrive before now packet = ok (.Up record, after)) :
    Udp.Host.udpArrivalEvidence record := by
  obtain ⟨outcome, reached, returned, _, handled⟩ := receipt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (returned.symm.trans native))
  rcases handled with ⟨es, related, _, _, _, _⟩ | ⟨done, _⟩
  · exact unified_udp_evidence_of_record (related (by simp)) (by simp [answer])
  · cases done

/-- The actual held native IP record is admitted before the caller chooses
how to finish its hold. The native release guarantees the same record. -/
theorem IpNativeUnifiedArrives.udp_evidence_held
    (receipt : IpNativeUnifiedArrives cfg e4 g4 g6 six ctor before l h now packet)
    (native : (ipTakes R MB).arrive before now packet = ok (.Held, after))
    (read : (ipTakes R MB).held after = ok (some record)) :
    Udp.Host.udpArrivalEvidence record := by
  obtain ⟨outcome, reached, returned, _, handled⟩ := receipt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (returned.symm.trans native))
  rcases handled with ⟨es, _, _, _, hold, _⟩ | ⟨done, _⟩
  · obtain ⟨_, saw, deliver⟩ := (hold rfl).held
    obtain ⟨s, events, _, related, _, _⟩ := (deliver record (Library.ok_inj (saw.symm.trans read))).1
    exact unified_udp_evidence_of_record related (by simp)
  · cases done

#print axioms IpNativeUnifiedArrives.udp_evidence_up
#print axioms IpNativeUnifiedArrives.udp_evidence_held

end StackGlue.Poll
