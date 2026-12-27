import StackProofs.Top.Glue.PollPublicPollJoinUdpArrive
import StackProofs.Top.Glue.PollPublicPollJoinUdpPrepare
import StackProofs.Top.Glue.PollPublicPollJoinUdpPull
import StackProofs.Top.Glue.PollPublicPollJoinUdpQuiet

/-! # What the composition asks of UDP, from any reached table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem public_udp_lawful (m : PublicModel p) :
    Lawful (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (publicUdpPollApi p) Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) (PublicUdpOn m) (fun _ _ => True)
      (fun rq len => len = rq.payload.val) (fun _ => True) (fun _ _ => False)
      (evidenceOk (some Udp.Host.udpArrivalEvidence)) where
  arrive now _ b evidence on := by
    obtain ⟨a, u', run, hands, free, after⟩ := on.arrive now evidence
    exact ⟨a, u', run, hands, .inl ⟨[], fun _ => by simpa using after, fun held => (free held).elim⟩⟩
  pull now _ on := on.pull now
  call _ _ _ never _ := never.elim
  header rq _ := nomatch rq
  want _ _ rq _ := nomatch rq
  prepare now _ on := publicUdp_prepare now on
  unblocked on := on.unblocked
  wake on := on.wake

theorem public_udp_answers (m : PublicModel p) :
    Answers (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (fun _ _ => True)
      (PublicUdpOn m) (fun _ => True) (evidenceOk (some Udp.Host.udpArrivalEvidence)) where
  refused now _ b x why evidence on run _ := by
    obtain ⟨a, u', run', _, _, after⟩ := on.arrive now evidence
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans run)
    obtain ⟨u'', refuse, next⟩ := after.refused now why
    exact ⟨u'', refuse, by simpa [answer] using next⟩
  pulled now _ x why on run _ := by
    obtain ⟨a, u', run', after⟩ := on.pull now
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans run)
    obtain ⟨u'', refuse, next⟩ := after.refused now why
    exact ⟨u'', refuse, by simpa [pulled] using next⟩

/-- Every part of UDP's law, with no premise on the table. -/
theorem public_udp_lawful_since (p : PublicProfile) : PublicUdpLawfulSince p := fun m =>
  ⟨lawful_no_call (fun rq => nomatch rq) (public_udp_lawful m), answers_no_call (public_udp_answers m),
    fun now token on => (on.1.failed now token).imp fun _ kept =>
      ⟨kept.1, kept.2, on.2.append (by simp [NoCallAbove, StackAccept.Answered])⟩,
    fun token start prepare v6 on =>
      let ⟨w, d, waits, defers, kept⟩ := publicUdp_waiting token start.1 prepare v6 on.1
      ⟨w, d, waits, defers, kept, on.2.append (by simp [NoCallAbove, StackAccept.Answered])⟩,
    fun on => ⟨on.1.learned, on.2⟩⟩

#print axioms public_udp_lawful_since

end StackGlue.Poll
