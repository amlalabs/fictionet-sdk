import StackProofs.Top.Glue.PollUdpActiveStep

/-! The native UDP retry's lower prepare starts after the actual IP or
Link want. The component laws carry the same histories through that
write, and the lower prepare law supplies the pending continuation. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_interface_datagrams fictionet_interface_packets
open Machines.Calls
open StackDriven.Prepare (networkTakes ipTakes ipLayer linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- At a live lower point, each UDP retry reads the actual successor of
the native want, retaining the Link and IP histories until the shared
lower prepare runs. -/
theorem udp_retry_network_of_chain_inv
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized linkInside ipInside networkInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      (fun _ => True) linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      (fun _ => True) ipInside ipArrival)
    (lowerLaws : Lawful (networkTakes R MB) (chainApi ipApi) (linkBound + ipBound)
      linkBack pairBack (ChainInv linkTakes (ipTakes R MB) linkInv ipInv) ipSized wireSized
      (fun _ => True) networkInside linkArrival)
    {ready after : State} {pending : layer.Pending (Frame U32)} {history : _}
    (start : ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩ history) :
    UdpRetryNetwork ready after pending := by
  have prepare {network : Network R MB}
      (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv network history) :
      UdpRetryPrepare network ready.ifaceState.stack.last_now := by
    obtain ⟨offer, written, _, run, _⟩ :=
      lowerLaws.prepare ready.ifaceState.stack.last_now trivial live
    exact ⟨offer, written, run⟩
  refine ⟨prepare start, ?_, ?_⟩
  · intro request waiting _ wanted
    obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := start
    obtain ⟨written, actual, kept⟩ :=
      ipLaws.want ready.ifaceState.stack.last_now trivial request ipLive
    change (ipLayer R MB).want ready.ifaceState.stack.ip ready.ifaceState.stack.last_now request =
      ok written at actual
    rw [wanted] at actual
    cases Library.ok_inj actual
    exact prepare ⟨h₁, h₂, linkLive, kept, frame⟩
  · intro request wanted ipKept
    obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := start
    obtain ⟨written, actual, kept⟩ :=
      linkLaws.want ready.ifaceState.stack.last_now trivial request linkLive
    change linkTakes.LayerInst.want ready.ifaceState.stack.link ready.ifaceState.stack.last_now request =
      ok written at actual
    rw [wanted] at actual
    cases Library.ok_inj actual
    rw [ipKept]
    exact prepare ⟨h₁, h₂, kept, ipLive, frame⟩

#print axioms udp_retry_network_of_chain_inv

end StackGlue.Poll
