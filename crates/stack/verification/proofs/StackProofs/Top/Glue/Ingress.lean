import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Glue.BareIngress

/-! # Frame ingress through the two network layers

The glue keeps a copy of the link deadline. Reading it back after the
joined call reconstructs the entire glue state. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (linkTold ipTakes ipLayer ipLearns transportsTakes transportsLearns networkTakes networkTold)

variable {im : IpMemory}
variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

private abbrev glueUpper := hosts tcp udp

/-- When Link consumes the frame, both paths unblock IP and the transports
and return the same state, including the glue's cached deadline. -/
theorem deliver_link_done_eq (s : stackOn! lm im) (u : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8) (link : _)
    (taken : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (.Done, link)) :
    Stack.deliver_frame lm.mem im.mem (glueUpper tcp udp) s u frame =
      joinedDelivery tcp udp s u turn chosen holder inner outer frame := by
  have network : (networkTakes lm im).arrive ⟨s.link, s.ip, inner⟩ s.last_now { bytes := frame } =
      (do let ip ← (ipLayer im).unblocked s.ip
          ok (.Done, ⟨link, ip, inner⟩)) := by
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
    rw [taken, bind_ok]
    simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]
  unfold Stack.deliver_frame joinedDelivery ifaceArrive
  rw [show fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        lm.mem s.link s.last_now { bytes := frame } = ok (.Done, link) from taken, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  rw [network]
  simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, Stack.link_took]
  have transport := transport_unblocked_eq tcp udp u turn chosen holder
  change hosts.unblocked tcp udp u = _ at transport
  simp only [transport, Std.bind_assoc, bind_ok]

/-- When IP consumes a Link packet or refuses it back to Link, the glue and
the full join both unblock the transports and retain exactly the network
state returned by that case. The delivery has told them of a route that
ends before (`told`). -/
theorem deliver_ip_consumed_eq (s : stackOn! lm im) (u told : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8)
    (packet : _) (afterLink afterIp answer : _)
    (linkUp : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, afterLink))
    (ipArrival : (ipTakes im).arrive s.ip s.last_now packet = ok (answer, afterIp))
    (first : StackEffect.RouteTold (glueUpper tcp udp) s.ip s.last_now u told)
    (consumed : answer = .Done ∨ ∃ why, answer = .Refused why) :
    Stack.deliver_frame lm.mem im.mem (glueUpper tcp udp) s u frame =
      joinedDelivery tcp udp s told turn chosen holder inner outer frame := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    lm.mem s.link s.last_now { bytes := frame } = _ at linkUp
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    (StackEffect.Tx.ipMem im) s.ip s.last_now packet = _ at ipArrival
  have transport := transport_unblocked_eq tcp udp told turn chosen holder
  unfold Stack.deliver_frame joinedDelivery ifaceArrive
  rw [linkUp, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  unfold networkTakes
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
  rcases consumed with rfl | ⟨why, rfl⟩ <;>
    simp only [linkUp, first.goes_on, ipArrival, bind_ok, uncurry_apply_pair, deliver_ip_packet, layer.teach,
      ipLearns, fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned,
      Stack.ip_refused, Std.bind_assoc, glueUpper,
      hosts, transport]

/-! ## Link rejection -/

/-- Refusal at the lowest layer returns the Link state and leaves IP and the
transports as supplied. Both entrances also read back the link deadline. -/
theorem deliver_link_refused_eq (s : stackOn! lm im) (u : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8)
    (why : _) (link : _)
    (refused : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (.Refused why, link)) :
    Stack.deliver_frame lm.mem im.mem (glueUpper tcp udp) s u frame =
      joinedDelivery tcp udp s u turn chosen holder inner outer frame := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    lm.mem s.link s.last_now { bytes := frame } = _ at refused
  unfold Stack.deliver_frame joinedDelivery ifaceArrive
  rw [refused, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  unfold networkTakes
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  simp only [refused, bind_ok, uncurry_apply_pair]

#print axioms deliver_link_refused_eq

#print axioms deliver_link_done_eq
#print axioms deliver_ip_consumed_eq

end StackGlue
