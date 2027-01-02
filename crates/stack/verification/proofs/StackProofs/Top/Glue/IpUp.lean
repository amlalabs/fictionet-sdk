import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.TransportDispatch
import StackProofs.Top.Glue.PathLesson
import FictionetStack.Groups.Stack_ip_refused
import FictionetStack.Groups.is_error
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_refused
import FictionetStack.Groups.Stack_deliver_frame
import StackProofs.Effect.Ingress.RouteTold
import FictionetStack.Groups.deliver_ip_packet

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

/-- The arrival of the exact nesting used by the headline join. -/
abbrev ifaceArrive (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes.arrive
    (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
    (networkTakes lm im) (networkTold lm im) (transportsLearns tcp udp)

private abbrev glueUpper := hosts tcp udp

/-- The full join evaluated at the glue boundary, with the same layer
states and the glue's own deadline and configuration fields. -/
def joinedDelivery (s : stackOn! lm im) (u : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8) :
    Result (stackOn! lm im × StackDriven.Transports T X B G C O U P D A) := do
  let (_, next) ← ifaceArrive tcp udp lm im
    ⟨⟨s.link, s.ip, inner⟩,
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩,
      outer⟩ s.last_now { bytes := frame }
  let stack ← Stack.sync_link_due lm.mem im.mem { s with link := next.lower.lower, ip := next.lower.upper }
  ok (stack, { tcp := next.upper.first, udp := next.upper.second })


/-- Both paths hand the same IP record to the transports, once the delivery
has told them of a route that ends (`told`), and apply any refusal and path
lesson. The ordinary data path requires empty lesson
fields, since the glue skips reading them on a non-error record. -/
theorem deliver_ip_up_eq (s : stackOn! lm im) (u told : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8)
    (packet record : _) (link ip answer pair : _) (isError : Bool)
    (linkUp : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes im).arrive s.ip s.last_now packet = ok (.Up record, ip))
    (error : is_error record = ok isError)
    (first : StackEffect.RouteTold (glueUpper tcp udp) s.ip s.last_now u told)
    (arrived : (transportsTakes tcp udp).arrive
      ⟨told.tcp, fictionet_layer_tcp.PROTOCOL, told.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩
      s.last_now record = ok (answer, pair))
    (quiet : isError = false → pair.first.too_big = none ∧ pair.second.too_big = none) :
    Stack.deliver_frame lm.mem im.mem (glueUpper tcp udp) s u frame =
      joinedDelivery tcp udp s told turn chosen holder inner outer frame := by
  have linkRun :
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        lm.mem s.link s.last_now { bytes := frame } = ok (.Up packet, link) := linkUp
  have ipRun :
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
        (StackEffect.Tx.ipMem im) s.ip s.last_now packet = ok (.Up record, ip) := ipUp
  have lower : (networkTakes lm im).arrive ⟨s.link, s.ip, inner⟩ s.last_now { bytes := frame } =
      ok (.Up record, ⟨link, ip, inner⟩) := by
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
    simp only [linkRun, ipRun, bind_ok, uncurry_apply_pair, layer.teach, ipLearns,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
  have upperRun := transport_arrive_eq tcp udp told turn chosen holder s.last_now record
  rw [arrived, bind_ok, uncurry_apply_pair] at upperRun
  change hosts.arrive tcp udp told s.last_now record = _ at upperRun
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at arrived
  unfold Stack.deliver_frame joinedDelivery ifaceArrive
  rw [linkRun, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  rw [lower, bind_ok]
  unfold layer.up_through deliver_ip_packet
  simp only [first.goes_on, ipRun, bind_ok, uncurry_apply_pair]
  simp only [upperRun, error, arrived, bind_ok, uncurry_apply_pair]
  have lesson (afterIp : _) := teach_eq (im := im) tcp udp
    { s with link := link, ip := afterIp } pair inner s.last_now
  cases isError
  · obtain ⟨tcpEmpty, udpEmpty⟩ := quiet rfl
    have empty (afterIp : _) := error_taken_empty (im := im) tcp udp
      { s with ip := afterIp } ⟨pair.first, pair.second⟩ s.last_now tcpEmpty udpEmpty
    cases answer <;>
      simp only [Bool.false_eq_true, ↓reduceIte, arrivalRefusal, answer_ip_refusal,
        layer.Chain.Insts.Fictionet_coreLayerTakes.refused, Std.bind_assoc, bind_ok,
        uncurry_apply_pair, lesson, empty]
  · cases answer <;>
      simp only [↓reduceIte, arrivalRefusal, answer_ip_refusal, layer.Chain.Insts.Fictionet_coreLayerTakes.refused,
        Std.bind_assoc, bind_ok, uncurry_apply_pair, lesson]
    case' Refused =>
      congr 1
      funext afterRefusal
    all_goals
      congr 1
      funext result
      obtain ⟨afterIp, transports⟩ := result
      cases transports
      simp only [bind_ok, uncurry_apply_pair]

#print axioms deliver_ip_up_eq

end StackGlue
