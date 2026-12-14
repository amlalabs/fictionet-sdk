import StackProofs.Top.Glue.EthernetIngress
import StackProofs.Top.Glue.IpHeld
import StackProofs.Top.Glue.Ingress
import LinkLayer.Effect.ArriveOutcomes

/-! # Public receive entry points through Link, IP and the transport pair -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (linkTakes ipTakes transportsTakes)

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- One frame through the public Stack and the joined layers when the
reached arrival calls succeed, IP's held path supplies a record, and
ordinary delivery leaves no pending path lesson. -/
theorem deliver_frame_eq
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    (linkReady : ∃ answer link, linkTakes.arrive s.link s.last_now { bytes := frame } = ok (answer, link))
    (ipReady : ∀ packet link,
      linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link) →
      ∃ answer ip, (ipTakes R MB).arrive s.ip s.last_now packet = ok (answer, ip))
    (heldRecord : ∀ packet link ip,
      linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link) →
      (ipTakes R MB).arrive s.ip s.last_now packet = ok (.Held, ip) →
      ∃ record, (ipTakes R MB).held ip = ok (some record))
    (transportReady : ∀ packet link ip record,
      linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link) →
      ((ipTakes R MB).arrive s.ip s.last_now packet = ok (.Up record, ip) ∨
        ((ipTakes R MB).arrive s.ip s.last_now packet = ok (.Held, ip) ∧
          (ipTakes R MB).held ip = ok (some record))) →
      ∃ answer pair, (transportsTakes tcp udp).arrive
        ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩
        s.last_now record = ok (answer, pair))
    (ordinary : ∀ packet link record ip answer pair,
      linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link) →
      (ipTakes R MB).arrive s.ip s.last_now packet = ok (.Up record, ip) →
      is_error record = ok false →
      (transportsTakes tcp udp).arrive
        ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩
        s.last_now record = ok (answer, pair) →
      pair.first.too_big = none ∧ pair.second.too_big = none) :
    let upper := upper.Transports.Insts.Fictionet_stackUpper tcp udp
    let joined := joinedDelivery tcp udp s u s.turn holder inner outer frame
    Stack.deliver_frame upper s u frame = joined ∧
      (s.link.medium = .Ip → Stack.deliver_frame_ip upper s u frame = joined) ∧
      (s.link.medium = .Ethernet → Stack.deliver_frame_eth upper s u frame = joined) := by
  dsimp only
  suffices same : Stack.deliver_frame (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
      joinedDelivery tcp udp s u s.turn holder inner outer frame by
    exact ⟨same, fun medium => (deliver_frame_ip_eq _ s u frame medium).trans same,
      fun medium => (deliver_frame_eth_eq _ s u frame medium).trans same⟩
  obtain ⟨arrival, link, linkRun⟩ := linkReady
  cases arrival with
  | Done => exact deliver_link_done_eq tcp udp s u s.turn holder inner outer frame link linkRun
  | Refused why => exact deliver_link_refused_eq tcp udp s u s.turn holder inner outer frame why link linkRun
  | Held => exact (LinkEffect.arrive_ne_held _ _ _ _ _ linkRun).elim
  | Up packet =>
    obtain ⟨arrival, ip, ipRun⟩ := ipReady packet link linkRun
    cases arrival with
    | Done =>
      exact deliver_ip_consumed_eq tcp udp s u s.turn holder inner outer frame packet link ip _
        linkRun ipRun (Or.inl rfl)
    | Refused why =>
      exact deliver_ip_consumed_eq tcp udp s u s.turn holder inner outer frame packet link ip _
        linkRun ipRun (Or.inr ⟨why, rfl⟩)
    | Held =>
      obtain ⟨record, read⟩ := heldRecord packet link ip linkRun ipRun
      obtain ⟨answer, pair, arrived⟩ :=
        transportReady packet link ip record linkRun (Or.inr ⟨ipRun, read⟩)
      exact deliver_ip_held_eq tcp udp s u s.turn holder inner outer frame packet record link ip answer pair
        linkRun ipRun read arrived
    | Up record =>
      have returns : ∃ b, is_error record = ok b := by
        cases record with
        | Upward record => cases record <;> exact ⟨_, rfl⟩
        | ProbeDue _ _ => exact ⟨_, rfl⟩
      obtain ⟨isError, error⟩ := returns
      obtain ⟨answer, pair, arrived⟩ :=
        transportReady packet link ip record linkRun (Or.inl ipRun)
      exact deliver_ip_up_eq tcp udp s u s.turn holder inner outer frame packet record link ip answer pair
        isError linkRun ipRun error arrived
        (fun noError => ordinary packet link record ip answer pair linkRun ipRun (noError ▸ error) arrived)

#print axioms deliver_frame_eq

end StackGlue
