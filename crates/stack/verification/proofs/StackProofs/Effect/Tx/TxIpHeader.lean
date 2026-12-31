import FictionetLayerIp.Groups.Ip_header_inside
import FictionetLayerIp.Groups.Ip_loopback
import FictionetStack.Groups.tx_Stack_turns_back
import FictionetStack.Groups.tx_Stack_tx_ip_header
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.IsIpMedium

/-! # `tx_ip_header`: the header a datagram would leave with -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

/-- The header does not depend on whose turn it is. -/
theorem tx_ip_header_turn (s : stackOn! lm im) (turn : fictionet_core.layer.Turn)
    (request : fictionet_interface_datagrams.IpSend U32 Unit) :
    tx.Stack.tx_ip_header lm.mem im.mem { s with turn := turn } request = tx.Stack.tx_ip_header lm.mem im.mem s request := by
  rfl

/-- What `turns_back` asks: whether the address is the host's own at IP's clock. -/
theorem turns_back_eq (s : stackOn! lm im) (address : fictionet_core.addresses.Address) :
    tx.Stack.turns_back lm.mem im.mem s address = (do
      let away ← Stack.is_ip_medium lm.mem im.mem s
      if s.ip.host.config.loopback && away then ok false else fictionet_layer_ip.Host.takes_local im.mem s.ip.host address) := by
  simp only [tx.Stack.turns_back, tx.Stack.turns_back_at, fictionet_layer_ip.Ip.loopback, fictionet_layer_ip.Host.takes_local,
      bind_ok]

/-- Whether a datagram stays inside the host depends on IP and on what the link carries. -/
theorem turns_back_reads {s t : stackOn! lm im} (ip : t.ip = s.ip) (medium : t.link.medium = s.link.medium)
    (address : fictionet_core.addresses.Address) :
    tx.Stack.turns_back lm.mem im.mem t address = tx.Stack.turns_back lm.mem im.mem s address := by
  simp only [turns_back_eq, is_ip_medium_eq, ip, medium]

theorem turns_back_turn (s : stackOn! lm im) (turn : fictionet_core.layer.Turn)
    (address : fictionet_core.addresses.Address) :
    tx.Stack.turns_back lm.mem im.mem { s with turn := turn } address = tx.Stack.turns_back lm.mem im.mem s address := by
  exact turns_back_reads (s := s) (t := { s with turn := turn }) rfl rfl address

/-- A loopback device that carries bare IP brings back every packet itself, so none stays inside the host. -/
theorem turns_back_loopback {s : stackOn! lm im} (loopback : s.ip.host.config.loopback = true) (medium : s.link.medium = .Ip)
    (address : fictionet_core.addresses.Address) : tx.Stack.turns_back lm.mem im.mem s address = ok false := by
  simp only [turns_back_eq, is_ip_medium_eq, loopback, medium, bind_ok, Bool.and_self, ↓reduceIte]

/-- A request without options is the request. -/
theorem request_options (request : fictionet_interface_datagrams.IpSend U32 Unit) :
    { request with options := () } = request := rfl

abbrev HeaderAnswer :=
  fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal

/-- Which header a datagram is given: the one that goes by the link, which `outside` answers, or the one of a datagram
that stays inside the host. -/
inductive HeaderFound (s : stackOn! lm im) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (outside : Result HeaderAnswer) : Bool → HeaderAnswer → Prop
  | leaves {answer} (header : outside = ok answer) (away : tx.Stack.turns_back lm.mem im.mem s request.destination = ok false) :
      HeaderFound s request outside false answer
  | stays {answer}
      (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip request = ok answer)
      (home : tx.Stack.turns_back lm.mem im.mem s request.destination = ok true) : HeaderFound s request outside true answer

/-- The header a datagram is given: IP's own for one that stays inside the host, `outside` for one that leaves. -/
def headerWithin (s : stackOn! lm im) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (outside : Result HeaderAnswer) : Result HeaderAnswer := do
  let home ← tx.Stack.turns_back lm.mem im.mem s request.destination
  if home = true then
    fictionet_layer_ip.Ip.header_inside im.mem s.ip request
  else outside

theorem HeaderFound.within {s : stackOn! lm im} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {outside : Result HeaderAnswer} {home : Bool} {answer : HeaderAnswer} (found : HeaderFound s request outside home answer) :
    headerWithin s request outside = ok answer := by
  unfold headerWithin
  cases found with
  | leaves header away => rw [away, bind_ok]; exact header
  | stays header home => rw [home, bind_ok]; exact header

end StackEffect.Tx
