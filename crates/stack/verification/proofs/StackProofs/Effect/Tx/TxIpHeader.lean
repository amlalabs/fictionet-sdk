import FictionetLayerIp.Groups.Host_header_local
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

/-- Whether a datagram stays inside the host depends on IP and on what the link carries. -/
theorem turns_back_reads {s t : stackOn! lm im} (ip : t.ip = s.ip) (medium : t.link.medium = s.link.medium)
    (address : fictionet_core.addresses.Address) : tx.Stack.turns_back lm.mem im.mem t address = tx.Stack.turns_back lm.mem im.mem s
        address := by
  unfold tx.Stack.turns_back
  simp only [is_ip_medium_eq, ip, medium]

theorem turns_back_turn (s : stackOn! lm im) (turn : fictionet_core.layer.Turn)
    (address : fictionet_core.addresses.Address) :
    tx.Stack.turns_back lm.mem im.mem { s with turn := turn } address = tx.Stack.turns_back lm.mem im.mem s address := by
  exact turns_back_reads (s := s) (t := { s with turn := turn }) rfl rfl address

/-- A loopback device that carries bare IP brings back every packet itself, so none stays inside the host. -/
theorem turns_back_loopback {s : stackOn! lm im} (loopback : s.ip.host.config.loopback = true) (medium : s.link.medium = .Ip)
    (address : fictionet_core.addresses.Address) : tx.Stack.turns_back lm.mem im.mem s address = ok false := by
  unfold tx.Stack.turns_back fictionet_layer_ip.Ip.loopback
  simp only [is_ip_medium_eq, loopback, medium, bind_ok, Bool.and_self, ↓reduceIte]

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
      (header : fictionet_layer_ip.Host.header_local
        im.mem
        s.ip.host request = ok answer)
      (home : tx.Stack.turns_back lm.mem im.mem s request.destination = ok true) : HeaderFound s request outside true answer

theorem header_found_iff {s : stackOn! lm im} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {outside : Result HeaderAnswer} {home : Bool} {answer : HeaderAnswer} :
    tx.Stack.turns_back lm.mem im.mem s request.destination = ok home ∧
      (if home = true then fictionet_layer_ip.Host.header_local
        im.mem
        s.ip.host request else outside) = ok answer ↔ HeaderFound s request outside home answer := by
  constructor
  · rintro ⟨turned, header⟩
    cases home with
    | false => exact .leaves header turned
    | true => exact .stays header turned
  · rintro (⟨header, away⟩ | ⟨header, home⟩)
    · exact ⟨away, header⟩
    · exact ⟨home, header⟩

/-- The header a datagram is given: IP's own for one that stays inside the host, `outside` for one that leaves. -/
def headerWithin (s : stackOn! lm im) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (outside : Result HeaderAnswer) : Result HeaderAnswer := do
  let home ← tx.Stack.turns_back lm.mem im.mem s request.destination
  if home = true then
    fictionet_layer_ip.Host.header_local
      im.mem
      s.ip.host request
  else outside

theorem HeaderFound.within {s : stackOn! lm im} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {outside : Result HeaderAnswer} {home : Bool} {answer : HeaderAnswer} (found : HeaderFound s request outside home answer) :
    headerWithin s request outside = ok answer := by
  unfold headerWithin
  cases found with
  | leaves header away => rw [away, bind_ok]; exact header
  | stays header home => rw [home, bind_ok]; exact header

/-- Either header leaves IP as it is. -/
theorem header_choice {Ip A B : Type} (home : Bool) (inside outside : Result A) (ip : Ip) (rest : Ip × A → Result B) :
    Std.bind (if home = true then Std.bind inside fun header => ok (ip, header)
      else Std.bind outside fun header => ok (ip, header)) rest =
      Std.bind (if home = true then inside else outside) fun header => rest (ip, header) := by
  cases home <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, bind_ok]

end StackEffect.Tx
