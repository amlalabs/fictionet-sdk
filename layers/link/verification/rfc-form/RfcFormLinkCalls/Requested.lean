import RfcFormLinkCalls.Reached

/-! # What a request of IP for an IPv6 address does to the interface's addresses

`RequestRule` says it with `Nd.Host.AddressRequestAllowed` (RFC 4862 5.4; RFC 4291 2.5.2, 2.5.3 and 2.7): the addresses
after the call and what the link tells IP are those the rule allows. The limits of this link are in `Carries`; no RFC asks
for them, but for the first (RFC 8200 5), and `rfc/link/DEVIATIONS.md` names each. With the
queue to IP full the link drops the report and IP never learns that it has the address. That is a defect, open and named
in `rfc/link/DEVIATIONS.md`, "IP is not told of an address with 16 records waiting"; `Requested.carried` says what the
link does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link
namespace Calls

open Link.Nd Link.Nd.Host

/-- A translated IPv6 address. -/
def ip6Of (a : U128) : Ip6 := Vector.ofFn fun i : Fin 16 => (linkBytes16 a).getD i.val 0

/-- The address of a row. A duplicate is no address of the interface (RFC 4862 5.4.5). The link counts no solicitations
received for a test, so `received` is zero. -/
def ownOf (row : nd.Own) : Option OwnAddress :=
  match row.state with
  | .Tentative => some ⟨ip6Of row.address, row.anycast, .tentative ⟨row.dad.sent.val, 0⟩, none, none⟩
  | .Assigned => some ⟨ip6Of row.address, row.anycast, .assigned false, none, none⟩
  | .Duplicate => none

/-- The rows for IPv6 addresses in use. -/
def ownRows (s : LinkOfArrays) : List nd.Own := s.nd.own.val.take s.nd.own_len.val

/-- The interface's addresses. -/
def ownAddresses (s : LinkOfArrays) : List OwnAddress := (ownRows s).filterMap ownOf

/-- The reports on addresses that IP has not taken yet, the first one first. -/
def reportsOwed (s : LinkOfArrays) : List StackBoundary.AddressReport :=
  (List.range s.owed_up_len.val).filterMap fun k =>
    match s.owed_up.val[(s.owed_up_start.val + k) % s.owed_up.val.length]? with
    | some (.Address report) => some (linkAddressReportOf report)
    | _ => none

/-- A translated request. -/
def addressRequestOf : fictionet_interface_packets.AddressRequest → StackBoundary.AddressRequest
  | .Install address anycast preferred valid =>
    .install (linkBytes16 address) anycast (preferred.map (·.val)) (valid.map (·.val))
  | .Withdraw address => .withdraw (linkBytes16 address)

/-- `DupAddrDetectTransmits`: zero on a medium with no Neighbor Discovery (RFC 4862 5.1). -/
def transmitsOf (s : LinkOfArrays) : Nat :=
  match s.medium with
  | .Ethernet => s.nd.dad_transmits.val
  | .Ip => 0

/-- The link carries the request out: IPv6 runs on it ("IPv6 requires that every link in the Internet have an MTU of 1280
octets or greater", RFC 8200 5), the address has no lifetime, and a row is left for it. -/
def Carries (s : LinkOfArrays) : fictionet_interface_packets.AddressRequest → Prop
  | .Install address _ preferred valid =>
    minLinkMtu ≤ s.device_mtu.val ∧ preferred = none ∧ valid = none ∧
      ((ownRows s).filter fun row => decide (row.address ≠ address)).length < s.nd.own.val.length
  | .Withdraw _ => True

/-- `s'` is `s` after the request `asked` at `t`. -/
structure Requested (s : LinkOfArrays) (t : U64) (asked : fictionet_interface_packets.AddressRequest) (s' : LinkOfArrays) :
    Prop where
  /-- What the rule allows. IP is told what the rule reports, after what waited already, when the queue has room; with
  the queue full it is told nothing of the request (the defect named above), and what waited still waits. -/
  carried : Carries s asked → ∃ reports,
    AddressRequestAllowed (transmitsOf s) t.val (ownAddresses s) (addressRequestOf asked) (ownAddresses s') reports ∧
    reportsOwed s' = if s.owed_up_len.val < s.upward_notices.val then reportsOwed s ++ reports else reportsOwed s
  /-- A request that is not carried out changes nothing. -/
  ignored : ¬ Carries s asked → ownAddresses s' = ownAddresses s ∧ reportsOwed s' = reportsOwed s

/-- **What a request for an IPv6 address does**, in every state public calls lead to and at every time. -/
def RequestRule (request : LinkOfArrays → U64 → fictionet_interface_packets.AddressRequest → Result LinkOfArrays) : Prop :=
  ∀ (s : LinkOfArrays) (t : U64) (asked : fictionet_interface_packets.AddressRequest), Reached s →
    ∃ s', request s t asked = ok s' ∧ Requested s t asked s'

end Calls
end Link
