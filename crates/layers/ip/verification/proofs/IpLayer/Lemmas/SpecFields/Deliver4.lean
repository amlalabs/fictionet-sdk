import RfcFormIpHost

/-! # Named views of an IPv4 ICMP arrival

`RecvIcmp4QuotedFields`: the facts whose absence `RecvIcmp4` states when it
refuses to hand an error up, by name (the condition under which
`Pmtu4Cache.observeIcmp` learns is `Pmtu4Learns`, in `Pmtu4`). Then what a
Redirect leaves, followed or not. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host

/-- The facts whose absence `RecvIcmp4 … .none` states (RFC 1122 3.2.2,
4.1.3.3, 4.2.3.9): an accepted ICMP error quoting a datagram of a supported
transport, with its witnesses, by name. -/
structure RecvIcmp4QuotedFields (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (timestamps : Bool) : Type where
  accepted : IcmpAccepted4 cfg p link timestamps
  quote : List UInt8
  protocol : Nat
  error_quote : errorQuote4 (icmp4Message (payload4 p)) = some quote
  quoted_protocol : FictionetSpec.Ip.deliveredQuotedProtocol4 quote = some protocol
  upper : cfg.upper4 protocol = true

/-- `RecvIcmp4 … .none`, from a refutation of its named facts. -/
theorem RecvIcmp4QuotedFields.none_of {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {timestamps : Bool}
    (hview : RecvIcmp4QuotedFields cfg p link timestamps → False) :
    RecvIcmp4 cfg p link .none timestamps := by
  rintro ⟨x_accepted, x_quote, x_protocol, x_error_quote, x_quoted_protocol, x_upper⟩
  exact hview ⟨x_accepted, x_quote, x_protocol, x_error_quote, x_quoted_protocol, x_upper⟩

end FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationCounted Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- A Redirect that is not acceptable changes nothing. -/
theorem redirect_let_go {cfg : HostConfig} {ch : Choices} {st : HostPaths} {sender : List UInt8} {k : PathKey}
    {g : List UInt8} (no : ¬ RedirectAcceptable4 cfg st sender k g) : RedirectKept4 cfg ch st sender k g st :=
  ⟨⟨fun yes => (no yes).elim, fun _ => rfl⟩, fun _ yes => (no yes).elim⟩

/-- An acceptable one is followed, and its entry is the one IPv4 entry left. -/
theorem redirect_followed {cfg : HostConfig} {ch : Choices} {st st' : HostPaths} {sender : List UInt8} {k : PathKey}
    {g : List UInt8} (good : RedirectAcceptable4 cfg st sender k g) (took : Redirected cfg st sender k g st')
    (alone : ∀ e ∈ st'.routes, e.key.ipv6 = false → st'.route k = some e) : RedirectKept4 cfg ch st sender k g st' :=
  ⟨⟨fun _ => took, fun no => (no good).elim⟩, fun _ _ => alone⟩

end FictionetSpec.Ip.Host.Whole
