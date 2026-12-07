import RfcFormLinkCalls

/-! # `Link.Nd.Sender.WellFormed` and `Link.Nd.Encodes`, read by name

As `LinkStep` (`Record/Clause/Calls.lean`) does for the step relation: the
spec definitions stay as written, and these lemmas are the only place the
proofs read their facts by position. A fact added to or moved in either
definition changes these lemmas, not their readers. -/

set_option autoImplicit false

namespace Link.Nd.Sender.WellFormed

/-- Assigned, proxied and tentative addresses are unicast and not loopback. -/
theorem addresses_ok {s : Link.Nd.Sender} (h : s.WellFormed) :
    ∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      Link.Nd.isUnspecified a = false ∧ Link.Nd.isLoopback a = false ∧ Link.Nd.isMulticast a = false :=
  h.2.2.2.1

/-- A tentative address is not assigned. -/
theorem dad_unassigned {s : Link.Nd.Sender} (h : s.WellFormed) :
    ∀ a, s.dadInProgress a → ¬ s.assigned a :=
  h.2.2.2.2

end Link.Nd.Sender.WellFormed

namespace Link.Nd.Sender.WellFormedUpTo

/-- Assigned, proxied and tentative addresses are unicast and not loopback. -/
theorem addresses_ok {maxMtu : Nat} {s : Link.Nd.Sender} (h : s.WellFormedUpTo maxMtu) :
    ∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      Link.Nd.isUnspecified a = false ∧ Link.Nd.isLoopback a = false ∧ Link.Nd.isMulticast a = false :=
  h.2.2.2.1

/-- A tentative address is not assigned. -/
theorem dad_unassigned {maxMtu : Nat} {s : Link.Nd.Sender} (h : s.WellFormedUpTo maxMtu) :
    ∀ a, s.dadInProgress a → ¬ s.assigned a :=
  h.2.2.2.2

end Link.Nd.Sender.WellFormedUpTo

namespace Link.Nd.Encodes

/-- An ND message is sent with Hop Limit 255. -/
theorem hop_limit {s : Link.Nd.Sender} {cause : Link.Nd.Cause} {body : Link.Nd.Body}
    {opts : List Link.Nd.RawOption} {ip : Link.Nd.IpFields} {icmp : Link.Bytes}
    (h : Link.Nd.Encodes s cause body opts ip icmp) : ip.hopLimit = 255 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- An ND message fits the link MTU. -/
theorem size_le_mtu {s : Link.Nd.Sender} {cause : Link.Nd.Cause} {body : Link.Nd.Body}
    {opts : List Link.Nd.RawOption} {ip : Link.Nd.IpFields} {icmp : Link.Bytes}
    (h : Link.Nd.Encodes s cause body opts ip icmp) : ip.packetSize icmp.length ≤ s.linkMtu :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end Link.Nd.Encodes

namespace Link.Nd.EncodesUpTo

/-- An ND message is sent with Hop Limit 255. -/
theorem hop_limit {maxMtu : Nat} {s : Link.Nd.Sender} {cause : Link.Nd.Cause} {body : Link.Nd.Body}
    {opts : List Link.Nd.RawOption} {ip : Link.Nd.IpFields} {icmp : Link.Bytes}
    (h : Link.Nd.EncodesUpTo maxMtu s cause body opts ip icmp) : ip.hopLimit = 255 :=
  h.2.2.hop_limit

/-- An ND message fits the link MTU. -/
theorem size_le_mtu {maxMtu : Nat} {s : Link.Nd.Sender} {cause : Link.Nd.Cause} {body : Link.Nd.Body}
    {opts : List Link.Nd.RawOption} {ip : Link.Nd.IpFields} {icmp : Link.Bytes}
    (h : Link.Nd.EncodesUpTo maxMtu s cause body opts ip icmp) : ip.packetSize icmp.length ≤ s.linkMtu :=
  h.2.1

end Link.Nd.EncodesUpTo
