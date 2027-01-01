import Ip.Facts.HostRules
import Ip.Spec.HostPaths

section

namespace FictionetSpec.Ip.Host
open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation Ipv4HostMaySend Ipv4Option Ipv4OriginatedOptions frameIpv4Options interpretAll)
theorem Ipv4Built.may_send {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {held : Bool}
    (built : Ipv4Built cfg clockMs req d held) :
    Ipv4HostMaySend (hostAddresses cfg) req.initializing true false d := by
  unfold Ipv4Built at built
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, maySend⟩ := built
  exact maySend

theorem Ipv4Built.destination_not_loopback {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {held : Bool}
    (built : Ipv4Built cfg clockMs req d held) : ¬ FictionetSpec.Ip.v4IsLoopback d.header.dst :=
  (built.may_send.2.2.2.1 rfl).2

theorem Ipv4Built.destination_not_this_network {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {held : Bool}
    (built : Ipv4Built cfg clockMs req d held) : ¬ FictionetSpec.Ip.v4IsThisNetwork d.header.dst :=
  built.may_send.2.2.1

/-- An IPv4 path keeps its PMTU record under itself. -/
theorem pmtuKey_v4 {cfg : HostConfig} {k : PathKey} (v4 : k.ipv6 = false) : pmtuKey cfg k = k := by
  simp [pmtuKey, v4]

/-- With the default representation every path keeps its record under itself. -/
theorem pmtuKey_self {cfg : HostConfig} (self : cfg.pmtuPath6 = id) (k : PathKey) :
    pmtuKey cfg k = k := by
  unfold pmtuKey; split <;> simp [self]

/-- An IPv6 path keeps its PMTU record under a key of an IPv6 path when the
representation keeps the family. -/
theorem pmtuKey_ipv6 {cfg : HostConfig} (fam : ∀ k, (cfg.pmtuPath6 k).ipv6 = k.ipv6)
    (k : PathKey) : (pmtuKey cfg k).ipv6 = k.ipv6 := by
  unfold pmtuKey; split <;> simp [fam]

/-- RFC 1191 3: "A host MUST not increase its estimate of the Path MTU in
response to the contents of a Datagram Too Big message." -/
theorem tooBigReceived4_not_raised {cfg : HostConfig} {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported total header : Nat}
    (h : TooBigReceived4 cfg st now k reported total header st') :
    st'.estimate cfg k ≤ st.estimate cfg k := by
  unfold TooBigReceived4 at h
  split at h
  · rename_i c
    obtain ⟨after, _, rule, _, updated, _⟩ := h
    have : st'.estimate cfg k = after := by
      simp only [HostPaths.estimate, HostPaths.pmtuOf, pmtuKey_v4 c.1, updated]
    rw [this]
    exact rule.1
  · rw [h]

/-- RFC 8201 4: "A node must not increase its estimate of the Path MTU in
response to the contents of a Packet Too Big message." -/
theorem tooBigReceived6_not_raised {cfg : HostConfig} {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported : Nat} {sent : Bool}
    (h : TooBigReceived6 cfg st now k reported sent st') :
    st'.estimate cfg k ≤ st.estimate cfg k := by
  unfold TooBigReceived6 at h
  split at h
  · rename_i c
    rcases h with ⟨_, same⟩ | ⟨after, rule, updated, _⟩
    · rw [same]
    · simp only [HostPaths.estimate, HostPaths.pmtuOf, updated]
      unfold Ipv6PmtuAfterTooBig at rule
      simp only [Nat.not_lt.mpr c.2.2, ↓reduceIte] at rule
      exact rule.1
  · rw [h]

/-- RFC 1122 3.3.1.1: the IP layer "MUST operate correctly ... when there are
no gateways": a destination on a connected network has a first hop whatever
the route cache and the default gateways. -/
theorem firstHop_onLink {cfg : HostConfig} {st : HostPaths} {k : PathKey}
    (here : direct cfg k.ipv6 k.source k.destination = true) :
    FirstHop cfg st k k.destination :=
  .onLink here

/-- There is one gateway in whose place a Redirect puts its entry. -/
theorem MarkedFor.unique {cfg : HostConfig} {st : HostPaths} {sender a b : List UInt8} {k : PathKey}
    (one : MarkedFor cfg st sender k a) (two : MarkedFor cfg st sender k b) : a = b := by
  unfold MarkedFor at one two
  grind

/-- Where the routes give the one router `own`, and an entry of the path's own route names it, a Redirect from the
first hop of the path puts its entry in the place of `own`. -/
theorem MarkedFor.of_firstHop {cfg : HostConfig} {st : HostPaths} {sender own : List UInt8} {k : PathKey}
    (off : direct cfg k.ipv6 k.source k.destination = false) (one : defaultGateways cfg k.ipv6 = [own])
    (plain : ∀ e, st.route k = some e → e.insteadOf = none → e.gateway = own) (first : FirstHop cfg st k sender) :
    MarkedFor cfg st sender k own := by
  by_cases earlier : ∃ g e, st.route k = some e ∧ e.Stands cfg ∧ e.gateway = sender ∧ e.insteadOf = some g
  · obtain ⟨g, e, found, stands, goes, is⟩ := earlier
    have key : e.key = k := by simpa using List.find?_some found
    have same : g = own := by simpa [key, one] using stands g is
    exact .inl ⟨e, found, stands, goes, same ▸ is⟩
  · refine .inr ⟨earlier, ?_⟩
    cases first with
    | onLink here => rw [off] at here; cases here
    | cached e _ found stands =>
      cases is : e.insteadOf with
      | none => exact (plain e found is).symm
      | some g => exact absurd ⟨g, e, found, stands, rfl, is⟩ earlier
    | byDefault _ _ _ listed => rw [one] at listed; exact (List.mem_singleton.mp listed).symm

end FictionetSpec.Ip.Host

end
