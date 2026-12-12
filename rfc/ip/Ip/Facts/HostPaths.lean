import Ip.Facts.HostRules
import Ip.Spec.HostPaths

section

namespace FictionetSpec.Ip.Host
open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation Ipv4HostMaySend Ipv4Option Ipv4OriginatedOptions frameIpv4Options interpretAll)
theorem Ipv4Built.may_send {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {broadcast held : Bool}
    (built : Ipv4Built cfg clockMs req d broadcast held) :
    Ipv4HostMaySend (hostAddresses cfg) req.initializing true broadcast d := by
  unfold Ipv4Built at built
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, maySend⟩ := built
  exact maySend

theorem Ipv4Built.destination_not_loopback {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {broadcast held : Bool}
    (built : Ipv4Built cfg clockMs req d broadcast held) : ¬ FictionetSpec.Ip.v4IsLoopback d.header.dst :=
  (built.may_send.2.2.2.1 rfl).2

theorem Ipv4Built.destination_not_this_network {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {broadcast held : Bool}
    (built : Ipv4Built cfg clockMs req d broadcast held) : ¬ FictionetSpec.Ip.v4IsThisNetwork d.header.dst :=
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

end FictionetSpec.Ip.Host

end
