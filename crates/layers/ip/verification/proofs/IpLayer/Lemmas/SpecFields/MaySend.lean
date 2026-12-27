import Ip.Spec.ProtoSpec

/-! # Named views of what a host may send

`Ipv4HostMaySend` (RFC 1122 3.2.1.3, 3.2.1.7, 3.3.6) and `Ipv6NodeMaySend` (RFC 4291 2.5.2, 2.5.3,
2.7), the own-address branch of `Ipv4HostMaySend`'s source rule, and the reply branch
`Icmp4AllowedAction` states of an Echo. Each view is a structure with one named field per conjunct
of the spec's text, in the spec's order and with the spec's text (its `let`s written out), and the
theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `Ipv4HostMaySend`, by name. -/
structure Ipv4HostMaySendFields (cfg : Ipv4HostConfig) (initializing toNetwork toLinkBroadcast : Bool)
    (d : Ipv4Datagram) : Prop where
  ttl_ne : d.header.ttl.toNat ≠ 0
  source_ok : (cfg.ownAddress d.header.src ∧ ¬ v4IsThisNetwork d.header.src ∧
      ¬ v4IsLimitedBroadcast d.header.src ∧ ¬ cfg.directedBroadcast d.header.src ∧
      ¬ v4IsMulticast d.header.src) ∨
    (initializing = true ∧ d.header.src.toNat = 0 ∧ v4IsLimitedBroadcast d.header.dst ∧
      d.header.protocol.toNat = 17)
  dest_not_this_network : ¬ v4IsThisNetwork d.header.dst
  loopback_off_network : (toNetwork = true → ¬ v4IsLoopback d.header.src ∧ ¬ v4IsLoopback d.header.dst)
  link_broadcast_ok : (toLinkBroadcast = true →
    v4IsLimitedBroadcast d.header.dst ∨ cfg.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst)

/-- `Ipv4HostMaySend`, read by name. -/
theorem Ipv4HostMaySend.fields {cfg : Ipv4HostConfig} {initializing toNetwork toLinkBroadcast : Bool}
    {d : Ipv4Datagram} (hview : Ipv4HostMaySend cfg initializing toNetwork toLinkBroadcast d) :
    Ipv4HostMaySendFields cfg initializing toNetwork toLinkBroadcast d := by
  obtain ⟨x_ttl_ne, x_source_ok, x_dest_not_this_network, x_loopback_off_network,
      x_link_broadcast_ok⟩ := hview
  exact ⟨x_ttl_ne, x_source_ok, x_dest_not_this_network, x_loopback_off_network, x_link_broadcast_ok⟩

/-- `Ipv4HostMaySend`, from its named facts. -/
theorem Ipv4HostMaySendFields.spec {cfg : Ipv4HostConfig} {initializing toNetwork toLinkBroadcast : Bool}
    {d : Ipv4Datagram} (hview : Ipv4HostMaySendFields cfg initializing toNetwork toLinkBroadcast d) :
    Ipv4HostMaySend cfg initializing toNetwork toLinkBroadcast d := by
  obtain ⟨x_ttl_ne, x_source_ok, x_dest_not_this_network, x_loopback_off_network,
      x_link_broadcast_ok⟩ := hview
  exact ⟨x_ttl_ne, x_source_ok, x_dest_not_this_network, x_loopback_off_network, x_link_broadcast_ok⟩

/-- The facts of `Ipv6NodeMaySend`, by name. -/
structure Ipv6NodeMaySendFields (n : Ipv6NodeAddresses) (toNetwork : Bool) (h : Ipv6Header) : Prop where
  source_ok : n.ownUnicast h.src ∨ h.src.toNat = v6Unspecified ∨
    (toNetwork = false ∧ h.src.toNat = v6Loopback)
  source_not_multicast : v6IsMulticast h.src.toNat = false
  dest_specified : h.dst.toNat ≠ v6Unspecified
  dest_scope_ok : ¬ (v6IsMulticast h.dst.toNat = true ∧ v6MulticastScope h.dst.toNat = 0)
  loopback_off_network : (toNetwork = true → h.src.toNat ≠ v6Loopback ∧ h.dst.toNat ≠ v6Loopback ∧
    (v6IsMulticast h.dst.toNat = true ∧ v6MulticastScope h.dst.toNat = 1 → n.loopback))

/-- `Ipv6NodeMaySend`, read by name. -/
theorem Ipv6NodeMaySend.fields {n : Ipv6NodeAddresses} {toNetwork : Bool} {h : Ipv6Header}
    (hview : Ipv6NodeMaySend n toNetwork h) : Ipv6NodeMaySendFields n toNetwork h := by
  obtain ⟨x_source_ok, x_source_not_multicast, x_dest_specified, x_dest_scope_ok,
      x_loopback_off_network⟩ := hview
  exact ⟨x_source_ok, x_source_not_multicast, x_dest_specified, x_dest_scope_ok, x_loopback_off_network⟩

/-- `Ipv6NodeMaySend`, from its named facts. -/
theorem Ipv6NodeMaySendFields.spec {n : Ipv6NodeAddresses} {toNetwork : Bool} {h : Ipv6Header}
    (hview : Ipv6NodeMaySendFields n toNetwork h) : Ipv6NodeMaySend n toNetwork h := by
  obtain ⟨x_source_ok, x_source_not_multicast, x_dest_specified, x_dest_scope_ok,
      x_loopback_off_network⟩ := hview
  exact ⟨x_source_ok, x_source_not_multicast, x_dest_specified, x_dest_scope_ok, x_loopback_off_network⟩

/-- The facts of the own-address branch of `Ipv4HostMaySend`'s source rule
(RFC 1122 3.2.1.3), by name. -/
structure MaySendOwnSourceFields (cfg : Ipv4HostConfig) (src : BitVec 32) : Prop where
  own : cfg.ownAddress src
  not_this_network : ¬ v4IsThisNetwork src
  not_limited_broadcast : ¬ v4IsLimitedBroadcast src
  not_directed_broadcast : ¬ cfg.directedBroadcast src
  not_multicast : ¬ v4IsMulticast src

/-- The own-address branch of `Ipv4HostMaySend`'s source rule, from its named facts. -/
theorem MaySendOwnSourceFields.spec {cfg : Ipv4HostConfig} {src : BitVec 32}
    (hview : MaySendOwnSourceFields cfg src) :
    cfg.ownAddress src ∧ ¬ v4IsThisNetwork src ∧
      ¬ v4IsLimitedBroadcast src ∧ ¬ cfg.directedBroadcast src ∧
      ¬ v4IsMulticast src := by
  obtain ⟨x_own, x_not_this_network, x_not_limited_broadcast, x_not_directed_broadcast,
      x_not_multicast⟩ := hview
  exact ⟨x_own, x_not_this_network, x_not_limited_broadcast, x_not_directed_broadcast,
      x_not_multicast⟩

/-- The facts of the reply branch `Icmp4AllowedAction` states of an Echo (RFC 792,
RFC 1122 3.2.2.6), with its witness, by name. -/
structure EchoReplyActionFields (host : Ipv4HostConfig) (specific : BitVec 32)
    (emtuS : Option Nat) (d : Ipv4Datagram) (act : Icmp4Action) : Type where
  out : Ipv4Datagram
  act_eq : act = .reply out
  may_send : Ipv4HostMaySend host false true false out
  dst_not_directed_broadcast : ¬ host.directedBroadcast out.header.dst
  reply : EchoReplyFor specific emtuS d out

/-- The reply branch of `Icmp4AllowedAction` for an Echo, from its named facts. -/
theorem EchoReplyActionFields.spec {host : Ipv4HostConfig} {specific : BitVec 32}
    {emtuS : Option Nat} {d : Ipv4Datagram} {act : Icmp4Action}
    (hview : EchoReplyActionFields host specific emtuS d act) :
    ∃ out, act = .reply out ∧ Ipv4HostMaySend host false true false out ∧
      ¬ host.directedBroadcast out.header.dst ∧ EchoReplyFor specific emtuS d out := by
  obtain ⟨x_out, x_act_eq, x_may_send, x_dst_not_directed_broadcast, x_reply⟩ := hview
  exact ⟨x_out, x_act_eq, x_may_send, x_dst_not_directed_broadcast, x_reply⟩

end FictionetSpec.Ip
