import NetProofs.Lemmas.Configured.Start
import NetProofs.Lemmas.Configured.Run

/-! # What IP's side of the configured start reads of the link

`LinkSettles` names the three facts about the link `Stack::configure`
leaves (`l5`, after its IPv4 and IPv6 address calls) that IP's side reads:
its IPv6 default router is none, an IPv6 address it reports assigned means
an MTU of at least 1280 (a link below that disables IPv6, RFC 8200 section
5), and draining its upward notices to IP (`drain_link_up`) leaves IP as it
is (they are address reports). The link side establishes them. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

/-- The link facts IP's side of the configured start reads, for every
decomposition of an accepted `Stack::configure` on a new stack. -/
def LinkSettles {R MB : Usize} (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (st₀ st : Stack R MB)
    (addrs4 : Std.Array Cidr4 8#usize) (n4 : Usize) (addrs6 : Std.Array Cidr6 8#usize) (n6 : Usize)
    (routing : Routing) : Prop :=
  ∀ (ip0 : StackEffect.StackIp R MB) (limits : fictionet_layer_ip.memory.Limits) (len4 len6 : Usize) (l1 : NetTopCore.ArrayLink) (host : StackHost R MB)
    (l2 : NetTopCore.ArrayLink) (bcasts : Std.Array U32 4#usize) (count : Usize) (s2 : Slice U32)
    (l3 l4 l5 : NetTopCore.ArrayLink) (host1 : StackHost R MB) (i45 : StackEffect.StackIp R MB) (self1 self2 : Stack R MB),
    StartIp medium address mtu loopback sources st₀ ip0 limits →
    ConfigureRun st₀ addrs4 n4 addrs6 n6 routing st len4 len6 l1 host l2 bcasts count s2 l3 l4 l5
      host1 i45 self1 self2 →
    (∀ d, fictionet_layer_link.nd.Nd.default_router NetTopCore.LinkMem l5.nd = ok d → d = 0#u128) ∧
    (∀ a r, fictionet_layer_link.discovery.Link.report NetTopCore.LinkMem l5 a =
      ok (some (.Assigned r)) → 1280 ≤ mtu.val) ∧
    self2.ip = self1.ip

end NetConfigured
