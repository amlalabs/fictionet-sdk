import NetProofs.Lemmas.Configured.IpOfRun
import NetProofs.Lemmas.Configured.Settles

/-! # IP after `net` configures its stack is `Ip::build` on the addresses it holds

`net` makes its stack with `Stack::new` and `set_loopback`, then calls
`Stack::configure` once with no static route. IP is then `Ip::build` on
`Config::new(mtu)` with the loopback flag and the two default gateways,
the IPv4 and IPv6 addresses IP holds (`held4`, `held6`), and no group: the
native check is `configure_is_ip_build_on_the_held_addresses` in
`stack/src/lib.rs`. Given the link facts `LinkSettles`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

theorem configured_ip_of_link {R MB : Usize}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize)
    (link : LinkSettles medium address mtu loopback sources st₀ st addrs4 n4 addrs6 n6 routing) :
    ∃ limits : fictionet_layer_ip.memory.Limits,
      ∃ s4 s6 : Slice _, s4.val = held4 st ∧ s6.val = held6 st ∧
      StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.Ip.build (NetTopCore.IpMem R MB)
        (stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6)
        limits (NetTopCore.stackIpArenas R MB) s4 s6
        (NetTopCore.emptySlice U32) (NetTopCore.emptySlice U128) = ok (some st.ip) := by
  obtain ⟨ip0, limits, start⟩ := start_ip mtuLo created
  obtain ⟨len4, len6, l1, host, l2, bcasts, count, s2, l3, l4, l5, host1, i45, self1, self2, run⟩ :=
    configure_run configured
  obtain ⟨router, assigned, drained⟩ := link ip0 limits len4 len6 l1 host l2 bcasts count s2 l3 l4 l5 host1 i45
    self1 self2 start run
  exact ⟨limits, ip_of_run mtuLo start run noRoutes (fun _ => router) assigned drained⟩

end NetConfigured
