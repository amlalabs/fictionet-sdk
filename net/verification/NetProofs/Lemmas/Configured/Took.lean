import NetProofs.Lemmas.Configured.Start
import NetProofs.Lemmas.Configured.TookRun
import NetProofs.Lemmas.Configured.Run
import NetProofs.Lemmas.Configured.Loop1
import NetProofs.Lemmas.Configured.Configure6
import NetProofs.Lemmas.Configured.Settles
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.InstallRoutes

/-! # The IPv4 addresses `Stack::configure` gave IP are the ones IP holds

`Stack::configure`'s first loop hands each of the first `min(n4, 8)` IPv4
addresses in turn to `Host::add4` on IP's host, its table length set to 0
(`Took`). The addresses it took are the ones IP holds after the call
(`held4`): nothing later in `configure` writes IP's IPv4 table. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

/-- The addresses `Stack::configure`'s first loop gave IP are the ones IP
holds, given the link facts `LinkSettles`. -/
theorem configured_took_of_link {R MB : Usize}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize)
    (link : LinkSettles medium address mtu loopback sources st₀ st addrs4 n4 addrs6 n6 routing) :
    ∃ hf, Took { st₀.ip.host with v4_len := 0#usize } (addrs4.val.take (min n4.val 8)) hf (held4 st) := by
  obtain ⟨ip0, start⟩ := start_ip mtuLo mtuHi created
  obtain ⟨len4, len6, l1, host, l2, bcasts, count, s2, l3, l4, l5, host1, i45, self1, self2, run⟩ :=
    configure_run configured
  obtain ⟨-, -, drained⟩ := link ip0 len4 len6 l1 host l2 bcasts count s2 l3 l4 l5 host1 i45
    self1 self2 start run
  rw [← StackEffect.address_count_val run.count4]
  exact ⟨host, took_of_run start run noRoutes drained⟩

end NetConfigured
