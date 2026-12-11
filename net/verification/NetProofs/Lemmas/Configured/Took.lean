import NetProofs.Lemmas.Configured.Start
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

/-- On the calls of an accepted `Stack::configure` whose drain of the link's
notices leaves IP as it is, the addresses the IPv4 loop took are those IP
holds after. -/
theorem took_of_run {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits} {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize} {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} {ip0 : StackEffect.StackIp R MB}
    {len4 len6 : Usize} {l1 : NetTopCore.ArrayLink} {host : StackHost R MB} {l2 : NetTopCore.ArrayLink}
    {bcasts : Std.Array U32 4#usize} {count : Usize} {s2 : Slice U32} {l3 l4 l5 : NetTopCore.ArrayLink}
    {host1 : StackHost R MB} {i45 : StackEffect.StackIp R MB} {self1 self2 : Stack R MB}
    (start : StartIp medium address mtu loopback sources st₀ ip0 limits)
    (run : ConfigureRun st₀ addrs4 n4 addrs6 n6 routing st len4 len6 l1 host l2 bcasts count s2
      l3 l4 l5 host1 i45 self1 self2)
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize)
    (drained : self2.ip = self1.ip) :
    Took { st₀.ip.host with v4_len := 0#usize } (addrs4.val.take len4.val) host (held4 st) := by
  have loop1 := run.loop1
  have routes := run.routes
  have configured := run.configured
  have configure6 := run.configure6
  have len8 : len4.val ≤ 8 := by rw [StackEffect.address_count_val run.count4]; omega
  obtain ⟨taken, took⟩ := configure_loop1_took0 len8 loop1
  suffices same : held4 st = taken by
    rw [same]
    exact took
  obtain ⟨w0, r0⟩ := IpEffect.configured_to_run _ _ _ start.configured
  have e0 := r0.outEq
  generalize st₀.ip = I0 at e0 took configured
  subst e0
  have all4 := took.tookAll
  obtain ⟨v4f, n4f, frame4⟩ := all4.frame_exists
  subst frame4
  have e1 := StackEffect.install_routes_empty_out routes noRoutes.1 noRoutes.2
    start.routes4_len start.routes6_len rfl rfl rfl rfl
  subst e1
  obtain ⟨w45, r45⟩ := IpEffect.configured_to_run _ _ _ configured
  have e45 := r45.outEq
  subst e45
  obtain ⟨l6, h6, gw, all6, -, -, -, ipEq, -, -⟩ := configure6_took configure6 start.icmp_len
  obtain ⟨v6f, n6f, frame6⟩ := all6.frame_exists
  subst frame6
  have hst : st.ip = self1.ip := by
    have hs := run.synced
    rw [StackEffect.sync_link_due_eq] at hs
    split at hs
    · exact (congrArg Stack.ip (Result.ok_injective hs)).symm.trans drained
    · exact (congrArg Stack.ip (Result.ok_injective hs)).symm.trans drained
  have hhost : v4f.val.take n4f.val = taken := by
    have held := all4.held
    exact held.trans (by show List.take 0 _ ++ taken = taken; rw [List.take_zero, List.nil_append])
  unfold held4
  rw [hst.trans ipEq]
  exact hhost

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
