import NetProofs.Lemmas.Configured.Start
import NetProofs.Lemmas.Configured.Run
import NetProofs.Lemmas.Configured.Loop1
import NetProofs.Lemmas.Configured.Configure6
import NetProofs.Lemmas.Configured.Cleared
import NetProofs.Lemmas.Configured.Checks
import IpLayer.Effect.AddrsValid
import IpLayer.Lemmas.Build.Gateways
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.InstallRoutes

/-! # IP after `Stack::configure` is `Ip::build` on the addresses it holds

From the calls of an accepted `Stack::configure` (`ConfigureRun`) on the
stack `Stack::new` made (`StartIp`), and three facts about the link those
calls leave (its default router is none while none is configured, an IPv6
address it reports assigned means an MTU of at least 1280, the drain of its
notices leaves IP as it is), IP is `Ip::build` on `Config::new(mtu)` with the
loopback flag and the two gateways, the IPv4 and IPv6 addresses IP holds,
and no group.

The proof: `Stack::configure` takes each IPv4 address through `Host::add4`
(`Took`), and `configure6` each IPv6 address the link reports assigned
through `Host::add6`; refusals leave the host as it was, so IP holds the
addresses taken. `Ip::build` adds exactly those, each taken, on a host with
the same tables (`TookAll.transfer`); the gateways and `Ip::configured`
write fields no add reads. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem take_length_le_max {α : Type} {n : Usize} (a : Std.Array α n) (k : Nat) :
    (a.val.take k).length ≤ Usize.max := by
  have := List.length_take_le k a.val
  have := a.property
  scalar_tac

private theorem mtu6_val {R MB : Usize} {h : StackHost R MB} {m : Usize} (run : Host.mtu6 (StackEffect.stackMem R MB) h = ok m) :
    m.val = IpLayerPmtu.hostMtu6 h := by
  obtain ⟨m', run', value⟩ := IpLayerPmtu.host_mtu6_spec (StackEffect.stackMem R MB) h
  rw [run', ok.injEq] at run
  rw [← run]
  exact value

private theorem no_addrs6 : (Array.to_slice (Std.Array.empty Cidr6)).val = [] :=
  List.eq_nil_of_length_eq_zero (by rw [Std.Array.val_to_slice, Std.Array.length_eq]; simp)

/-- IP after an accepted `Stack::configure` on a new stack, given the three
link facts. -/
theorem ip_of_run {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize} {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} {ip0 : NetTopCore.ArrayIp R MB}
    {len4 len6 : Usize} {l1 : NetTopCore.ArrayLink} {host : StackHost R MB} {l2 : NetTopCore.ArrayLink}
    {bcasts : Std.Array U32 4#usize} {count : Usize} {s2 : Slice U32} {l3 l4 l5 : NetTopCore.ArrayLink}
    {host1 : StackHost R MB} {i45 : NetTopCore.ArrayIp R MB} {self1 self2 : Stack R MB}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (start : StartIp medium address mtu loopback sources st₀ ip0 limits)
    (run : ConfigureRun st₀ addrs4 n4 addrs6 n6 routing st len4 len6 l1 host l2 bcasts count s2
      l3 l4 l5 host1 i45 self1 self2)
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize)
    (router : routing.gateway6 = 0#u128 → ∀ d,
      fictionet_layer_link.nd.Nd.default_router NetTopCore.LinkMem l5.nd = ok d → d = 0#u128)
    (assigned : ∀ a r, fictionet_layer_link.discovery.Link.report NetTopCore.LinkMem l5 a =
      ok (some (.Assigned r)) → 1280 ≤ mtu.val)
    (drained : self2.ip = self1.ip) :
    ∃ s4 s6 : Slice _, s4.val = held4 st ∧ s6.val = held6 st ∧
      StackDifftest.configuredIpLimits R MB = ok limits ∧
      Ip.build (NetTopCore.IpMem R MB)
        (stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6)
        limits (NetTopCore.stackIpArenas R MB) s4 s6
        (NetTopCore.emptySlice U32) (NetTopCore.emptySlice U128) = ok (some st.ip) := by
  have loop1 := run.loop1
  have routes := run.routes
  have configured := run.configured
  have configure6 := run.configure6
  /- IP at the start: `Ip::configured` on `ip0` -/
  obtain ⟨w0, r0⟩ := IpEffect.configured_to_run _ _ _ start.configured
  have e0 := r0.outEq
  generalize st₀.ip = I0 at e0 loop1 configured
  subst e0
  /- The IPv4 addresses -/
  have len8 : len4.val ≤ 8 := by rw [StackEffect.address_count_val run.count4]; omega
  obtain ⟨taken, took⟩ := configure_loop1_took0 len8 loop1
  have all4 := took.tookAll
  obtain ⟨v4f, n4f, frame4⟩ := all4.frame_exists
  subst frame4
  /- The routes: none -/
  have e1 := StackEffect.install_routes_empty_out routes noRoutes.1 noRoutes.2
    start.routes4_len start.routes6_len rfl rfl rfl rfl
  subst e1
  /- `Ip::configured` -/
  obtain ⟨w45, r45⟩ := IpEffect.configured_to_run _ _ _ configured
  have e45 := r45.outEq
  subst e45
  /- `configure6` -/
  obtain ⟨l6, h6, gw, all6, reported, gwne, gw0, ipEq, -, -⟩ :=
    configure6_took configure6 start.icmp_len
  have hgw : gw = routing.gateway6 := by
    by_cases hg : routing.gateway6 = 0#u128
    · rw [hg]
      exact router hg gw (gw0 hg)
    · exact gwne hg
  subst hgw
  obtain ⟨v6f, n6f, frame6⟩ := all6.frame_exists
  subst frame6
  /- The drain and `sync_link_due` leave IP -/
  have hst : st.ip = self1.ip := by
    have hs := run.synced
    rw [StackEffect.sync_link_due_eq] at hs
    split at hs
    · exact (congrArg Stack.ip (Result.ok_injective hs)).symm.trans drained
    · exact (congrArg Stack.ip (Result.ok_injective hs)).symm.trans drained
  have stIp := hst.trans ipEq
  /- The addresses IP holds -/
  have hhost : v4f.val.take n4f.val = taken := by
    have held := all4.held
    exact held.trans (by show List.take 0 _ ++ taken = taken; rw [List.take_zero, List.nil_append])
  have hl6 : v6f.val.take n6f.val = l6 := by
    have held := all6.held
    exact held.trans (by show List.take 0 _ ++ l6 = l6; rw [List.take_zero, List.nil_append])
  have held4eq : held4 st = taken := by
    unfold held4
    rw [stIp]
    exact hhost
  have held6eq : held6 st = l6 := by
    unfold held6
    rw [stIp]
    exact hl6
  have bound4 : (held4 st).length ≤ Usize.max := by
    rw [held4eq, ← hhost]
    exact take_length_le_max v4f n4f.val
  have bound6 : (held6 st).length ≤ Usize.max := by
    rw [held6eq, ← hl6]
    exact take_length_le_max v6f n6f.val
  refine ⟨Slice.from (held4 st) bound4, Slice.from (held6 st) bound6, ?_⟩
  refine And.intro (Slice.from_val _ _) (And.intro (Slice.from_val _ _) (And.intro start.computedLimits ?_))
  generalize hs4 : Slice.from (held4 st) bound4 = s4
  generalize hs6 : Slice.from (held6 st) bound6 = s6
  have hs4v : s4.val = taken := by rw [← hs4, Slice.from_val, held4eq]
  have hs6v : s6.val = l6 := by rw [← hs6, Slice.from_val, held6eq]
  /- `Ip::build`'s layer: `Ip::new` with the gateways -/
  have new0 := start.new
  rw [← start.config] at new0
  have newB := IpLayerBuild.ip_new_with_gateways (NetTopCore.IpMem R MB) ip0.host.config _ _ ip0
    routing.gateway4 routing.gateway6 new0
  have hcfgB : stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6 =
      { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 } := by
    rw [start.config]
    rfl
  have newB' : Ip.new (NetTopCore.IpMem R MB) (stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6)
      limits (NetTopCore.stackIpArenas R MB) = ok (some { ip0 with host := { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 } } }) := by
    rw [hcfgB]
    exact newB
  /- The addresses, on `Ip::build`'s host -/
  have all4B := all4.transfer
    { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 } }
    rfl start.v4_len rfl
  have run4 := TookAll.buildRun ip0 s4 _ 0#usize _ _ rfl (by simp)
    (by rw [hs4v, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]; exact all4B)
  have all6B := all6.transfer
    { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 }, v4 := v4f, v4_len := n4f }
    rfl start.v6_len rfl
  have run6 := TookAll6.buildRun ip0 s6 _ 0#usize _ _ rfl (by simp)
    (by rw [hs6v, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]; exact all6B)
  /- The checks -/
  obtain ⟨lay, hlay⟩ : ∃ lay, fictionet_layer_ip.memory.layout limits = ok lay := by
    cases (IpEffect.ip_new_effect (NetTopCore.IpMem R MB) _ _ _ _).mp newB' with
    | created _ layoutCall _ _ _ _ _ _ => exact ⟨_, layoutCall⟩
  obtain ⟨cw, checks⟩ := build_checks loopback routing.gateway4 routing.gateway6 s6 mtuLo
    (fun he => by
      rw [hs6v] at he
      obtain ⟨e, he'⟩ := List.exists_mem_of_ne_nil l6 he
      obtain ⟨r, hr⟩ := reported e he'
      exact assigned _ _ hr) start hlay
  /- The addresses pass `Ip::addrs_valid` -/
  have four : Ip.addrs_valid (NetTopCore.IpMem R MB) s4 (Array.to_slice (Std.Array.empty Cidr6)) = ok true := by
    by_cases ht : taken = []
    · exact IpEffect.addrs_valid_nil _ s4 _ (by rw [hs4v, ht]) no_addrs6
    · obtain ⟨s, hs, hv⟩ := all4.valid ht
      have same : s = s4 := Slice.ext _ _ (hs.trans (hhost.trans hs4v.symm))
      rw [← same]
      exact hv
  have valid := IpEffect.addrs_valid_of_parts (NetTopCore.IpMem R MB) s4 _ s6 no_addrs6 four
    (fun e he => all6.valid e (by rw [hs6v] at he; exact he))
  /- `Ip::configured` on `Ip::build`'s layer -/
  obtain ⟨-, -, cleared45⟩ := configured_cleared r45
  obtain ⟨cleared2, fill2, val2⟩ := fill_pmtu4 ip0.host.pmtu4
  have same2 : cleared2 = w45.cleared := Slice.ext _ _ (by rw [val2, cleared45])
  rw [same2] at fill2
  have hpm : LinkLayerState.arrayMutBack ip0.host.pmtu4 w45.cleared = w45.back w45.cleared := by
    apply Std.Array.ext
    rw [configured_pmtu4 r45, LinkLayerState.arrayMutBack_val _ _
      (by rw [cleared45, List.length_replicate]; rfl), cleared45]
  obtain ⟨m1, hm1, hv1⟩ := IpLayerPmtu.host_mtu6_spec (NetTopCore.IpMem R MB)
    (IpEffect.clearedHost
      { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 }, v4 := v4f, v4_len := n4f, v6 := v6f, v6_len := n6f }
      (LinkLayerState.arrayMutBack ip0.host.pmtu4 w45.cleared))
  have mtu6B : m1 = w45.mtu6 := UScalar.eq_of_val_eq (hv1.trans (mtu6_val r45.mtu6Call).symm)
  rw [mtu6B] at hm1
  have configuredB := IpEffect.configured_of_run (NetTopCore.IpMem R MB)
    { ip0 with host := { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 }, v4 := v4f, v4_len := n4f, v6 := v6f, v6_len := n6f } }
    st.ip
    (w := { w45 with slots := ip0.host.pmtu4.to_slice, back := LinkLayerState.arrayMutBack ip0.host.pmtu4 })
    { cacheMut := rfl
      cacheFill := fill2
      payload4Call := r45.payload4Call
      mtu6Call := hm1
      payload6Call := r45.payload6Call
      outEq := stIp.trans (congrArg (fun pm => ({ ({ ip0 with host := { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 }, v4 := v4f, v4_len := n4f, v6 := v6f, v6_len := n6f } } : NetTopCore.ArrayIp R MB) with host := { IpEffect.clearedHost ({ ip0 with host := { ip0.host with config := { ip0.host.config with gateway4 := routing.gateway4, gateway6 := routing.gateway6 }, v4 := v4f, v4_len := n4f, v6 := v6f, v6_len := n6f } } : NetTopCore.ArrayIp R MB).host pm with payload_max := (w45.p4, w45.p6) } } : NetTopCore.ArrayIp R MB)) hpm.symm) }
  /- `Ip::build` -/
  have hempty : ∀ α : Type, Slice.len (NetTopCore.emptySlice α) = 0#usize := fun α =>
    UScalar.eq_of_val_eq (by simp [NetTopCore.emptySlice, Slice.len])
  exact IpEffect.ip_build_of_run _ _ _ _ _ _ _ _ _
    (.built checks valid newB' run4 run6 (.done (by simp [hempty])) (.done (by simp [hempty]))
      configuredB)

end NetConfigured
