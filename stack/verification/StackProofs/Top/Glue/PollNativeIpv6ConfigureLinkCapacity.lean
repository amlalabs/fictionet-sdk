import StackProofs.Top.Glue.PollNativeIpv6StaticInstall
import StackProofs.Top.Glue.PollNativeIpv6ConfigureContrast

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open fictionet_interface_packets
open LinkLayerState LinkLayerNdCore LinkLayerBareIp
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A fresh bare-IP 1500-byte stack accepts five distinct static IPv6 CIDRs.
The native Link owns the first four in request order. The staged IP table
contains all five CIDRs with no assignment notice consumed. -/
theorem native_1500_configure_five_static_ipv6
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : U64) :
    ∃ before after : Stack 7172#usize 6000#usize,
      Stack.new 7172#usize 6000#usize .Ip (Array.repeat 6#usize 0#u8) 1500#usize sources ipv4Ids now =
        ok (some before) ∧
      NativeIpv6OnlyConfigure before after fiveStaticIpv6Table 5#usize ∧
      nativeLinkOwnAddresses after.link = [2#u128, 3#u128, 4#u128, 5#u128] ∧
      (∀ i < after.link.nd.own_len.val, ∀ entry, after.link.nd.own.val[i]? = some entry →
        OwnAssignedFacts entry) ∧
      discovery.Link.request linkMem after.link before.last_now (.Install 6#u128 false none none) =
        ok after.link := by
  let mac := Array.repeat 6#usize 0#u8
  obtain ⟨before, started⟩ := standard_stack_constructor .Ip mac (mtu := 1500#usize) (by decide) (by decide) sources ipv4Ids now rfl
  have fresh := native_contrast_fresh_stack sources ipv4Ids now 1500#usize (by decide) started
  obtain ⟨⟨arenas, link, _, linkNew, linkEq⟩, _⟩ :=
    stack_new_initial_parts .Ip mac 1500#usize sources ipv4Ids now before started
  obtain ⟨_, _, _, advance⟩ :=
    bareIpConfigBundlePack_of_new memory.Config.DEFAULT arenas mac sources _ link linkNew
  obtain ⟨_, silent⟩ := advance now
  obtain ⟨⟨_, live⟩, -⟩ := silent.rel
  have reached := linkEq.symm ▸ live.inv
  obtain ⟨written, _, install, inv, owned, fullStutter⟩ :=
    bareIp_five_static_ipv6_install reached before.last_now (by rw [fresh.linkMtu]; decide) fresh.noLink6
  obtain ⟨retained, retain, linkRetained⟩ :=
    empty_link6_configure_withdraw before.link fresh.noLink6 fiveStaticIpv6Table before.last_now 5#usize
  obtain ⟨after, configured, afterLink⟩ :=
    native_configure_ipv6_only before fiveStaticIpv6Table 5#usize (by decide) fiveStaticIpv6Table_valid
      fresh.noLink4 fresh.noIp4 fresh.gateway4 fresh.noBroadcasts fresh.noRoutes fresh.bounds fresh.owed fresh.noSix
      ⟨retained, retain, by rw [linkRetained]; exact install⟩
  refine ⟨before, after, started, configured, ?_⟩
  rw [afterLink]
  exact ⟨owned, inv.own_assigned, fullStutter⟩

#print axioms native_1500_configure_five_static_ipv6

end StackGlue.Poll
