import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpConfigReplay

/-! # The IP half of `configure` returns

From any IP state in bounds. `IpConfigReady` is what each call of the configuration reads and
keeps: the bounds of the tables, and the control messages owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip (Cidr4 Cidr6)

open IpLayerHost IpLayerSend IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP's tables in bounds, with control messages owed that it can read back. -/
structure IpConfigReady (ip : StackDriven.IpState R MB) : Prop where
  bounds : IpLiveBounds ip 68
  owed : ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames

theorem IpTablesRead.configReady {ip : StackDriven.IpState R MB} (reads : IpTablesRead ip) : IpConfigReady ip :=
  ⟨reads.bounds, reads.owed⟩

/-- Taking the learned redirect out returns. -/
theorem IpConfigReady.take_redirect {ip : StackDriven.IpState R MB} (ready : IpConfigReady ip) (now : U64) :
    ∃ redirect, fictionet_layer_ip.Host.take_redirect4 (StackEffect.Tx.ipMem R MB) ip.host now =
      ok (redirect, { ip.host with redirect4_set := false }) := by
  unfold fictionet_layer_ip.Host.take_redirect4
  cases on : ip.host.redirect4_set with
  | false =>
    have same : ({ ip.host with redirect4_set := false } : StackHost R MB) = ip.host := by rw [← on]
    exact ⟨none, by simp [same]⟩
  | true =>
    obtain ⟨router, hop⟩ := next_hop4_for_at_total (StackEffect.Tx.ipMem R MB)
      { ip.host with redirect4_set := false } ip.host.v4.to_slice ip.host.routes4.to_slice rfl
      (by simpa [Array.to_slice, Slice.length] using ready.bounds.v4Len) rfl
      ip.host.redirect4_src ip.host.redirect4_dst ip.host.redirect4_tos now
    exact ⟨some ⟨ip.host.redirect4_src, ip.host.redirect4_dst, ip.host.redirect4_tos, ip.host.redirect4_gw, router⟩,
      by simp [hop]⟩

theorem IpConfigReady.cleared {ip : StackDriven.IpState R MB} (ready : IpConfigReady ip) :
    IpConfigReady { ip with host := { ip.host with redirect4_set := false, v4_len := 0#usize } } :=
  ⟨⟨ready.bounds.memLaws, Nat.zero_le 4, ready.bounds.v6Len, ready.bounds.routes4Len, ready.bounds.routes6Len,
    ready.bounds.sixLen, ready.bounds.mtuGe, ready.bounds.mtuLe, ready.bounds.mtu6Ge, ready.bounds.mtu6Le,
    ready.bounds.icmpCountHalf⟩, ready.owed⟩

theorem IpConfigReady.add4 {ip : StackDriven.IpState R MB} (ready : IpConfigReady ip) (cidr : Cidr4) :
    ∃ added host, fictionet_layer_ip.Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, host) ∧
      IpConfigReady { ip with host } := by
  obtain ⟨added, next, run, applied, _, bounds, ring, _⟩ := apply_add4_exact ready.bounds cidr
  have same : next = { ip with host := next.host } := by
    unfold applyIpRoutesCall at applied
    dsimp only at applied
    rw [run, Std.bind_ok] at applied
    exact (Library.ok_inj applied).symm
  refine ⟨added, next.host, run, ?_⟩
  rw [← same]
  exact ⟨bounds, by rw [ring]; exact ready.owed⟩

/-- All of IP's calls after the addresses: the routes, the new sizes, the redirect put back,
the recheck of what is owed, and the IPv6 addresses. -/
theorem IpConfigReady.rest {ip : StackDriven.IpState R MB} (ready : IpConfigReady ip) (routing : fictionet_layer_ip.given.Routing)
    (now : U64) (redirect : Option fictionet_layer_ip.Redirect4) (asked : Slice Cidr6) :
    ∃ host sized kept checked next,
      install_routes { ip.host with config := { ip.host.config with gateway4 := routing.gateway4 } } routing = ok host ∧
      fictionet_layer_ip.Ip.configured (StackEffect.Tx.ipMem R MB) { ip with host } = ok sized ∧
      fictionet_layer_ip.Host.keep_redirect4 (StackEffect.Tx.ipMem R MB) sized.host now redirect = ok kept ∧
      fictionet_layer_ip.Host.revalidate_owed (StackEffect.Tx.ipMem R MB) kept now .V4 = ok checked ∧
      fictionet_layer_ip.Ip.configure6 (StackEffect.Tx.ipMem R MB) { sized with host := checked } now asked
        routing.gateway6 = ok next := by
  obtain ⟨_, _, _, _, _, _, _, _, _, boundsRouter⟩ := apply_setRouter4_exact ready.bounds routing.gateway4
  obtain ⟨installed, run, _, boundsInstalled, _, _, _, _, ringInstalled, _⟩ :=
    apply_installRoutes_exact boundsRouter routing
  unfold applyIpRoutesCall at run
  dsimp only at run
  obtain ⟨host, installs, same⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj same
  obtain ⟨sized, sizes, _, boundsSized, _, _, _, _, _, _, _, _, ringSized, _⟩ := apply_configured_exact boundsInstalled
  obtain ⟨kept, keeps, how⟩ := keep_redirect4_answers boundsSized now redirect
  have ring : kept.icmp = sized.host.icmp := by rcases how with rfl | ⟨_, rfl⟩ <;> rfl
  obtain ⟨frames, owed⟩ := ready.owed
  have owedKept : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) kept.icmp frames := by
    rw [ring, ringSized, ringInstalled]; exact owed
  have v4Len : kept.v4_len = sized.host.v4_len := by rcases how with rfl | ⟨_, rfl⟩ <;> rfl
  obtain ⟨checked, checks, alone, count, _, _, owedChecked⟩ := IpLayerDropTo.native_revalidate4_answers
    (StackEffect.Tx.ipMem R MB) boundsSized.memLaws kept kept.v4.to_slice kept.routes4.to_slice rfl
    (by rw [v4Len]; simpa [Array.to_slice, Slice.length] using boundsSized.v4Len) rfl now frames owedKept
    (by rw [ring]; exact boundsSized.icmpCountHalf)
  have boundsChecked : IpLiveBounds ({ sized with host := checked } : StackDriven.IpState R MB) 68 := by
    have half := boundsSized.icmpCountHalf
    rw [← ring, ← count] at half
    generalize checked.icmp = after at alone half
    subst alone
    rcases how with rfl | ⟨_, rfl⟩ <;>
      exact ⟨boundsSized.memLaws, boundsSized.v4Len, boundsSized.v6Len, boundsSized.routes4Len, boundsSized.routes6Len,
        boundsSized.sixLen, boundsSized.mtuGe, boundsSized.mtuLe, boundsSized.mtu6Ge, boundsSized.mtu6Le, half⟩
  obtain ⟨next, configures, _⟩ := apply_configure6_exact boundsChecked owedChecked now asked routing.gateway6
  exact ⟨host, sized, kept, checked, next, installs, sizes, keeps, checks, configures⟩

#print axioms IpConfigReady.take_redirect
#print axioms IpConfigReady.add4
#print axioms IpConfigReady.rest

end StackGlue.Poll
