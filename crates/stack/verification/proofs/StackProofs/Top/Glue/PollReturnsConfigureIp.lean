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

/-- The clock step leaves what the configuration reads. -/
theorem IpConfigReady.set_now {ip : StackDriven.IpState R MB} {now : U64} {host : StackHost R MB} (ready : IpConfigReady ip)
    (ran : fictionet_layer_ip.Host.set_now (StackEffect.Tx.ipMem R MB) ip.host now = ok host) :
    IpConfigReady { ip with host } := by
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq _ _ _).symm.trans ran)
  exact ⟨⟨ready.bounds.memLaws, ready.bounds.v4Len, ready.bounds.v6Len, ready.bounds.routes4Len, ready.bounds.routes6Len,
    ready.bounds.sixLen, ready.bounds.mtuGe, ready.bounds.mtuLe, ready.bounds.mtu6Ge, ready.bounds.mtu6Le,
    ready.bounds.icmpCountHalf⟩, ready.owed⟩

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
    obtain ⟨_, _, _, route⟩ := route4_at_static (StackEffect.Tx.ipMem R MB) { ip.host with redirect4_set := false }
      (addresses := ip.host.v4.to_slice) (table := ip.host.routes4.to_slice) rfl
      (by simpa [Array.to_slice, Slice.length] using ready.bounds.v4Len) rfl ip.host.redirect4_dst now
    obtain ⟨routed, routes⟩ : ∃ routed, _ = ok routed := ⟨_, routes4_by_run route ip.host.redirect4_router⟩
    cases routed <;> exact ⟨_, by simp only [↓reduceIte, routes, bind_ok]; rfl⟩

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

/-- All of IP's calls after the addresses: the routes, the new sizes, the IPv4 default gateway
with the redirect put back and what is owed rechecked, and the IPv6 addresses. -/
theorem IpConfigReady.rest {ip : StackDriven.IpState R MB} (ready : IpConfigReady ip) (routing : fictionet_layer_ip.given.Routing)
    (now : U64) (redirect : Option fictionet_layer_ip.Redirect4) (asked : Slice Cidr6) :
    ∃ host sized gw next,
      install_routes ip.host now routing = ok host ∧
      fictionet_layer_ip.Ip.configured (StackEffect.Tx.ipMem R MB) { ip with host } = ok sized ∧
      fictionet_layer_ip.Ip.set_gateway4 (StackEffect.Tx.ipMem R MB) sized now routing.gateway4 redirect = ok gw ∧
      fictionet_layer_ip.Ip.configure6 (StackEffect.Tx.ipMem R MB) gw now asked routing.gateway6 = ok next := by
  obtain ⟨installed, run, _, boundsInstalled, _, _, _, _, ringInstalled, _⟩ :=
    apply_installRoutes_exact ready.bounds now routing
  unfold applyIpRoutesCall at run
  dsimp only at run
  obtain ⟨host, installs, same⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj same
  obtain ⟨sized, sizes, _, boundsSized, _, _, _, _, _, _, _, _, ringSized, _⟩ := apply_configured_exact boundsInstalled
  obtain ⟨frames, owed⟩ := ready.owed
  have owedSized : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) sized.host.icmp frames := by
    rw [ringSized, ringInstalled]; exact owed
  obtain ⟨own, takes⟩ := IpConfigReady.take_redirect ⟨boundsSized, frames, owedSized⟩ now
  let written : StackDriven.IpState R MB := { sized with host :=
    { { sized.host with redirect4_set := false } with
        config := { sized.host.config with gateway4 := routing.gateway4 },
        last4 := (0#u32, none),
        last4_until := core.num.U64.MAX } }
  have boundsWritten : IpLiveBounds written 68 :=
    ⟨boundsSized.memLaws, boundsSized.v4Len, boundsSized.v6Len, boundsSized.routes4Len, boundsSized.routes6Len,
      boundsSized.sixLen, boundsSized.mtuGe, boundsSized.mtuLe, boundsSized.mtu6Ge, boundsSized.mtu6Le,
      boundsSized.icmpCountHalf⟩
  obtain ⟨kept, keeps, how⟩ := keep_redirect4_answers boundsWritten now (redirect.or own)
  have ring : kept.icmp = sized.host.icmp := by rcases how with rfl | ⟨_, rfl⟩ <;> rfl
  have owedKept : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) kept.icmp frames := by
    rw [ring]; exact owedSized
  have v4Len : kept.v4_len = sized.host.v4_len := by rcases how with rfl | ⟨_, rfl⟩ <;> rfl
  obtain ⟨checked, checks, alone, count, _, _, owedChecked⟩ := IpLayerDropTo.native_revalidate4_answers
    (StackEffect.Tx.ipMem R MB) boundsSized.memLaws kept kept.v4.to_slice kept.routes4.to_slice rfl
    (by rw [v4Len]; simpa [Array.to_slice, Slice.length] using boundsSized.v4Len) rfl now frames owedKept
    (by rw [ring]; exact boundsSized.icmpCountHalf)
  have sets : fictionet_layer_ip.Ip.set_gateway4 (StackEffect.Tx.ipMem R MB) sized now routing.gateway4 redirect =
      ok { sized with host := checked } := by
    unfold fictionet_layer_ip.Ip.set_gateway4
    refine Library.bind_eq_ok.mpr ⟨(own, { sized.host with redirect4_set := false }), takes, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨redirect.or own, by cases redirect <;> rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨kept, keeps, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨checked, checks, ?_⟩
    rfl
  have boundsChecked : IpLiveBounds ({ sized with host := checked } : StackDriven.IpState R MB) 68 := by
    have half := boundsSized.icmpCountHalf
    rw [← ring, ← count] at half
    generalize checked.icmp = after at alone half
    subst alone
    rcases how with rfl | ⟨_, rfl⟩ <;>
      exact ⟨boundsSized.memLaws, boundsSized.v4Len, boundsSized.v6Len, boundsSized.routes4Len, boundsSized.routes6Len,
        boundsSized.sixLen, boundsSized.mtuGe, boundsSized.mtuLe, boundsSized.mtu6Ge, boundsSized.mtu6Le, half⟩
  obtain ⟨next, configures, _⟩ := apply_configure6_exact boundsChecked owedChecked now asked routing.gateway6
  exact ⟨host, sized, _, next, installs, sizes, sets, configures⟩

#print axioms IpConfigReady.take_redirect
#print axioms IpConfigReady.add4
#print axioms IpConfigReady.rest

end StackGlue.Poll
