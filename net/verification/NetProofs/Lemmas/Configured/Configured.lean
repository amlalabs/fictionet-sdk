import NetProofs.Lemmas.Configured.Ip
import NetProofs.Lemmas.Configured.Took
import NetProofs.Lemmas.Configured.Link
import NetProofs.Lemmas.Configured.SettlesRun
import NetProofs.Lemmas.Configured.SettlesDrain
import NetProofs.Lemmas.Configured.StackKeepsLink
import LinkLayer.Effect.Discovery.ReportEmpty

/-! # The stack as `net` configures it at the start

`net` makes its stack with `Stack::new` and `set_loopback`, then calls
`Stack::configure` once with no static route. After that call:

* the link facts IP's side reads hold (`configured_settles`): the link
  left by `configure`'s address calls has no IPv6 default router, reports
  an IPv6 address assigned only on an MTU of at least 1280, and the drain
  of its notices leaves IP as it is;
* IP is `Ip::build` on `Config::new(mtu)` with the loopback flag and the
  two default gateways, on the IPv4 and IPv6 addresses it holds
  (`configured_ip`);
* the IPv4 addresses `configure` took are the ones IP holds
  (`configured_took`);
* both together with the link: the link holds the directed broadcasts of
  the IPv4 addresses IP holds, related by any relation that meets the
  link's spec and follows `set_ipv4_broadcasts` (`configured_start`).

The native check is `configure_is_ip_build_on_the_held_addresses` in
`stack/src/lib.rs`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

/-- **The link facts IP's side reads.** On the link an accepted
`Stack::configure` on a new stack leaves after its address calls: its IPv6
default router is none, an IPv6 address it reports assigned means an MTU
of at least 1280, and the drain of its notices leaves IP as it is. -/
theorem configured_settles {R MB : Usize}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀))
    (_configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st)) :
    LinkSettles medium address mtu loopback sources st₀ st addrs4 n4 addrs6 n6 routing := by
  intro ip0 len4 len6 l1 host l2 bcasts count s2 l3 l4 l5 host1 i45 self1 self2 start run
  have q := quiet_of_run mtuLo mtuHi created start run
  refine ⟨fun d hd => NetTopCore.default_router_zero_of_empty l5.nd q.routers hd,
    fun a r hr => ?_, ?_⟩
  · -- Below 1280 IPv6 is disabled, and the link holds no IPv6 address.
    apply Classical.byContradiction
    intro low
    have messageMax : fictionet_layer_ip.icmp.MESSAGE_MAX.val = 1500 := by
      unfold fictionet_layer_ip.icmp.MESSAGE_MAX
      rfl
    have castVal : (UScalar.cast .U32 mtu).val = mtu.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have minMtu : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
      unfold fictionet_layer_link.nd.MIN_LINK_MTU
      rfl
    have disabled : UScalar.cast .U32 mtu < fictionet_layer_link.nd.MIN_LINK_MTU := by
      show (UScalar.cast .U32 mtu).val < fictionet_layer_link.nd.MIN_LINK_MTU.val
      omega
    rw [LinkEffect.report_none_of_empty a (q.disabled disabled)] at hr
    cases Library.ok_inj hr
  · -- On Ethernet nothing is owed up; on a bare IP link only address reports.
    have drained := run.drained
    obtain ⟨link1, now1⟩ := configure6_keeps run.configure6
    have now0 : self1.last_now = 0#u64 := now1.trans start.last_now
    cases medium with
    | Ethernet =>
      have quiet : ¬ self1.link.owed_up_len > 0#usize := by
        rw [link1]
        show ¬ l5.owed_up_len > 0#usize
        rw [q.eth rfl]
        simp
      rw [ite_eq_right quiet] at drained
      cases Library.ok_inj drained
      rfl
    | Ip =>
      obtain ⟨_, _, _, ⟨_, _, _, inv⟩, _⟩ := q.bare rfl
      split at drained
      · rw [StackEffect.drain_link_up_eq] at drained
        obtain ⟨⟨lk, ip', f⟩, loop, synced⟩ := Library.bind_ok_inv drained
        try simp only [Std.uncurry_apply_pair] at synced
        rw [sync_link_due_ip synced]
        have onL5 : self1.link = l5 := link1
        rw [onL5, now0] at loop
        have maxVal : core.num.U64.MAX.val = 2 ^ 64 - 1 :=
          LinkLayerState.u64_max_val.trans LinkLayerState.u64_max_nat
        have zero : (0#u64).val = 0 := rfl
        have clock : l5.now.val = 0 := by rw [q.now]; exact zero
        exact drain_addresses 0#u64 _ l5 self1.ip self1.link_failed _ rfl q.upStart
          (by rw [inv.due_max, maxVal]; omega) (by rw [inv.due_max, maxVal]; omega)
          (by rw [inv.arp_due_max, maxVal, zero, clock]; omega) q.up loop
      · cases Library.ok_inj drained
        rfl

/-- **IP after `net` configures its stack** is `Ip::build` on the
addresses it holds. -/
theorem configured_ip
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize) :
    ∃ s4 s6 : Slice _, s4.val = held4 st ∧ s6.val = held6 st ∧
      fictionet_layer_ip.Ip.build NetTopCore.IpMem
        (stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6)
        NetTopCore.stackIpLimits NetTopCore.stackIpArenas s4 s6
        (NetTopCore.emptySlice U32) (NetTopCore.emptySlice U128) = ok (some st.ip) :=
  configured_ip_of_link mtuLo mtuHi created configured noRoutes
    (configured_settles mtuLo mtuHi created configured)

/-- **The IPv4 addresses `configure` gave IP are the ones IP holds.** -/
theorem configured_took {R MB : Usize}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize) :
    ∃ hf, Took { st₀.ip.host with v4_len := 0#usize } (addrs4.val.take (min n4.val 8)) hf (held4 st) :=
  configured_took_of_link mtuLo mtuHi created configured noRoutes
    (configured_settles mtuLo mtuHi created configured)

/-- **The configured start.** After `Stack::new`, `set_loopback` and one
accepted `configure` with no static route: IP is `Ip::build` on the
addresses it holds; and a relation that meets the link's spec at every list
of directed broadcasts, starts at `Link::new`'s state and follows
`set_ipv4_broadcasts` relates the configured link, at the first four
directed broadcasts of the IPv4 addresses IP holds, to a log and to what
crossed, and only API calls and what went up crossed. -/
theorem configured_start
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew medium address mtu loopback sources = ok (some st₀))
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st))
    (noRoutes : routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize)
    {Rel : List _root_.Link.Bytes → LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev →
      LinkDriven.Crossed → Prop}
    (init : Rel [] st₀.link [] [])
    (meets : ∀ bc, ∃ (B U W D : Type) (r : Machines.Rfc _root_.Link.Calls.Ev B U W D),
      ∃ rd bound back backUp sized sizedDown,
      Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound back backUp
        (Rel bc) sized sizedDown)
    (broadcasts : ∀ bc {s s' l h} (bs : Slice U32), Rel bc s l h → LinkDriven.CallsOnly h →
      s.neighbours_used = 0#usize → fictionet_layer_link.Link.set_ipv4_broadcasts LinkLayerState.Mem s bs = ok s' →
      Rel ((bs.val.take (min s.broadcasts_capacity.val 4)).map LinkLayerState.bytes4) s' l h) :
    (∃ s4 s6 : Slice _, s4.val = held4 st ∧ s6.val = held6 st ∧
      fictionet_layer_ip.Ip.build NetTopCore.IpMem
        (stackIpConfigWith mtu loopback routing.gateway4 routing.gateway6)
        NetTopCore.stackIpLimits NetTopCore.stackIpArenas s4 s6
        (NetTopCore.emptySlice U32) (NetTopCore.emptySlice U128) = ok (some st.ip)) ∧
    ∃ bs l h, Directed (held4 st) bs ∧
      Rel ((bs.take 4).map LinkLayerState.bytes4) st.link l h ∧ LinkDriven.CallsOnly h := by
  refine ⟨configured_ip mtuLo mtuHi created configured noRoutes, ?_⟩
  obtain ⟨_, taken, bs, l, h, took, dir, rel, calls⟩ :=
    configured_link mtuLo mtuHi created configured init meets broadcasts
  obtain ⟨_, took'⟩ := configured_took mtuLo mtuHi created configured noRoutes
  obtain ⟨-, rfl⟩ := Took.unique took took'
  exact ⟨bs, l, h, dir, rel, calls⟩

end NetConfigured
