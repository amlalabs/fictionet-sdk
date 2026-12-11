import NetProofs.Lemmas.Configured.Defs
import NetProofs.Lemmas.Configured.StartState
import NetProofs.Lemmas.TopCore
import IpLayer.Lemmas.Build.Loopback

/-! # The stack `net` configures: IP at the start

`net` makes its stack with `Stack::new` and `set_loopback`
(`NetTopCore.netStackNew`). IP is then `Ip::new` on `Config::new(mtu)` with
the loopback flag, finished by `Ip::configured`: no address, no route, no
ICMP message owed. The link is `Link::new`'s, at time 0. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

theorem start_ip {R MB : Usize} {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ : Stack R MB}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀)) :
    ∃ ip0 limits, StartIp medium address mtu loopback sources st₀ ip0 limits := by
  unfold NetTopCore.netStackNew at created
  obtain ⟨made, create, finish⟩ := Library.bind_ok_inv created
  cases made with
  | none => simp at finish
  | some before =>
    dsimp only at finish
    rw [StackEffect.set_loopback_eq, Std.bind_ok, Result.ok.injEq, Option.some.injEq] at finish
    subst st₀
    obtain ⟨link, -, now, ip, formed, configured⟩ :=
      NetTopCore.stack_new_parts medium address mtu sources before mtuLo mtuHi create
    obtain ⟨v4, v6, cfg, icmp, r4, r6, -, -, -, -⟩ := NetTopCore.ip_new_initial_fields mtu ip formed
    have form := IpLayerBuild.ip_new_with_loopback NetTopCore.IpMem (NetTopCore.stackIpConfig mtu false)
      NetTopCore.stackIpLimits NetTopCore.stackIpArenas ip loopback formed
    have same : { NetTopCore.stackIpConfig mtu false with loopback } = NetTopCore.stackIpConfig mtu loopback := rfl
    rw [same] at form
    refine ⟨IpLayerBuild.withLoopback ip loopback,
      { new := form
        configured := IpLayerBuild.ip_configured_with_loopback NetTopCore.IpMem ip before.ip loopback configured
        v4_len := v4
        v6_len := v6
        config := ?_
        icmp_len := icmp
        routes4_len := r4
        routes6_len := r6
        last_now := now
        link := link }⟩
    show { ip.host.config with loopback } = _
    rw [cfg]
    rfl

end NetConfigured
