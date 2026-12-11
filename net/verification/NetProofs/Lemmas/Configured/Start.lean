import NetProofs.Lemmas.Configured.StartState
import NetProofs.Lemmas.Configured.ConstructorReadback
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
    (_ : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀)) :
    ∃ ip0 limits, StartIp medium address mtu loopback sources st₀ ip0 limits := by
  obtain ⟨before, create, finish⟩ := NetTopCore.netStackNew_loopback created
  subst st₀
  obtain ⟨link, now, ip, rest⟩ :=
    NetTopCore.stack_new_readback_parts medium address mtu sources before create
  obtain ⟨limits, computed, fits, rest⟩ := rest
  obtain ⟨messageFits, formed, configured, limitsValid⟩ := rest
  obtain ⟨v4, v6, cfg, icmp, r4, r6, -, -, -, -⟩ := NetTopCore.ip_new_initial_fields mtu ip formed
  have form := IpLayerBuild.ip_new_with_loopback (StackEffect.stackMem R MB) (NetTopCore.stackIpConfig mtu false)
    limits (StackEffect.stackIpArenas R MB) ip loopback formed
  have same : { NetTopCore.stackIpConfig mtu false with loopback } = NetTopCore.stackIpConfig mtu loopback := rfl
  rw [same] at form
  refine ⟨IpLayerBuild.withLoopback ip loopback, limits,
    { computedLimits := computed
      limitsValid := limitsValid
      reassembles := fits
      messageFits := messageFits
      new := form
      configured := IpLayerBuild.ip_configured_with_loopback (StackEffect.stackMem R MB) ip before.ip loopback configured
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
