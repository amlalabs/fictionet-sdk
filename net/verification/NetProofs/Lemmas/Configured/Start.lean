import NetProofs.Lemmas.Configured.Defs
import NetProofs.Lemmas.Configured.LinkInitialFields
import StackProofs.Lemmas.IpLimits

/-! # The stack `net` configures: IP at the start

`net` makes its stack with `Stack::new` and `set_loopback`
(`NetTopCore.netStackNew`). IP is then `Ip::new` on `Config::new(mtu)` with
the loopback flag, finished by `Ip::configured`: no address, no route, no
ICMP message owed. The link is `Link::new`'s, at time 0. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- What `Stack::new` and `set_loopback` leave, by name: IP made by
`Ip::new` (`ip0`) and finished by `Ip::configured`. -/
structure StartIp {R MB : Usize} (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources)
    (st₀ : Stack R MB) (ip0 : StackEffect.StackIp R MB)
    (limits : fictionet_layer_ip.memory.Limits) : Prop where
  computedLimits : StackDifftest.configuredIpLimits R MB = ok limits
  new : fictionet_layer_ip.Ip.new (StackEffect.stackMem R MB) (NetTopCore.stackIpConfig mtu loopback)
    limits (StackEffect.stackIpArenas R MB) = ok (some ip0)
  configured : fictionet_layer_ip.Ip.configured (StackEffect.stackMem R MB) ip0 = ok st₀.ip
  v4_len : ip0.host.v4_len = 0#usize
  v6_len : ip0.host.v6_len = 0#usize
  config : ip0.host.config = NetTopCore.stackIpConfig mtu loopback
  icmp_len : ip0.host.icmp.len = 0#usize
  routes4_len : ip0.host.routes4_len = 0#usize
  routes6_len : ip0.host.routes6_len = 0#usize
  last_now : st₀.last_now = 0#u64
  link : ∃ arenas,
    fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
      ok arenas ∧
    fictionet_layer_link.Link.new NetTopCore.LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources (UScalar.cast .U32 mtu) = ok (some st₀.link)

theorem start_ip {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ : Stack}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew medium address mtu loopback sources = ok (some st₀)) :
    ∃ ip0, StartIp medium address mtu loopback sources st₀ ip0 := by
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
