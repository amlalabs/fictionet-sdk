import StackProofs.Lemmas.Driven.Bridges
import StackProofs.Lemmas.Driven.Vars
import StackProofs.Top.Driven.Rel
import LinkLayer.Top.Driven
import LinkLayer.Effect.New
import IpLayer.Top.Driven.Meets

/-! # The bridges of the link and IP the stack holds

The driven steps (`Step/Driven/`) are stated over any specs and relations
that meet `MeetsRfc`, and take the bridges of `Bridges.lean` they need as
hypotheses. Here the link and IP the stack holds are plugged in: for the
relations their driven theorems give (`LinkDriven.link_driven_meets_rfc`,
`IpLayerDriven.ip_driven_meets_rfc`), the link meets its spec and keeps
`AdvanceKeeps`, `LinkOwn`, `PullKeepsPlan` and `PullsEnd`, IP meets its spec and keeps `TickKeeps`,
`ExpireKeeps` and `IpOwn`, and a link header and an IP unit fit a `usize`
together (`prepare_ip_run_returns`'s `fits`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- **The link the stack holds**, for each directed-broadcast list its
spec's configuration carries: it meets `rfc/link`, `Link::advance` keeps
its relation (`AdvanceKeeps`), the relation fixes what `Own` reads of it
(`LinkOwn`), the frame it plans stays settled through the pulls
(`PullKeepsPlan`), and the notices it hands up at one time come to an end
(`PullsEnd`). -/
theorem link_bridges (config : fictionet_layer_link.memory.Config)
    (arenas : LinkLayerState.ArrayArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources) (deviceMtu : U32)
    (s₀ : LinkState)
    (start : fictionet_layer_link.Link.new LinkLayerState.Mem config arenas medium address sources
      deviceMtu = ok (some s₀)) :
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd
      (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS config.unreachable_ms
      config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces LinkLayerState.Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
        arenas.routers6)
      deviceMtu
    ∃ Rel : List _root_.Link.Bytes → LinkState → List _root_.Link.Calls.Ev → List LinkH → Prop,
      Rel [] s₀ [] [] ∧
      ∀ bc, Machines.Calls.MeetsRfc linkTakes linkApi
          (_root_.Link.Calls.rfc (LinkDriven.withBroadcasts cfg bc))
          _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
          (fun _ _ => True) (fun _ _ => True) (Rel bc)
          _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
        AdvanceKeeps (_root_.Link.Calls.rfc (LinkDriven.withBroadcasts cfg bc)) (Rel bc) ∧
        LinkOwn (_root_.Link.Calls.rfc (LinkDriven.withBroadcasts cfg bc)) (Rel bc) ∧
        PullKeepsPlan (Rel bc) ∧ PullsEnd (Rel bc) := by
  intro cfg
  obtain ⟨Rel, init, meets, adv, -, own, -, first, pulled, μ, ends⟩ :=
    LinkDriven.link_driven_meets_rfc config arenas medium address sources deviceMtu s₀ start
  refine ⟨Rel, init, fun bc => ⟨meets bc, fun now rel => adv bc now rel, ?_,
    ⟨fun {_ _ _} now {_ _ _ _} rel run owes pull => first bc now rel run owes pull,
      fun {_ _ _} now {_ _ _} rel run pull => pulled bc now rel run pull⟩,
    ⟨μ, fun {_ _ _} now {_ _} rel run => ends bc now rel run⟩⟩⟩
  refine { now := fun rel => (own bc rel).1, fixed := fun rel rel' => ?_ }
  obtain ⟨-, m, d⟩ := own bc rel
  obtain ⟨-, m', d'⟩ := own bc rel'
  refine ⟨m'.trans m.symm, fun hip => ?_⟩
  have hmed : medium = .Ip := m.symm.trans hip
  exact ⟨(d' hmed).1.trans (d hmed).1.symm, (d' hmed).2.trans (d hmed).2.symm⟩

/-- **A link header and an IP unit fit a `usize` together**: the link
`Link::new` built has a device MTU of at most 65535 octets. -/
theorem link_ip_fit (config : fictionet_layer_link.memory.Config)
    (arenas : LinkLayerState.ArrayArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources) (deviceMtu : U32)
    (s₀ : LinkState)
    (start : fictionet_layer_link.Link.new LinkLayerState.Mem config arenas medium address sources
      deviceMtu = ok (some s₀)) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu + RfcFormIpReading.ipMaxPacketLen ≤ Usize.max := by
  obtain ⟨-, le⟩ := LinkEffect.link_new_device_mtu LinkLayerState.Mem config arenas medium address
    sources deviceMtu s₀ start
  unfold _root_.Link.Calls.linkMaxFrameFor RfcFormIpReading.ipMaxPacketLen
  have : (4294967295 : Nat) ≤ Usize.max := by scalar_tac
  omega

/-- **The IP the stack holds**: it meets `rfc/ip`; `Host::path_mtu_clock`
and `Ip::expire` keep its relation (`TickKeeps`, `ExpireKeeps`); and the
relation fixes what `Own` reads of it (`IpOwn`). -/
theorem ip_bridges (config : fictionet_layer_ip.Config) (limits : fictionet_layer_ip.memory.Limits)
    (arenas : fictionet_layer_ip.memory.Arenas (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize) (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize) (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
      (Std.Array U8 R) (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
      (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
      (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128) (s₀ : (IpState R MB))
    (start : fictionet_layer_ip.Ip.build (ipMem R MB) config limits arenas addrs4 addrs6 groups4 groups6 =
      ok (some s₀)) :
    let r := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms config.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    ∃ Rel : (IpState R MB) → List FictionetSpec.Ip.Host.Whole.Ev →
        List (IpEv RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer) → Prop,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc (ipTakes R MB)
        ({ call := fun s now qy => match qy with
             | .maxSizes q => do
                 let x ← fictionet_layer_ip.Ip.max_sizes4 (ipMem R MB) s now q
                 ok (RfcFormIpReading.IpAnswer.sizes x, s)
             | .pathTooBig t => do
                 let s' ← fictionet_layer_ip.Ip.path_too_big (ipMem R MB) s now t
                 ok (RfcFormIpReading.IpAnswer.taken, s')
           admits := fun _ _ => True } :
          Machines.Calls.Api (IpState R MB) RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer)
        r RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp Rel (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) ∧
      TickKeeps r Rel ∧ ExpireKeeps r Rel ∧ IpOwn r Rel := by
  intro r
  obtain ⟨Rel, init, meets, tick, expire, own⟩ :=
    IpLayerDriven.ip_driven_meets_rfc (ipMem R MB) (ipMem_laws (R := R) (MB := MB)).law4 (ipMem_laws (R := R) (MB := MB)).law6 (ipMem_laws (R := R) (MB := MB)).lawR4
      (ipMem_laws (R := R) (MB := MB)).lawR6 (ipMem_laws (R := R) (MB := MB)).lawSl (ipMem_laws (R := R) (MB := MB)).lawRe (ipMem_laws (R := R) (MB := MB)).lawM (ipMem_laws (R := R) (MB := MB)).lawB
      (ipMem_laws (R := R) (MB := MB)).lawP4 (ipMem_laws (R := R) (MB := MB)).lawP6 config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  refine ⟨Rel, init, meets, fun now _ rel run => tick now rel run,
    fun now rel le => expire now rel le, ?_⟩
  exact { now := fun rel => (own rel).1, mtu := fun rel rel' => by rw [(own rel').2, (own rel).2] }

end StackDriven
