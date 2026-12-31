import IpLayer.Top.Inv.CfgFrame
import IpLayer.Top.Rfc.Hosts
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Lemmas.Setters.HostCfg
import IpLayer.Lemmas.Setters.SetGateway4Learned
import IpLayer.Lemmas.Setters.Gateway4Kept
import IpLayer.Lemmas.Setters.Recheck4Gateway
import IpLayer.Top.SameWay

/-! # `Ip.set_gateway4` on IP's invariant

The call takes the host's Redirect out, writes the IPv4 default gateway, puts back the Redirect
handed in or, with none, its own, and rechecks the owed IPv4 messages. The formal host takes the
same call (`Whole.GatewaySet4`): its route cache entries follow the gateway (`Whole.RoutesSet4`,
read off the native host in `gateway4_own` and `gateway4_learned`), and its owed messages go to
the first hops their paths have now (`Whole.Revalidated4`, `recheck4_gateway`). IP's invariant
holds after it for the configuration with the new gateway (`ipInv_gateway4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerReassemble IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame IpLayerSetters IpLayerTop

set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Ip.set_gateway4` gives, and the formal host's step by the same call. -/
structure SetGateway4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hosts : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (g : U32)
    (learned : Option Redirect4)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  set_eq : Ip.set_gateway4 mem s now g learned = ok s'
  clock : s'.host.now = s.host.now
  ident4_eq : s'.host.ident4 = s.host.ident4
  step : Whole.GatewaySet4 hosts q (RfcFormIpReading.ipGateway4 g)
    ((learned.map redirect4Fields).map RfcFormIpReading.ipTakenRedirect) q'
  inv : IpInv mem { c with gateway4 := g } e4 e6 g4 g6 s' q'

/-- IP's invariant holds after its IPv4 default gateway, last IPv4 route, Redirect held and ring
of owed messages are written, once the route cache, the Redirect and the owed messages are ones the
new gateway allows. -/
theorem ipInv_gateway4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (g : U32) (src dst : U32) (tos : U8) (set : Bool)
    (gw router : U32) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (count : ring.count = s.host.icmp.count) (most : ring.most = s.host.icmp.most) (size : ring.size = s.host.icmp.size)
    (routes : List RouteEntry) (owed' : List StackBoundary.Frame) (owes : Owes mem ring owed')
    (left : (owed'.map (·.bytes)).Sublist (q.owed.map (·.bytes)))
    (paths : PathsInv { c with gateway4 := g } (if set then some (src, dst, tos, gw) else none)
      { q.paths with routes := routes })
    (redirGateway : set = true → bcastHop4 e4 g = false ∧ bcastHop4 e4 gw = false)
    (redirStands : set = true → RedirStands { c with gateway4 := g } e4 e6 g4 g6 gw router src dst)
    (owedOk : OwedOk { c with gateway4 := g } e4 e6 g4 g6 (if set then some (src, dst, tos, gw) else none) owed') :
    IpInv mem { c with gateway4 := g } e4 e6 g4 g6
      { s with host := { s.host with
          config := { c with gateway4 := g }
          last4 := (0#u32, none)
          last4_until := core.num.U64.MAX
          redirect4_src := src
          redirect4_dst := dst
          redirect4_tos := tos
          redirect4_set := set
          redirect4_gw := gw
          redirect4_router := router
          icmp := ring } }
      { q with
          gateway4 := RfcFormIpReading.ipGateway4 g
          paths := { q.paths with routes := routes }
          owed := owed' } := by
  have ok0 := hinv.cfgOk
  have ok1 : ConfigOk { c with gateway4 := g } e4 e6 g4 g6 :=
    { mtu_ge := ok0.mtu_ge, mtu_le := ok0.mtu_le, hop_limit_pos := ok0.hop_limit_pos,
      reassembly_timeout_pos := ok0.reassembly_timeout_pos, addrs4_ok := ok0.addrs4_ok,
      addrs6_ok := ok0.addrs6_ok, groups4_ok := ok0.groups4_ok, groups6_ok := ok0.groups6_ok }
  have reasm1 := reasmInv_gateway4 mem c g e4 e6 g4 g6 hinv.reasm
  obtain rfl := hinv.cfgEq
  refine inv_frame_cfg hinv
    [.config, .last4, .last4Until, .redirect4Src, .redirect4Dst, .redirect4Tos, .redirect4Set,
      .redirect4Gw, .redirect4Router, .icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.gateway4, .paths, .owed]
    (by ip_frame_same [count, most, size]) (by ip_frame_same) ?_
  ip_frame_rest
  case base.cfgOk => exact ok1
  case base.ident4Key => exact hinv.ident4Key
  case base.owed => exact owes
  case base.waits => exact (taken_kept left).trans hinv.waits
  case base.owedOk => exact owedOk
  case base.paths => exact paths
  case base.reasm => exact reasm1
  case base.reasmV4Ok => exact v4Expirable_of_reasmInv mem _ e4 e6 g4 g6 ok1 reasm1
  case base.last4 => intro _ _ h; simp at h
  case base.last4Redir => intro _; rfl
  case base.redirGateway => exact redirGateway
  case base.redirStands => exact redirStands
  case base.pmax =>
    exact
      { payload4 := hinv.pmax.payload4
        payload6 := hinv.pmax.payload6
        mtu6_eq := hinv.pmax.mtu6_eq
        mtu6_floor := hinv.pmax.mtu6_floor
        mtu6_le := hinv.pmax.mtu6_le }
  case base.sixFit =>
    exact
      { valid := hinv.sixFit.valid
        limit := hinv.sixFit.limit
        arena := hinv.sixFit.arena
        mtu := hinv.sixFit.mtu }
  case base.addr6 => exact hinv.addr6
  case base.last6 => exact hinv.last6
  case base.anyIp => exact hinv.anyIp
  case base.expiry6Min => exact hinv.expiry6Min
  case base.expiry4Min => exact hinv.expiry4Min
  case base.dataRoom => exact hinv.dataRoom
  case base.pmtu => exact hinv.pmtu
  case base.pmtu4 => exact hinv.pmtu4
  case base.loopback => exact hinv.loopback
  case base.timeout4 => exact hinv.timeout4
  case base.timeoutHalf => exact hinv.timeoutHalf
  case base.six => exact hinv.six

/-- The recheck after the Redirect is put back: the formal host takes `Whole.GatewaySet4` with the
route cache entries `routes`, and IP's invariant holds for the configuration with the new gateway. -/
theorem set_gateway4_recheck (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {hosts : Whole.Hosts} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (configured : HostsOf hosts c₀ e4 g4 g6) (gw : GatewayOf c₀ c)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (held : ∀ f ∈ q.owed, IpLayerOwedSource.OwedSourceHeld (hostOf c e4 e6 g4 g6) f)
    (now : U64) (g : U32) (spec : Option Whole.TakenRedirect)
    (kept : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : List RouteEntry)
    (k : Gateway4Kept c e4 e6 g4 g6 s q g kept routes)
    (chosen : Whole.RoutesSet4 (hostOf { c with gateway4 := g } e4 e6 g4 g6) q
      (RfcFormIpReading.ipGateway4 g) spec routes) :
    ∃ after q', Host.revalidate_owed mem kept now .V4 = ok after ∧ after.now = s.host.now ∧
      after.ident4 = s.host.ident4 ∧
      Whole.GatewaySet4 hosts q (RfcFormIpReading.ipGateway4 g) spec q' ∧
      IpInv mem { c with gateway4 := g } e4 e6 g4 g6 { s with host := after } q' := by
  obtain ⟨src, dst, tos, set, gwy, router, keptEq⟩ := k.shape
  have routed := k.routed
  have paths := k.paths
  have redirGateway := k.redirGateway
  have redirStands := k.redirStands
  subst keptEq
  obtain ⟨s4, read4, fits4, same4⟩ := hinv.addr4
  obtain ⟨table, _, tableRead, _⟩ := hinv.memLaws.lawR4 s.host.routes4
  let kept : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with
      config := { c with gateway4 := g }
      last4 := (0#u32, none)
      last4_until := core.num.U64.MAX
      redirect4_src := src
      redirect4_dst := dst
      redirect4_tos := tos
      redirect4_set := set
      redirect4_gw := gwy
      redirect4_router := router }
  obtain ⟨after, run4, frame4, count4, most4, size4, _, owes4⟩ :=
    IpLayerDropTo.native_revalidate4_answers mem hinv.memLaws kept s4 table read4 fits4 tableRead now
      q.owed hinv.owed hinv.icmpCountHalf
  have recheck := recheck4_gateway mem hinv.memLaws kept c g e4 e6 g4 g6 (redirOf s.host) q.paths
    hinv.paths _ paths rfl read4 fits4 same4 hinv.routes4Empty routed
    (core.cmp.impls.OrdU64.max now kept.now) q.owed
    (fun _ member => IpLayerDropTo.owed_frame_form hinv.owed member) hinv.owed.sameWay hinv.owedOk held
  have hnow : hosts.now { q with gateway4 := RfcFormIpReading.ipGateway4 g } =
      hostOf { c with gateway4 := g } e4 e6 g4 g6 :=
    hostsOf_now configured (by unfold GatewayOf at gw ⊢; rw [gw]) hinv.six rfl hinv.loopback
      hinv.timeout4
  have final : after = { s.host with
      config := { c with gateway4 := g }
      last4 := (0#u32, none)
      last4_until := core.num.U64.MAX
      redirect4_src := src
      redirect4_dst := dst
      redirect4_tos := tos
      redirect4_set := set
      redirect4_gw := gwy
      redirect4_router := router
      icmp := after.icmp } := by
    rw [frame4]
  refine ⟨after,
    { q with
        gateway4 := RfcFormIpReading.ipGateway4 g
        paths := { q.paths with routes := routes }
        owed := IpLayerDropTo.nativeRechecked mem kept .V4 (core.cmp.impls.OrdU64.max now kept.now)
          q.owed },
    run4, by rw [final], by rw [final], ?_, ?_⟩
  · unfold Whole.GatewaySet4
    dsimp only
    rw [hnow]
    exact ⟨routes, _, chosen, recheck.1, rfl⟩
  · rw [final]
    exact ipInv_gateway4 mem hinv g src dst tos set gwy router after.icmp count4 most4 size4 routes _ owes4
      (IpLayerTop.recheckAll_bytes (by simp only [Option.map_eq_some_iff]; rintro _ f _ ⟨_, _, rfl⟩; rfl)) paths
      redirGateway redirStands recheck.2

/-- `Ip.set_gateway4` takes the formal host's `GatewaySet4` step and keeps the invariant for the
configuration with the new gateway, once every owed message goes from an address the host holds. -/
theorem set_gateway4_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {hosts : Whole.Hosts} {c₀ : Config} (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (configured : HostsOf hosts c₀ e4 g4 g6) (gw : GatewayOf c₀ c)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (held : ∀ f ∈ q.owed, IpLayerOwedSource.OwedSourceHeld (hostOf c e4 e6 g4 g6) f)
    (now : U64) (g : U32) (learned : Option Redirect4) :
    ∃ s' q', SetGateway4Post mem hosts c e4 e6 g4 g6 s q now g learned s' q' := by
  cases learned with
  | none =>
    obtain ⟨own, h, kept, take, keep, k⟩ := gateway4_own mem hinv now g
    obtain ⟨after, q', run, clock, ident4_eq, step, inv⟩ :=
      set_gateway4_recheck mem configured gw hinv held now g none kept _ k rfl
    exact ⟨{ s with host := after }, q',
      { set_eq := (set_gateway4_own mem s _ now g).mpr ⟨own, h, kept, take, keep, run, rfl⟩
        clock := clock
        ident4_eq := ident4_eq
        step := step
        inv := inv }⟩
  | some r =>
    obtain ⟨own, h, kept, routes, take, keep, k, chosen⟩ := gateway4_learned mem hinv now g r
    obtain ⟨after, q', run, clock, ident4_eq, step, inv⟩ :=
      set_gateway4_recheck mem configured gw hinv held now g _ kept routes k chosen
    exact ⟨{ s with host := after }, q',
      { set_eq := (set_gateway4_learned mem s _ now g r).mpr ⟨own, h, kept, take, keep, run, rfl⟩
        clock := clock
        ident4_eq := ident4_eq
        step := step
        inv := inv }⟩

end IpLayerSend
