import IpLayer.Top.Inv.CfgFrame
import IpLayer.Lemmas.Host.OwedKept
import IpLayer.Lemmas.Setters.HostCfg
import IpLayer.Step.DropTo

/-! # `Ip.set_any_ip` on IP's invariant

The call changes one setting and rechecks the owed messages. With no static route no address is
taken in under `any_ip`, so once every owed message goes from an address the host holds
(`OwedSourceHeld`) the recheck leaves them all, and the formal host takes the same call
(`Ev.setAnyIp`), which changes only its `any_ip`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerReassemble IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame IpLayerSetters

set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Ip.set_any_ip` gives, and the formal host's step by the same call. -/
structure SetAnyIpPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (on : Bool)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  set_eq : Ip.set_any_ip mem s now on = ok s'
  clock : s'.host.now = s.host.now
  ident4_eq : s'.host.ident4 = s.host.ident4
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setAnyIp on) q'
  inv : IpInv mem { c with any_ip := on } e4 e6 g4 g6 s' q'

/-- What the messages owed are does not read `any_ip`. -/
private theorem owedOk_anyIp {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {owed : List StackBoundary.Frame} (ok : OwedOk c e4 e6 g4 g6 redir owed) (on : Bool) :
    OwedOk { c with any_ip := on } e4 e6 g4 g6 redir owed :=
  ⟨ok.wire, fun f there => legal_hostOf.mp (ok.legal f there), ok.ready⟩

/-- IP's invariant holds after its `any_ip` changes, the ring of owed messages is written again
with the same messages, and IP waits for nothing. -/
theorem ipInv_anyIp (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (on : Bool)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (count : ring.count = s.host.icmp.count) (most : ring.most = s.host.icmp.most) (size : ring.size = s.host.icmp.size)
    (owes : Owes mem ring q.owed) :
    IpInv mem { c with any_ip := on } e4 e6 g4 g6
      { s with
        host := { s.host with config := { c with any_ip := on }, icmp := ring }
        deferred_at := core.num.U64.MAX, retry := none }
      { q with anyIp := on } := by
  have ok0 := hinv.cfgOk
  have ok1 : ConfigOk { c with any_ip := on } e4 e6 g4 g6 :=
    { mtu_ge := ok0.mtu_ge, mtu_le := ok0.mtu_le, hop_limit_pos := ok0.hop_limit_pos,
      reassembly_timeout_pos := ok0.reassembly_timeout_pos, addrs4_ok := ok0.addrs4_ok,
      addrs6_ok := ok0.addrs6_ok, groups4_ok := ok0.groups4_ok, groups6_ok := ok0.groups6_ok }
  have reasm1 : ReasmInv mem (hostOf { c with any_ip := on } e4 e6 g4 g6) s.reasm q.reasm := hinv.reasm
  obtain rfl := hinv.cfgEq
  refine inv_frame_cfg hinv [.config, .icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .deferredAt] [.anyIp]
    (by ip_frame_same [count, most, size]) (by ip_frame_same) ?_
  ip_frame_rest
  case base.cfgOk => exact ok1
  case base.ident4Key => exact hinv.ident4Key
  case base.owed => exact owes
  case base.reasm => exact reasm1
  case base.reasmV4Ok => exact v4Expirable_of_reasmInv mem _ e4 e6 g4 g6 ok1 reasm1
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
  case base.loopback => exact hinv.loopback
  case base.gateway4 => exact hinv.gateway4
  case base.redirStands => exact fun set => { hinv.redirStands set with }
  case base.timeout4 => exact hinv.timeout4
  case base.timeoutHalf => exact hinv.timeoutHalf
  case base.six => exact hinv.six
  case base.addr6 => exact hinv.addr6
  case base.owedOk => exact owedOk_anyIp hinv.owedOk on
  case base.last4 => exact hinv.last4
  case base.redirGateway => exact hinv.redirGateway
  case base.last6 => exact hinv.last6
  case base.paths => exact hinv.paths
  case base.expiry6Min => exact hinv.expiry6Min
  case base.expiry4Min => exact hinv.expiry4Min
  case base.dataRoom => exact hinv.dataRoom
  case base.pmtu => exact hinv.pmtu
  case base.pmtu4 => exact hinv.pmtu4

/-- `Ip.set_any_ip` takes the formal host's `setAnyIp` step and keeps the invariant for the
configuration with the new setting, once every owed message goes from an address the host holds. -/
theorem set_any_ip_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (held : ∀ f ∈ q.owed, IpLayerOwedSource.OwedSourceHeld (hostOf c e4 e6 g4 g6) f)
    (now : U64) (on : Bool) :
    ∃ s' q', SetAnyIpPost mem c e4 e6 g4 g6 s q now on s' q' := by
  obtain ⟨s4, read4, fits4, same4⟩ := hinv.addr4
  obtain ⟨s6, read6, fits6, same6⟩ := hinv.addr6
  obtain rfl := hinv.cfgEq
  obtain ⟨table, _, tableRead, _⟩ := hinv.memLaws.lawR4 s.host.routes4
  let set : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { s.host with config := { s.host.config with any_ip := on } }
  obtain ⟨after, run4, frame4, count4, most4, size4, start4, owes4⟩ :=
    IpLayerDropTo.native_revalidate4_answers mem hinv.memLaws set s4 table read4 fits4 tableRead now
      q.owed hinv.owed hinv.icmpCountHalf
  rw [IpLayerOwedKept.recheck4_same mem hinv.memLaws set e4 e6 g4 g6 q.paths hinv.paths read4 fits4 same4
    hinv.routes4Empty hinv.redirect_routed _ hinv.owed (owedOk_anyIp hinv.owedOk on) held] at owes4
  have v6 : after.v6 = s.host.v6 := by rw [frame4]
  have v6_len : after.v6_len = s.host.v6_len := by rw [frame4]
  have six : after.six = s.host.six := by rw [frame4]
  have config : after.config = { s.host.config with any_ip := on } := by rw [frame4]
  obtain ⟨last, post⟩ := IpLayerDropTo.revalidate_owed6_spec mem hinv.memLaws after now s6
    (by rw [v6]; exact read6) (by rw [v6_len]; exact fits6)
    (by rw [frame4]; exact hinv.routes6Empty) q.owed owes4 (by rw [count4]; exact hinv.icmpCountHalf)
  have owes6 := post.owes
  rw [v6_len, same6, config, six, ← hinv.six.networks, ← hinv.six.duplicates] at owes6
  rw [IpLayerOwedKept.recheck6_same s.host.config e4 e6 g4 g6 _ q.paths hinv.paths q.owed
    hinv.owedOk held] at owes6
  have final : last = { s.host with
      config := { s.host.config with any_ip := on }, icmp := last.icmp } := by
    rw [post.icmp_only, frame4]
  refine ⟨{ s with host := last, deferred_at := core.num.U64.MAX, retry := none }, { q with anyIp := on }, {
    set_eq := ?_
    clock := by rw [final]
    ident4_eq := by rw [final]
    step := rfl
    inv := ?_ }⟩
  · unfold Ip.set_any_ip
    rw [run4, bind_ok, post.revalidate_eq, bind_ok, IpEffect.ip_unblocked_effect]
  · rw [final]
    exact ipInv_anyIp mem hinv on last.icmp (post.count_eq.trans count4) (post.most_eq.trans most4) (post.size_eq.trans size4) owes6

end IpLayerSend
