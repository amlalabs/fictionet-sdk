import StackProofs.Top.Glue.PollPublicIngressSingleResolving
import StackProofs.Lemmas.StackStorageSliceVec

/-! # `poll_ingress_single` on owned and on borrowed socket storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- `public_resolving_ingress_single` with nothing asked of the storage. -/
def ResolvingIngressSingleReturns {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws R MB pack.Rel₁) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128) (six : Whole.Six)
    (ctor : Whole.State → Prop) : Prop :=
  ∀ {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {log : IngressLowerLog E} {history : ColdWildcardResolvingHistory},
    IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log start.ifaceState.stack →
    history.At udp c₀ facts₀ n start.sockets →
    (∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB} {log : IngressLowerLog E},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg → IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log timed.stack →
      ∃ log' linkCrossed ipCrossed, IngressLowerGained [] log log' linkCrossed ipCrossed ∧
        IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' cfg.stack) →
    iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple) →
    ∃ eff timed cfg acquiring active ready frame entry rest,
    ∃ (first last : IngressLowerLog E × ColdWildcardResolvingHistory), ∃ linkCrossed ipCrossed,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
      IngressEntryShape acquiring active entry ∧ IngressReceiveShape eff acquiring active frame rest ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.At udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp (IngressSingleResolvingDid tcp udp c₀ facts₀ n)) (log, history) start
        (.clock timestamp eff :: (if timed.changed then [.configure] else []) ++ entry) first ready ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.At udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp (IngressSingleResolvingDid tcp udp c₀ facts₀ n)) first ready rest last out ∧
      IngressLowerGained frame.toList log last.1 linkCrossed ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor last.1 out.ifaceState.stack ∧
      last.2.At udp c₀ facts₀ n out.sockets ∧ (∃ lookupAdded, last.2.log = history.log ++ lookupAdded) ∧
      ready.sockets.udp.udp.send_error = none ∧ out.sockets.udp.udp.send_error = none

variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {driver : device.Device D} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : Whole.Six} {ctor : Whole.State → Prop}

theorem ingress_single_owned (boot : Bootstrap) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    ResolvingIngressSingleReturns driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n pack laws
      ipCfg e4 g4 g6 six ctor :=
  fun lower initial configured run => public_resolving_ingress_single (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot) layerFacts pack laws hands ipMtu
    lower initial configured run

theorem ingress_single_borrowed (boot : Bootstrap) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    ResolvingIngressSingleReturns driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n pack laws
      ipCfg e4 g4 g6 six ctor :=
  fun lower initial configured run => public_resolving_ingress_single (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot) layerFacts pack laws hands ipMtu
    lower initial configured run

#print axioms ingress_single_owned
#print axioms ingress_single_borrowed

end StackGlue.Poll
