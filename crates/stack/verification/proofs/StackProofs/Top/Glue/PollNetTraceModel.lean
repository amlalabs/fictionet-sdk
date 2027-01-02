import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import StackProofs.Acceptance.PublicProfile
import UdpLayer.Top.RowsMade
import StackProofs.Top.Glue.PollNetTraceBootstrapKept
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollPublicPollJoinIpBook

/-! # The model of a reached state, and what a call shows

`PublicBase` is what the constructors fixed for good. `PublicModel` is the history of
each layer up to a state, with the ledger of accepted datagrams. `PublicObservation` is one thing a call did, and the list a call gives is in
the order it happened. `PublicModel.Follows` says that the next model is the one
before with exactly those observations added. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The configurations the constructors fixed, with the Link relation of the medium. -/
structure PublicBase (p : PublicProfile) where
  mtu : U32
  medium : fictionet_layer_link.Medium
  freshLink : p.link.State
  linkCfg : _root_.Link.Calls.Config
  linkMtu : linkCfg.deviceMtu = mtu.val
  /-- A lookup that failed is remembered for three seconds at most. -/
  linkHold : linkCfg.unreachableMs ≤ 3000
  link : LinkBundlePack freshLink mtu LinkConfigEv
  linkRfc : link.r₁ = linkConfigRfc linkCfg
  linkRel : link.Rel₁ = configuredLinkLogRelForMedium linkCfg mtu medium True
  ipCfg : fictionet_layer_ip.Config
  ipMtu : ipCfg.mtu.val = mtu.val
  ipStart : Whole.State → Prop
  /-- The places IP has for its replies and errors. -/
  ring : Nat
  ipRing : ∀ q, ipStart q → q.ring = ring
  /-- What the memory of its messages had refused by then. -/
  refused : List Machines.Storage.Refusal
  ipRefused : ∀ q, ipStart q → q.refused = refused
  tcpCfg : TcpProtoSpec.HostCalls.TcpHostConfig
  tcpKey : Std.Array U8 32#usize
  cookieKey : Option TcpCookieKey
  udpCfg : UdpLayerSim.Cfg
  udpFacts : Udp.Host.Facts
  udpLayer : LayerFactsOf udpCfg udpFacts

/-- What a native configure does to Link before its next call, for the Link relation of
the medium. -/
def PublicBase.linkClock {p : PublicProfile} (b : PublicBase p) : LinkStagedClockLaws p.link p.ip b.link.Rel₁ :=
  b.linkRel.symm ▸ configuredLinkStagedClockLaws p.link p.ip b.linkCfg b.mtu b.medium True

theorem PublicBase.linkClock_stage {p : PublicProfile} (b : PublicBase p) :
    b.linkClock.Stage = (configuredLinkStagedClockLaws p.link p.ip b.linkCfg b.mtu b.medium True).Stage :=
  LinkStagedClockLaws.cast_stage _ b.linkRel.symm

/-- How an accepted datagram ended. -/
inductive UdpOutcome where
  /-- UDP wrote it, as these octets. -/
  | sent (wire : List U8)
  /-- IP or Link refused it, or the IPv6 lookup it waited for failed, for this reason. UDP
  passed the reason to the socket set. A socket still open keeps it as its last error, and
  `take_error` gives that to the program. -/
  | reported (why : fictionet_interface_datagrams.SendRefusal)
  /-- UDP refused it: the host does not hold its source. UDP passed that to the socket set. A socket still
  open keeps it as its last error, and `take_error` gives that to the program. -/
  | refused

structure PublicModel (p : PublicProfile) where
  base : PublicBase p
  /-- The addressing in force. The requested one is the interface's. -/
  applied : iface.Addressing
  linkTarget : U64
  linkLog : List LinkConfigEv
  linkEvents : List PollLinkEv
  ipLog : List IpNativeRoutedEv
  ipEvents : List IpEv
  tcpLog : List TcpLayerTopJoin.TcpSettleEv
  tcpEvents : List TcpLayerTopJoin.LayerEvSettle
  /-- The UDP rows there are, in use or not. A table on a heap may get more. -/
  udpRows : Usize
  udp : PublicSourceHistory
  /-- Each accepted datagram, at the index it was accepted with. -/
  accepted : List PublicUdpOrdinalEntry
  /-- The accepted datagrams that ended, in the order they did. -/
  ended : List (Nat × UdpOutcome)
  /-- IP. -/
  owed : IpOwedPoint p.ip

/-- One thing a call did. The `...Step` cases are the moves of the RFC model, and the
others what crossed the sides of a layer. -/
inductive PublicObservation (p : PublicProfile) where
  /-- A frame the device gave, and Link read. -/
  | received (frame : Slice U8)
  /-- A frame the device gave that is longer than the receive limit. -/
  | overLimit (frame : Slice U8)
  | transmitted (write : DeviceTransmitFrame p.D)
  | linkStep (event : LinkConfigEv)
  | link (event : PollLinkEv)
  | ipStep (event : IpNativeRoutedEv)
  | ip (event : IpEv)
  | tcpStep (event : TcpLayerTopJoin.TcpSettleEv)
  | tcp (event : TcpLayerTopJoin.LayerEvSettle)
  | udpStep (event : RetainedUdpEvent)
  | udp (event : PublicUdpEvent)
  /-- The accepted datagram `id` ended. -/
  | udpEnded (id : Nat) (outcome : UdpOutcome)

namespace PublicObservation

variable {p : PublicProfile}

def linkSteps (l : List (PublicObservation p)) := l.filterMap fun | .linkStep e => some e | _ => none
def links (l : List (PublicObservation p)) := l.filterMap fun | .link e => some e | _ => none
def ipSteps (l : List (PublicObservation p)) := l.filterMap fun | .ipStep e => some e | _ => none
def ips (l : List (PublicObservation p)) := l.filterMap fun | .ip e => some e | _ => none
def tcpSteps (l : List (PublicObservation p)) := l.filterMap fun | .tcpStep e => some e | _ => none
def tcps (l : List (PublicObservation p)) := l.filterMap fun | .tcp e => some e | _ => none
def udpSteps (l : List (PublicObservation p)) := l.filterMap fun | .udpStep e => some e | _ => none
def udps (l : List (PublicObservation p)) : PublicUdpLog := l.filterMap fun | .udp e => some e | _ => none
def udpEnds (l : List (PublicObservation p)) := l.filterMap fun | .udpEnded id o => some (id, o) | _ => none

/-- The frames Link read, and every frame written. A transport on bare IP writes its
datagram past the native Link; the model's Link put it on the medium all the same. A
frame past the receive limit is not one. -/
def deviceLinkFrames (l : List (PublicObservation p)) : List LinkDeviceFrame :=
  l.filterMap fun
    | .received f => some (.received f.val)
    | .transmitted w => some (.transmitted w.operation.emitted.val)
    | _ => none

@[simp] theorem linkSteps_append (a b : List (PublicObservation p)) :
    linkSteps (a ++ b) = linkSteps a ++ linkSteps b := List.filterMap_append
@[simp] theorem links_append (a b : List (PublicObservation p)) :
    links (a ++ b) = links a ++ links b := List.filterMap_append
@[simp] theorem ipSteps_append (a b : List (PublicObservation p)) :
    ipSteps (a ++ b) = ipSteps a ++ ipSteps b := List.filterMap_append
@[simp] theorem ips_append (a b : List (PublicObservation p)) :
    ips (a ++ b) = ips a ++ ips b := List.filterMap_append
@[simp] theorem tcpSteps_append (a b : List (PublicObservation p)) :
    tcpSteps (a ++ b) = tcpSteps a ++ tcpSteps b := List.filterMap_append
@[simp] theorem tcps_append (a b : List (PublicObservation p)) :
    tcps (a ++ b) = tcps a ++ tcps b := List.filterMap_append
@[simp] theorem udpSteps_append (a b : List (PublicObservation p)) :
    udpSteps (a ++ b) = udpSteps a ++ udpSteps b := List.filterMap_append
@[simp] theorem udps_append (a b : List (PublicObservation p)) :
    udps (a ++ b) = udps a ++ udps b := List.filterMap_append
@[simp] theorem udpEnds_append (a b : List (PublicObservation p)) :
    udpEnds (a ++ b) = udpEnds a ++ udpEnds b := List.filterMap_append
@[simp] theorem deviceLinkFrames_append (a b : List (PublicObservation p)) :
    deviceLinkFrames (a ++ b) = deviceLinkFrames a ++ deviceLinkFrames b := List.filterMap_append

end PublicObservation

/-- `after` rows, where there were `before` and a run made `made`: none came that the run did not make, and each that came
has a number a handle can hold. -/
def UdpRowsMade (before : Usize) (made : Nat) (after : Usize) : Prop :=
  after.val ≤ before.val + made ∧ after.val ≤ max before.val (2 ^ 32)

theorem UdpRowsMade.same {rows : Usize} {made : Nat} : UdpRowsMade rows made rows :=
  ⟨Nat.le_add_right .., Nat.le_max_left ..⟩

theorem UdpRowsMade.trans {a b c : Usize} {first next : Nat} (ab : UdpRowsMade a first b) (bc : UdpRowsMade b next c) :
    UdpRowsMade a (first + next) c := by
  unfold UdpRowsMade at *; omega

open PublicObservation in
/-- `after` is `before` with what `seen` shows, in order, and nothing else. -/
structure PublicModel.Follows {p : PublicProfile} (before : PublicModel p) (seen : List (PublicObservation p))
    (after : PublicModel p) : Prop where
  base : after.base = before.base
  linkLog : after.linkLog = before.linkLog ++ linkSteps seen
  linkEvents : after.linkEvents = before.linkEvents ++ links seen
  ipLog : after.ipLog = before.ipLog ++ ipSteps seen
  ipEvents : after.ipEvents = before.ipEvents ++ ips seen
  tcpLog : after.tcpLog = before.tcpLog ++ tcpSteps seen
  tcpEvents : after.tcpEvents = before.tcpEvents ++ tcps seen
  udpRun : after.udp.ordinary = before.udp.ordinary ++ udpSteps seen
  udpLog : after.udp.log = before.udp.log ++ udps seen
  ended : after.ended = before.ended ++ udpEnds seen
  ledgerKept : UdpLedgerKept before.accepted after.accepted
  udpRows : UdpRowsMade before.udpRows (UdpLayerTop.rowsMade (udpSteps seen)) after.udpRows

theorem PublicModel.Follows.refl {p : PublicProfile} (m : PublicModel p) : m.Follows [] m := by
  constructor <;> simp [PublicObservation.linkSteps, PublicObservation.links, PublicObservation.ipSteps,
    PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udpSteps,
    PublicObservation.udps, PublicObservation.udpEnds, UdpLedgerKept.refl, UdpRowsMade.same]

theorem PublicModel.Follows.trans {p : PublicProfile} {a b c : PublicModel p}
    {first next : List (PublicObservation p)} (ab : a.Follows first b) (bc : b.Follows next c) :
    a.Follows (first ++ next) c where
  base := bc.base.trans ab.base
  linkLog := by rw [bc.linkLog, ab.linkLog]; simp
  linkEvents := by rw [bc.linkEvents, ab.linkEvents]; simp
  ipLog := by rw [bc.ipLog, ab.ipLog]; simp
  ipEvents := by rw [bc.ipEvents, ab.ipEvents]; simp
  tcpLog := by rw [bc.tcpLog, ab.tcpLog]; simp
  tcpEvents := by rw [bc.tcpEvents, ab.tcpEvents]; simp
  udpRun := by rw [bc.udpRun, ab.udpRun]; simp
  udpLog := by rw [bc.udpLog, ab.udpLog]; simp
  ended := by rw [bc.ended, ab.ended]; simp
  ledgerKept := ab.ledgerKept.trans bc.ledgerKept
  udpRows := by
    rw [PublicObservation.udpSteps_append, rowsMade_append]
    exact ab.udpRows.trans bc.udpRows

end StackGlue.Poll
