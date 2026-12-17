import StackProofs.Top.Glue.PollUdpPublicEgressRetryCrossed
import StackProofs.Top.Glue.PollUdpPublicEgressRetryMedium
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4
import StackProofs.Top.Glue.PollNativeTransportRetryCache
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerIpClock
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClock
import LinkLayer.Lemmas.Arp.Hint.Entry

/-! # Link's and IP's histories after a transport step that answered `.Retry`

From a reached lower state at the poll clock, for either transport. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open Machines Machines.Calls IpLayerTop FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The histories gained exactly what crossed. Every new event is timed at the
poll clock. Only Link, IP, Link's cached deadline and the turn may differ. -/
theorem TransportRetryCrossed.lower_return {isIp : Bool} {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {answer : TransportRetryAnswer} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed)
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s ll lh il ih)
    (cache : IpLast6FreshAtPollClock s) (ready : LowerStackReady s') :
    ∃ linkEvents ipEvents,
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor { s with turn := s'.turn } s' ll lh il ih
        linkEvents linkCrossed ipEvents ipCrossed := by
  have fresh := cache.fresh_and_ahead.1
  obtain ⟨o, hostHeader, ready_, _, never⟩ := lower.ip.header rq fresh
  have ipHeader := layer_header_of_host hostHeader
  have clock := lower.ip.clock lower.clock
  have quietLink : pack.r₁.At (pack.r₁.clock ll s.last_now) [] ∧ OnTime pack.r₁ ll []
      (pack.r₁.clock ll s.last_now) (pack.r₁.clock ll s.last_now) :=
    ⟨fun _ member => (by cases member), fun due => by rw [List.append_nil]; exact due⟩
  have quietIp : (ipNativeRoutedRfc cfg e4 g4 g6 six).At (callTime s.last_now) [] ∧
      OnTime (ipNativeRoutedRfc cfg e4 g4 g6 six) il [] (callTime s.last_now) (callTime s.last_now) :=
    ⟨fun _ member => (by cases member), fun due => by rw [List.append_nil]; exact due⟩
  cases crossed with
  | ipWait header want stack =>
    obtain ⟨_, es, ran, reached, timed, ordered⟩ := ipNativeUnifiedRel_want s.last_now rq lower.ip
    obtain rfl := Library.ok_inj (ran.symm.trans want)
    rw [clock] at timed ordered
    refine ⟨[], es, ⟨?_, ?_, ?_⟩, quietLink.1, quietLink.2, timed, ordered, ?_, ready⟩
    · rw [List.append_nil, List.append_nil, stack]; exact lower.link
    · rw [List.append_nil]; exact reached
    · rw [(show s'.ip.host.now = s.ip.host.now by obtain ⟨_, _, w⟩ := ip_want_wake_fields want; rw [w]), stack]; exact lower.clock
    · rw [stack]
  | ipRefused header stack =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (ipHeader.symm.trans header)
    obtain ⟨es, reached, timed, ordered⟩ := never _ rfl s.last_now
    rw [clock] at timed ordered
    refine ⟨[], es, ⟨?_, ?_, ?_⟩, quietLink.1, quietLink.2, timed, ordered, ?_, ready⟩
    · rw [List.append_nil, List.append_nil, stack]; exact lower.link
    · rw [stack]; exact reached
    · rw [stack]; exact lower.clock
    · rw [stack]
  | @bareDisabled hd _ header _ stack =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (ipHeader.symm.trans header)
    obtain ⟨_, refusal, reached⟩ := (ready_ hd rfl).2 .LocalNetwork true
    obtain rfl := Library.ok_inj refusal
    obtain ⟨es, reached, timed, ordered⟩ := reached s.last_now
    rw [clock] at timed ordered
    refine ⟨[], es, ⟨?_, ?_, ?_⟩, quietLink.1, quietLink.2, timed, ordered, ?_, ready⟩
    · rw [List.append_nil, List.append_nil, stack]; exact lower.link
    · rw [stack]; exact reached
    · rw [stack]; exact lower.clock
    · rw [stack]
  | @linkWait hd token _ _ _ want resolving stack =>
    obtain ⟨_, es, ran, reached, timed, ordered⟩ := pack.m₁.want s.last_now hd.requested lower.link
    obtain rfl := Library.ok_inj (ran.symm.trans want)
    obtain ⟨_, named, reached⟩ := pack.resolving hd.requested reached
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (named.symm.trans resolving)
    have ip : s'.ip = s.ip := by rw [stack]
    refine ⟨es, [], ⟨reached, ?_, ?_⟩, timed, ordered, quietIp.1, quietIp.2, ?_, ready⟩
    · rw [List.append_nil, List.append_nil, ip]; exact lower.ip
    · rw [stack]; exact lower.clock
    · rw [stack]
  | @linkRefused hd why told _ header linkHeader translated stack =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (ipHeader.symm.trans header)
    obtain ⟨_, refusal, reached⟩ := (ready_ hd rfl).2 why true
    have small := (IpLayerPads.header_shape (StackEffect.Tx.ipMem R MB) s.ip rq hd hostHeader).1
    have same_ := (StackGlue.ip_prepared_refusal_eq s.ip why hd.len
      (small.trans (by rw [U32.max_eq]; decide))).trans translated
    obtain rfl := Library.ok_inj (refusal.symm.trans same_)
    obtain ⟨es, reached, timed, ordered⟩ := reached s.last_now
    rw [clock] at timed ordered
    obtain ⟨_, _, ran, _, _, _, _, linkNever⟩ := pack.m₁.header hd.requested lower.link
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans linkHeader)
    obtain ⟨le, linkReached, linkTimed, linkOrdered⟩ := linkNever _ rfl s.last_now
    refine ⟨le, es, ⟨?_, ?_, ?_⟩, linkTimed, linkOrdered, timed, ordered, ?_, ready⟩
    · rw [stack]; exact linkReached
    · rw [stack]; exact reached
    · rw [stack]; exact lower.clock
    · rw [stack]

/-- The clocks, the static IPv6 routes, the last IPv6 route, Link's medium and its
hint are those the next send may start from. -/
theorem TransportRetryCrossed.keeps_native_cache {isIp : Bool} {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {answer : TransportRetryAnswer} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed) :
    s'.last_now = s.last_now ∧ s'.ip.host.now = s.ip.host.now ∧
    liveRoutes6 s'.ip = liveRoutes6 s.ip ∧ lastRoute6 s'.ip = lastRoute6 s.ip ∧
    (IpLast6FreshAtPollClock s → IpLast6FreshAtPollClock s') ∧
    s'.link.medium = s.link.medium ∧
    (LinkLayerArp.LinkCoherent s.link → LinkLayerArp.LinkCoherent s'.link) := by
  have same_ : s'.last_now = s.last_now → s'.ip = s.ip → s'.link = s.link → _ := fun clock ip link =>
    (⟨clock, by rw [ip], by rw [ip], by rw [ip], fun cache => by
      unfold IpLast6FreshAtPollClock at cache ⊢; rw [clock, ip]; exact cache, by rw [link], fun kept => by rw [link]; exact kept⟩ :
      s'.last_now = s.last_now ∧ s'.ip.host.now = s.ip.host.now ∧
      liveRoutes6 s'.ip = liveRoutes6 s.ip ∧ lastRoute6 s'.ip = lastRoute6 s.ip ∧
      (IpLast6FreshAtPollClock s → IpLast6FreshAtPollClock s') ∧
      s'.link.medium = s.link.medium ∧
      (LinkLayerArp.LinkCoherent s.link → LinkLayerArp.LinkCoherent s'.link))
  cases crossed with
  | ipRefused _ stack | bareDisabled _ _ _ stack | linkRefused _ _ _ _ stack =>
    exact same_ (by rw [stack]) (by rw [stack]) (by rw [stack])
  | ipWait _ want stack =>
    obtain ⟨_, _, wakes⟩ := ip_want_wake_fields want
    have clock : s'.last_now = s.last_now := by rw [stack]
    have link : s'.link = s.link := by rw [stack]
    refine ⟨clock, by rw [wakes], by rw [wakes]; rfl, by rw [wakes]; rfl, fun cache => ?_, by rw [link],
      fun kept => by rw [link]; exact kept⟩
    unfold IpLast6FreshAtPollClock at cache ⊢
    rw [clock, wakes]
    exact cache
  | linkWait _ _ _ want _ stack =>
    have clock : s'.last_now = s.last_now := by rw [stack]
    have ip : s'.ip = s.ip := by rw [stack]
    refine ⟨clock, by rw [ip], by rw [ip], by rw [ip], fun cache => ?_, link_want_keeps_medium want,
      fun kept => LinkLayerArp.want_preserves_coherent kept want⟩
    unfold IpLast6FreshAtPollClock at cache ⊢
    rw [clock, ip]
    exact cache

#print axioms TransportRetryCrossed.lower_return
#print axioms TransportRetryCrossed.keeps_native_cache

end StackGlue.Poll
