import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareCall

/-! # The next hop of a frame IP sends by itself

An ICMP message waits in IP's queue with the next hop it was given when it was
queued. The lower step sends to that stored hop. It does not look the route up
again, and `ipNativeRoutedRfc` does not ask it to: its event for such a frame,
`configuredOut`, takes the head of the queue and has no route clause. The base
rule `Whole.Step.out` does have one (`FirstHop`), and nothing here proves it.
A static route that expired after the message was queued is therefore still
used. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : FictionetSpec.Ip.Host.Whole.Six}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- The request Link gets for IP's frame is the first queued message's: its
stored next hop and its length. The reached IP state bounds the length, which
native `first` would otherwise clamp to `U32.MAX`. -/
theorem ColdWildcardLowerPrepared.ip_request_is_queued {s mid : Stack R MB} {plan : tx.IpOnlyPlan}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s ll lh il ih)
    (prepared : ColdWildcardLowerPrepared s mid (some (.Ip plan)) linkCrossed ipCrossed) :
    ∃ (queue : Slice fictionet_layer_ip.icmp.Message) (first : fictionet_layer_ip.icmp.Message),
      (ipMem R MB).coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref mid.ip.host.icmp.queue = ok queue ∧
      Slice.index_usize queue mid.ip.host.icmp.start = ok first ∧
      plan.request.next_hop = first.hop ∧ plan.request.bytes.val = first.len.val ∧
      plan.total.val = plan.link_len.val + first.len.val := by
  generalize planned : some (tx.LowerStep.Ip plan) = step at prepared
  cases prepared with
  | idle | link => cases planned
  | @refused _ _ _ _ _ next | @deferred _ _ _ _ _ _ _ next => cases next <;> cases planned
  | ip _ ipReady _ size =>
    cases planned
    obtain ⟨_, _, _, actual, _, _, some_, _⟩ := ipNativeUnifiedRel_prepareAt s.last_now lower.ip lower.clock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans ipReady)
    have sized := (some_ _ rfl).2.1
    have front := ip_prepare_some_front ipReady
    unfold fictionet_layer_ip.icmp.Icmp.front at front
    split at front
    · cases Library.ok_inj front
    · obtain ⟨_, head, front⟩ := Library.bind_ok_inv front
      cases Library.ok_inj front
      unfold fictionet_layer_ip.icmp.Icmp.first at head
      obtain ⟨queue, read, head⟩ := Library.bind_ok_inv head
      obtain ⟨first, at_, head⟩ := Library.bind_ok_inv head
      obtain ⟨bytes, _, head⟩ := Library.bind_ok_inv head
      cases Library.ok_inj head
      exact ⟨queue, first, read, at_, rfl, sized.symm, size⟩

#print axioms ColdWildcardLowerPrepared.ip_request_is_queued

end StackGlue.Poll
