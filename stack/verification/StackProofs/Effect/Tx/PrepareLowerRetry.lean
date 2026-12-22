import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Effect.Tx.PrepareIp
import FictionetStack.Groups.tx_LinkPlan
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import FictionetStack.Groups.tx_Stack_needs_link_drain
import FictionetStack.Groups.tx_LinkPlan_Insts_CoreCloneClone_clone
import Library
import FictionetStack.Groups.tx_Stack_prepare_lower_ip
import FictionetStack.Groups.tx_Stack_prepare_lower_link
import FictionetStack.Groups.tx_Stack_prepare_lower

/-! # Stack and Chain preparation after an IP offer cannot be sent now -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}

private def linkOffer (header : layer.Header fictionet_interface_frames.Device) : tx.LowerStep :=
  .Link { len := header.len, frame_len := if header.len < header.least then header.least else header.len }

/-- An empty first Link preparation hands the two-layer scheduler to IP
at the same clock, with the deadline cached from the Link writeback. -/
private theorem lower_after_empty (s : Stack R MB) (link : _)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (due : tx.Stack.needs_ip_drain {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due} = ok true) :
    tx.Stack.prepare_lower s =
      tx.Stack.prepare_lower_ip {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due} := by
  unfold tx.Stack.prepare_lower
  rw [drain, bind_ok]
  change tx.Stack.prepare_lower_link s = _
  unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    linkMem s.link s.last_now = _ at empty
  rw [empty, bind_ok, uncurry_apply_pair]
  by_cases earlier : link.due < link.arp_due <;>
    simp only [Stack.sync_link_due, earlier, ↓reduceIte, bind_ok, uncurry_apply_pair] at due ⊢ <;>
    simp only [due, bind_ok, ↓reduceIte]

/-- The generated Link operation supplies a retry time or waits for lower
output whenever a retry request succeeds. -/
theorem link_retry_some (s : Stack R MB) (request : fictionet_interface_packets.Frame U32)
    {retry : Option layer.Retry} {link : _}
    (run : linkTakes.LayerInst.want_retry s.link s.last_now request = ok (retry, link)) :
    ∃ r, retry = some r := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    linkMem s.link s.last_now request = _ at run
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · split at run <;> exact ⟨_, (congrArg Prod.fst (Library.ok_inj run)).symm⟩
  · exact ⟨_, (congrArg Prod.fst (Library.ok_inj run)).symm⟩

/-- A terminal refusal drops the same IP offer and performs the same second
Link preparation in Stack and in Chain Link Ip. -/
theorem prepare_lower_ip_refused (s : Stack R MB) (link linkNext ip ipNext : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (why : fictionet_interface_datagrams.SendRefusal)
    (next : Option (layer.Header fictionet_interface_frames.Device)) (pending : _)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (due : tx.Stack.needs_ip_drain {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due} = ok true)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (refused : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (second : linkTakes.LayerInst.prepare link s.last_now = ok (next, linkNext)) :
    tx.Stack.prepare_lower s =
      ok (next.map linkOffer, {s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due}) ∧
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩) := by
  constructor
  · rw [lower_after_empty s link drain empty due]
    let offeredStack : Stack R MB :=
      {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due}
    change tx.Stack.prepare_lower_ip offeredStack = _
    unfold tx.Stack.prepare_lower_ip
    rw [StackEffect.Tx.prepare_ip_never offeredStack ip ipNext unit why prepared resolved refused]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem link s.last_now = _ at second
    by_cases earlier : link.due < link.arp_due <;>
      simp only [offeredStack, Stack.sync_link_due, earlier, ↓reduceIte, bind_ok, uncurry_apply_pair,
        tx.Stack.prepare_link, second]
    all_goals
      by_cases nextEarlier : linkNext.due < linkNext.arp_due <;>
        cases next <;> simp [linkOffer, nextEarlier] <;> split <;> simp_all
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at empty
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem link s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem link unit.requested = _ at resolved
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (ipMem R MB) ip s.last_now why = _ at refused
    cases next <;>
      simp only [empty, prepared, resolved, refused, second, layer.prepare_lower, bind_ok, uncurry_apply_pair] <;> rfl

private def offeredRetry (next : Option (layer.Header fictionet_interface_frames.Device))
    (retry : layer.Retry) (now wake : U64) : layer.Retry :=
  match retry, next with
  | .OnLowerProgress, none =>
    if wake > now then
      if wake != core.num.U64.MAX then .At wake else .OnLowerProgress
    else .OnLowerProgress
  | _, _ => retry

/-- After a temporarily unresolved IP offer, both schedulers prepare Link
again and defer IP with the same retry, including conversion to a timed
retry when Link's second preparation returns no frame. -/
theorem prepare_lower_ip_deferred (s : Stack R MB) (link waiting linkNext : _) (ip ipNext : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (next : Option (layer.Header fictionet_interface_frames.Device)) (pending : _)
    (retry : layer.Retry) (wake : U64)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (due : tx.Stack.needs_ip_drain {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due} = ok true)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Later, link))
    (requested : linkTakes.LayerInst.want_retry link s.last_now unit.requested = ok (some retry, waiting))
    (token : Option U64)
    (resolving : linkTakes.LayerInst.resolving_v6 waiting unit.requested = ok (token, waiting))
    (second : linkTakes.LayerInst.prepare waiting s.last_now = ok (next, linkNext))
    (wakes : linkTakes.LayerInst.wake linkNext = ok wake)
    (deferred : (ipLayer R MB).deferred_for ip s.last_now (offeredRetry next retry s.last_now wake) = ok ipNext) :
    tx.Stack.prepare_lower s =
      ok (next.map linkOffer, {s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due}) ∧
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩) := by
  constructor
  · rw [lower_after_empty s link drain empty due]
    let offeredStack : Stack R MB :=
      {s with link, link_due := if link.due < link.arp_due then link.due else link.arp_due}
    change tx.Stack.prepare_lower_ip offeredStack = _
    unfold tx.Stack.prepare_lower_ip
    rw [StackEffect.Tx.prepare_ip_later offeredStack ip unit waiting (some retry) prepared resolved requested]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem waiting s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      linkMem linkNext = _ at wakes
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) ip s.last_now (offeredRetry next retry s.last_now wake) = _ at deferred
    by_cases earlier : waiting.due < waiting.arp_due <;>
      simp only [offeredStack, Stack.sync_link_due, earlier, ↓reduceIte, bind_ok, uncurry_apply_pair, tx.Stack.prepare_link, second]
    all_goals
      by_cases nextEarlier : linkNext.due < linkNext.arp_due <;>
        cases next <;> cases retry <;>
        simp [linkOffer, nextEarlier, offeredRetry, core.option.Option.is_none, wakes] at deferred ⊢
    all_goals
      first
      | simp [deferred]
      | split <;> (try split) <;> simp_all [ipMem]
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at empty
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem waiting s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem link unit.requested = _ at resolved
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
      linkMem link s.last_now unit.requested = _ at requested
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      linkMem linkNext = _ at wakes
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) ip s.last_now (offeredRetry next retry s.last_now wake) = _ at deferred
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      linkMem waiting unit.requested = _ at resolving
    cases token <;> cases next <;> cases retry <;>
      simp [empty, prepared, resolved, requested, second, layer.prepare_lower, bind_ok, uncurry_apply_pair,
        offeredRetry, core.option.Option.is_none, wakes, resolving, layer.Layer.waiting_for_v6.default] at deferred ⊢
    all_goals
      first
      | simp [deferred]
      | split <;> (try split) <;> simp_all [ipMem]

end StackDriven.Prepare

#print axioms StackDriven.Prepare.link_retry_some
#print axioms StackDriven.Prepare.prepare_lower_ip_refused
#print axioms StackDriven.Prepare.prepare_lower_ip_deferred
