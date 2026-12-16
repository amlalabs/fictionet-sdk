import StackProofs.Top.Glue.PollTcpPublicEgressRetryEffect
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision
import StackProofs.Top.Glue.PollConfiguredBundlePacks

/-! # After a wait there is always a next call

The layer that made TCP wait has a frame for the next lower call or a finite
wake, so the wait ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls IpLayerTop
open FictionetSpec.Ip.Host
open StackDriven.Prepare (ipLayer ipTakes linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- After an IP wait, IP is busy, and an idle `prepare` leaves a finite wake. -/
theorem TcpRetryEffect.ip_wait_busy {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (effect : TcpRetryEffect s s' rq)
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih)
    (later : (ipLayer R MB).header s.ip rq = ok (.Later, s.ip)) :
    Busy (ipTakes R MB) s'.ip s'.last_now ∧
      ∀ idle, (ipTakes R MB).LayerInst.prepare s'.ip s'.last_now = ok (none, idle) →
        ∃ wake, (ipTakes R MB).LayerInst.wake idle = ok wake ∧ wake.val ≠ U64.max := by
  have read : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem R MB) s.ip.host rq = ok .Later := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      _ s.ip rq = _ at later
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at later
    obtain ⟨_, read, rest⟩ := Library.bind_ok_inv later
    rw [read, (Library.ok_pair_inj rest).1]
  rw [effect.cache.1]
  cases effect with
  | ipWait _ wanted still _ => exact ipNativeUnifiedRel_header_later live read _ _ wanted (.inr ⟨_, still⟩)
  | ipRefused never _ => cases (Library.ok_pair_inj (later.symm.trans never)).1
  | familyDisabled ready _ _ | linkWait ready _ _ _ | linkRefused ready _ _ =>
    cases (Library.ok_pair_inj (later.symm.trans ready)).1

/-- The same for Link, when Link was idle before the step or still has no
address for the hop after it. -/
theorem TcpRetryEffect.link_wait_busy {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {hop : layer.Header (Frame U32)} {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv}
    (effect : TcpRetryEffect s s' rq) (live : pack.Rel₁ s.link ll lh)
    (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
    (later : linkTakes.LayerInst.header s.link hop.requested = ok (.Later, s.link))
    (waits : (∃ before, linkTakes.LayerInst.prepare before s.last_now = ok (none, s.link)) ∨
      ∃ link, linkTakes.LayerInst.header s'.link hop.requested = ok (.Later, link)) :
    Busy linkTakes s'.link s'.last_now ∧
      ∀ idle, linkTakes.LayerInst.prepare s'.link s'.last_now = ok (none, idle) →
        ∃ wake, linkTakes.LayerInst.wake idle = ok wake ∧ wake.val ≠ U64.max := by
  obtain ⟨_, _, ran, _, _, _, wait, _⟩ := pack.m₁.header hop.requested live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans later)
  rw [effect.cache.1]
  cases effect with
  | linkWait ready' _ wanted _ =>
    cases (Library.ok_pair_inj (ready.symm.trans ready')).1
    exact wait rfl _ _ wanted waits
  | linkRefused ready' never _ =>
    cases (Library.ok_pair_inj (ready.symm.trans ready')).1
    cases (Library.ok_pair_inj (later.symm.trans never)).1
  | ipWait waited _ _ _ => cases (Library.ok_pair_inj (ready.symm.trans waited)).1
  | ipRefused refused _ => cases (Library.ok_pair_inj (ready.symm.trans refused)).1
  | familyDisabled ready' notCarried _ =>
    cases (Library.ok_pair_inj (ready.symm.trans ready')).1
    obtain ⟨_, disabled⟩ := ip_ready_v6_next_hop_disabled notCarried ready
    obtain ⟨_, _, decision⟩ := LinkEffect.decide_of_header StackEffect.Tx.linkMem (.disabledV6 disabled)
    have prepares : fictionet_layer_link.Link.prepare_header StackEffect.Tx.linkMem s.link hop.requested =
        ok (.Never .LocalNetwork, s.link) := by
      unfold fictionet_layer_link.Link.prepare_header
      rw [LinkEffect.decide_of_run StackEffect.Tx.linkMem decision, bind_ok]; rfl
    have never := (LinkEffect.send_to_header StackEffect.Tx.linkMem s.link hop.requested
      (.Never .LocalNetwork) s.link prepares).2
    cases (Library.ok_pair_inj (later.symm.trans never)).1

#print axioms TcpRetryEffect.ip_wait_busy
#print axioms TcpRetryEffect.link_wait_busy

end StackGlue.Poll
