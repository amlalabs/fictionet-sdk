import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.TimersRest
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollEndRest
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit
import StackProofs.Top.Glue.PollTcpSentLinkQuietLeaves
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerStaged
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! # No timer of Link is due where the egress loop ends

`egress_loop_link_rests`: when no step of the loop answered Full, no timer of Neighbor Discovery is due at the clock of
the stack in the state the loop left. A drain ends with a `prepare` of Link that has nothing to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm
open StackDriven.Prepare (linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty : Bool}

/-- A preparation of the lower layers that found nothing ends with a `prepare` of Link that found nothing. -/
private theorem last_link_prepare {R MB : Usize} {s mid : Stack R MB} {lh : List PollLinkEv} {ih : List IpLayerTop.IpEv}
    {c : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}
    (prepared : ColdWildcardLowerPrepared s mid none lh ih) (rel : LinkConfigRel c s.link l h) :
    ∃ link l' h', LinkConfigRel c link l' h' ∧ linkTakes.LayerInst.prepare link s.last_now = ok (none, mid.link) := by
  have logs := linkConfigRel_logsOwn c
  have asked {rq : fictionet_interface_packets.Frame U32} {link headed : StackDriven.LinkState} {answer}
      (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (header : linkTakes.LayerInst.header link rq = ok (answer, headed)) : ∃ l' h', LinkConfigRel c headed l' h' := by
    obtain ⟨_, _, _, ran, rel, -⟩ := logs.prepare s.last_now rel
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    obtain ⟨_, _, ran, rel, -⟩ := logs.header rq rel
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans header)
    exact ⟨_, _, rel⟩
  generalize planned : (none : Option tx.LowerStep) = plan at prepared
  cases prepared with
  | idle run _ => exact ⟨_, _, _, rel, run⟩
  | @refused _ _ _ _ _ next idle _ header _ again =>
    cases next with
    | some => cases planned
    | none =>
      obtain ⟨_, _, rel⟩ := asked idle header
      exact ⟨_, _, _, rel, again⟩
  | @deferred _ _ _ _ _ _ _ next idle _ header wanted again =>
    cases next with
    | some => cases planned
    | none =>
      obtain ⟨_, _, rel⟩ := asked idle header
      obtain ⟨_, _, ran, rel, -⟩ := logs.want s.last_now _ rel
      obtain rfl := Library.ok_inj (ran.symm.trans (LinkLayerTop.want_of_want_retry _ wanted))
      exact ⟨_, _, _, rel, again⟩
  | link | ip => cases planned

/-- A step below the transports that had nothing to send. -/
theorem PublicLoopState.lower_nothing_link (laws : PublicPollStepLaws p) {s : p.Iface} {dev dev' : p.D}
    {set : p.Sockets} {stack : Stack p.R p.MB} (here : PublicLoopState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (.Nothing, stack, dev')) :
    TimersRest stack.link stack.last_now := by
  obtain ⟨m, at_, _⟩ := here
  obtain ⟨_, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨s, dev, set⟩) run m at_
  have medium := there.lower.medium
  have mtu := (PublicBase.device_mtus _ there.lower.lower).2
  rw [follows.base] at medium mtu
  cases kind : m.base.medium with
  | Ip => exact .inl (medium.trans kind)
  | Ethernet =>
    by_cases six : m.base.mtu.val < 1280
    · exact .inr (.inl (mtu.trans_lt six))
    have ready : LowerStackReady (unlimitedStack s.stack) :=
      ⟨at_.lower.ready.linkDue, at_.lower.ready.linkClock, at_.lower.ready.ipClock⟩
    obtain ⟨target, staged⟩ := at_.lower.lower.staged ready at_.lower.maxTime
    obtain ⟨⟨_, _, prepared⟩, same⟩ :=
      coldWildcardLowerPrepared_of_run ready (lower_step_nothing_prepared (lower_step_unlimited run).1)
    have clock : stack.last_now = s.stack.last_now := congrArg (·.last_now) same
    obtain ⟨link, asks, rel⟩ : ∃ link, linkTakes.LayerInst.prepare link s.stack.last_now =
        linkTakes.LayerInst.prepare (unlimitedStack s.stack).link s.stack.last_now ∧
        configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True link m.linkLog m.linkEvents :=
      ⟨_, (m.base.linkClock.prepare_bridge staged.link staged.targetTime).symm,
        by rw [← m.base.linkRel]; exact m.base.linkClock.at_target staged.link⟩
    rw [kind] at rel
    simp only [configuredLinkLogRelForMedium, not_lt.mp six, ↓reduceIte] at rel
    obtain ⟨_, _, _, rel, last⟩ := last_link_prepare
      (ColdWildcardLowerPrepared.of_link_prepare_eq (s := { unlimitedStack s.stack with link }) asks prepared) rel.1
    rw [clock]
    exact (rel.rests_of_prepare last there.lower.called.never_deferred
      (by have := at_.clock_early; dsimp only at this ⊢; omega)).any_limit

theorem link_rest_kept (laws : PublicPollStepLaws p) :
    RestKept p isIp now fun stack => TimersRest stack.link stack.last_now where
  lower := PublicLoopState.lower_nothing_link laws
  tcp := fun rests step => by
    cases isIp with
    | true =>
      obtain ⟨link, _, clock⟩ := tcp_step_sent_bareIp_link_eq p.driver p.tcp p.udp step
      rwa [link, clock]
    | false =>
      obtain ⟨clock, _, _, chosen, ⟨link, _⟩ | ⟨_, _, _, _, wrapped, _⟩⟩ :=
        tcp_step_sent_eth_link_decomp p.driver p.tcp p.udp step
      · rw [link, clock]; exact rests.send_to chosen
      · rw [clock]; exact rests.wrap_resolved chosen wrapped
  udp := fun rests step => by
    obtain ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    rw [clock]
    cases ops with
    | bareIpShort _ _ _ _ link | bareIpWrap _ _ _ _ _ _ _ link => rwa [link]
    | ethShort _ _ _ _ _ chosen | ethV4 _ _ _ _ _ _ _ chosen => exact rests.send_to chosen
    | ethV6 _ _ _ _ _ _ _ _ _ _ chosen _ _ _ _ _ wrapped _ link => rw [link]; exact rests.wrap_resolved chosen wrapped

/-- **No timer of Link is due where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_link_rests (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) :
    TimersRest out.ifaceState.stack.link out.ifaceState.stack.last_now :=
  (run.rests (link_rest_kept laws) laws none here).2.2

#print axioms egress_loop_link_rests

end StackGlue.Poll
