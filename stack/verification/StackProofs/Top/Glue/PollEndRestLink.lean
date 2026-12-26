import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.NoneDue
import LinkLayer.Top.TimersRest
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollEndRest
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit
import StackProofs.Top.Glue.PollTcpSentLinkQuietLeaves
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerStaged
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! # What Link has left to do where the egress loop ends

A drain of the lower layers that has nothing to send ends with a `prepare` of Link that has nothing to send, and what
the transports send after it keeps what that `prepare` left. So when no step of the loop answered Full, no timer of
Neighbor Discovery is due at the clock of the stack in the state the loop left (`egress_loop_link_rests`), and Link's
wake is after that clock (`egress_loop_link_later`). The loop stops only when Link has no notice for IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm
open StackDriven.Prepare (linkTakes)
open fictionet_layer_link (Link.send_to Link.wrap_resolved)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty : Bool}

/-- A preparation of the lower layers that found nothing ends with a `prepare` of Link that found nothing. -/
private theorem last_link_prepare {R MB : Usize} {s mid : Stack R MB} {lh : List PollLinkEv} {ih : List IpLayerTop.IpEv}
    {c : _root_.Link.Calls.Config} {Rel : StackDriven.LinkState → List LinkConfigEv → LinkCrossed → Prop}
    {l : List LinkConfigEv} {h : LinkCrossed} (logs : LogsOwn c _root_.Link.Calls.linkReading Rel)
    (prepared : ColdWildcardLowerPrepared s mid none lh ih) (rel : Rel s.link l h) :
    ∃ link l' h', Rel link l' h' ∧ linkTakes.LayerInst.prepare link s.last_now = ok (none, mid.link) := by
  have asked {rq : fictionet_interface_packets.Frame U32} {link headed : StackDriven.LinkState} {answer}
      (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (header : linkTakes.LayerInst.header link rq = ok (answer, headed)) : ∃ l' h', Rel headed l' h' := by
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

/-- Link after a `prepare` at `t` that had nothing to send, from a state of one of its three kinds. The proofs of the
three kinds take any receive limit. -/
def LinkIdleAt (after : StackDriven.LinkState) (t : U64) : Prop :=
  ∃ c link limit l h, linkTakes.LayerInst.prepare link t = ok (none, { after with receive_limit := limit }) ∧
    (LinkConfigRel c link l h ∨ DisabledV6EthConfigRel c link l h ∧ after.device_mtu.val < 1280 ∨
      BareIpLogRel True c link l h ∧ after.medium = .Ip)

/-- A step below the transports that had nothing to send. -/
theorem PublicLoopState.lower_nothing_link (laws : PublicPollStepLaws p) {s : p.Iface} {dev dev' : p.D}
    {set : p.Sockets} {stack : Stack p.R p.MB} (here : PublicLoopState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (.Nothing, stack, dev')) :
    LinkIdleAt stack.link stack.last_now ∧ stack.link.deferred = .Never ∧
      stack.link.now.val ≤ stack.last_now.val ∧ stack.last_now.val < U64.max / 2 := by
  obtain ⟨m, at_, _⟩ := here
  obtain ⟨_, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨s, dev, set⟩) run m at_
  refine ⟨?_, there.lower.called.never_deferred, there.lower.ready.linkClock, there.clock_early⟩
  have medium := there.lower.medium
  have mtu := (PublicBase.device_mtus _ there.lower.lower).2
  rw [follows.base] at medium mtu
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
  replace prepared :=
    ColdWildcardLowerPrepared.of_link_prepare_eq (s := { unlimitedStack s.stack with link }) asks prepared
  rw [clock]
  cases kind : m.base.medium with
  | Ip =>
    rw [kind] at rel
    obtain ⟨_, _, _, rel, last⟩ := last_link_prepare (bareIpLog_logsOwn _) prepared rel.1
    exact ⟨_, _, _, _, _, last, .inr (.inr ⟨rel, medium.trans kind⟩)⟩
  | Ethernet =>
    simp only [kind, configuredLinkLogRelForMedium] at rel
    split at rel
    · obtain ⟨_, _, _, rel, last⟩ := last_link_prepare (linkConfigRel_logsOwn _) prepared rel.1
      exact ⟨_, _, _, _, _, last, .inl rel⟩
    · rename_i small
      obtain ⟨_, _, _, rel, last⟩ := last_link_prepare (disabledV6EthConfigRel_logsOwn _) prepared rel.1
      exact ⟨_, _, _, _, _, last, .inr (.inl ⟨rel, mtu.trans_lt (not_le.mp small)⟩)⟩

/-- What a `prepare` of Link that had nothing to send leaves, and a packet sent by Link after it keeps. -/
theorem link_kept (laws : PublicPollStepLaws p) {Kept : StackDriven.LinkState → U64 → Prop}
    (prepare : ∀ {after t}, LinkIdleAt after t → after.deferred = .Never → after.now.val ≤ t.val →
      t.val < U64.max / 2 → Kept after t)
    (send_to : ∀ {s mid rq answer t}, Kept s t → Link.send_to linkMem s rq = ok (answer, mid) → Kept mid t)
    (wrap_resolved : ∀ {s mid s' rq mac out out' t}, Kept s t → Link.send_to linkMem s rq = ok (.Now mac, mid) →
      Link.wrap_resolved linkMem mid t rq mac out = ok (s', out') → Kept s' t) :
    RestKept p isIp now fun stack => Kept stack.link stack.last_now where
  lower := fun here run =>
    let ⟨idle, never, clock, early⟩ := here.lower_nothing_link laws run
    prepare idle never clock early
  tcp := fun rests step => by
    cases isIp with
    | true =>
      obtain ⟨link, _, clock⟩ := tcp_step_sent_bareIp_link_eq p.driver p.tcp p.udp step
      rwa [link, clock]
    | false =>
      obtain ⟨clock, _, _, chosen, ⟨link, _⟩ | ⟨_, _, _, _, wrapped, _⟩⟩ :=
        tcp_step_sent_eth_link_decomp p.driver p.tcp p.udp step
      · rw [link, clock]; exact send_to rests chosen
      · rw [clock]; exact wrap_resolved rests chosen wrapped
  udp := fun rests step => by
    obtain ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    rw [clock]
    cases ops with
    | bareIpShort _ _ _ _ link | bareIpWrap _ _ _ _ _ _ _ link => rwa [link]
    | ethShort _ _ _ _ _ chosen | ethV4 _ _ _ _ _ _ _ chosen => exact send_to rests chosen
    | ethV6 _ _ _ _ _ _ _ _ _ _ chosen _ _ _ _ _ wrapped _ link => rw [link]; exact wrap_resolved rests chosen wrapped

theorem link_rest_kept (laws : PublicPollStepLaws p) :
    RestKept p isIp now fun stack => TimersRest stack.link stack.last_now :=
  link_kept laws (fun ⟨_, _, _, _, _, run, kind⟩ never _ early => kind.elim
      (fun rel => (rel.rests_of_prepare run never (by omega)).any_limit)
      (·.elim (fun small => .inr (.inl small.2)) fun bare => .inl bare.2))
    TimersRest.send_to TimersRest.wrap_resolved

theorem link_none_due_kept (laws : PublicPollStepLaws p) :
    RestKept p isIp now fun stack => NoneDue stack.link stack.last_now :=
  link_kept laws (fun {after _} ⟨_, _, limit, _, _, run, kind⟩ never clock early =>
      show NoneDue { after with receive_limit := limit } _ from
        kind.elim (·.none_due early clock run never)
          (·.elim (·.1.none_due early clock run never) (·.1.none_due early clock run)))
    NoneDue.send_to fun rests chosen => (rests.send_to chosen).wrap_resolved

variable {start out : p.State} {before changed noFull : Bool}

/-- **No timer of Link is due where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_link_rests (laws : PublicPollStepLaws p)
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) :
    TimersRest out.ifaceState.stack.link out.ifaceState.stack.last_now :=
  (run.rests (link_rest_kept laws) laws none here).2.2

/-- **Link's wake is past the clock where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_link_later (laws : PublicPollStepLaws p)
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) {wake : U64}
    (woke : linkTakes.LayerInst.wake out.ifaceState.stack.link = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨-, quiet, rests⟩ := run.rests (link_none_due_kept laws) laws none here
  exact rests.wake_later (by have := (Bool.or_eq_false_iff.mp quiet).2; scalar_tac) woke

end StackGlue.Poll
