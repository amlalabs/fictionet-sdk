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
import StackProofs.Top.Glue.TransportStepFullLink

/-! # What Link has left to do where the egress loop ends

A step below the transports that sends nothing asks Link last for a frame of its own, or for the header of IP's frame
(`PublicLowerState.lower_unsent_link`). With nothing to send that is a `prepare` with nothing to send, and what the
transports send after it keeps what that `prepare` left. So when no step of the loop answered Full, no timer of
Neighbor Discovery is due at the clock of the stack in the state the loop left (`egress_loop_link_rests`), and Link's
wake is after that clock (`egress_loop_link_later`). The loop stops only when Link has no notice for IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link (Link.send_to Link.wrap_resolved)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- What a preparation of the lower layers leaves of Link, by its last `prepare` of it, which answered `answer` in the
state `after`: that state, or IP's frame took its header since. `idle` says that no layer had a frame. -/
def LeftByPrepare (answer : Option (layer.Header fictionet_interface_frames.Device)) (after last : p.link.State)
    (idle : Prop) : Prop :=
  last = after ∧ (answer = none ↔ idle) ∨
    (answer = none ∧ ¬ idle) ∧ ∃ rq sent, p.link.takes.LayerInst.header after rq = ok (sent, last)

/-- Medium and MTU are those the `prepare` left. -/
private theorem LeftByPrepare.same {answer} {after last : p.link.State} {idle : Prop} (left : LeftByPrepare answer after last idle) :
    last.medium = after.medium ∧ last.device_mtu = after.device_mtu := by
  obtain ⟨rfl, _⟩ | ⟨_, _, _, header⟩ := left
  · exact ⟨rfl, rfl⟩
  · rw [LinkEffect.header_frame p.link.mem header]; exact ⟨rfl, rfl⟩

/-- The last `prepare` of Link that a preparation of the lower layers made. -/
private theorem last_link_prepare {im : IpMemory} {s mid : stackOn! p.link im} {plan : Option tx.LowerStep}
    {lh : List PollLinkEv} {ih : List IpLayerTop.IpEv}
    {c : _root_.Link.Calls.Config} {Rel : p.link.State → List LinkConfigEv → LinkCrossed → Prop}
    {l : List LinkConfigEv} {h : LinkCrossed} (logs : LogsOwn c _root_.Link.Calls.linkReading Rel)
    (prepared : ColdWildcardLowerPrepared s mid plan lh ih) (rel : Rel s.link l h) :
    ∃ answer after link l' h', Rel link l' h' ∧ p.link.takes.LayerInst.prepare link s.last_now = ok (answer, after) ∧
      LeftByPrepare answer after mid.link (plan = none) := by
  have asked {rq : fictionet_interface_packets.Frame U32} {link headed : p.link.State} {answer}
      (idle : p.link.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
      (header : p.link.takes.LayerInst.header link rq = ok (answer, headed)) : ∃ l' h', Rel headed l' h' := by
    obtain ⟨_, _, _, ran, rel, -⟩ := logs.prepare s.last_now rel
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    obtain ⟨_, _, ran, rel, -⟩ := logs.header rq rel
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans header)
    exact ⟨_, _, rel⟩
  cases prepared with
  | idle run => exact ⟨_, _, _, _, _, rel, run, .inl ⟨rfl, by simp⟩⟩
  | link run => exact ⟨_, _, _, _, _, rel, run, .inl ⟨rfl, by simp⟩⟩
  | ip idle _ header => exact ⟨_, _, _, _, _, rel, idle, .inr ⟨⟨rfl, nofun⟩, _, _, header⟩⟩
  | refused idle _ header _ again =>
    obtain ⟨_, _, rel⟩ := asked idle header
    exact ⟨_, _, _, _, _, rel, again, .inl ⟨rfl, by simp⟩⟩
  | deferred idle _ header wanted again =>
    obtain ⟨_, _, rel⟩ := asked idle header
    rcases wanted with wanted | ⟨rfl, -⟩
    · obtain ⟨_, _, ran, rel, -⟩ := logs.want s.last_now _ rel
      obtain rfl := Library.ok_inj (ran.symm.trans (LinkLayerTop.want_of_want_retry _ wanted))
      exact ⟨_, _, _, _, _, rel, again, .inl ⟨rfl, by simp⟩⟩
    · exact ⟨_, _, _, _, _, rel, again, .inl ⟨rfl, by simp⟩⟩

/-- Link after a `prepare` at `t` that answered `answer`, from a state of one of its three kinds. -/
def LinkPreparedAt (answer : Option (layer.Header fictionet_interface_frames.Device)) (after : p.link.State)
    (t : U64) : Prop :=
  ∃ c link l h, p.link.takes.LayerInst.prepare link t = ok (answer, after) ∧
    (LinkConfigRel c link l h ∨ DisabledV6EthConfigRel c link l h ∧ after.device_mtu.val < 1280 ∨
      BareIpLogRel True c link l h ∧ after.medium = .Ip)

/-- A step below the transports that sent nothing: it had nothing to send, or the device took no frame. -/
theorem PublicLowerState.lower_unsent_link (laws : PublicPollStepLaws p) {s : p.Iface} {dev dev' : p.D}
    {set : p.Sockets} {stack : stackOn! p.link p.ip} {went : iface.Went} (here : PublicLowerState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev')) (unsent : went ≠ .Sent) :
    (∃ answer after, LinkPreparedAt answer after stack.last_now ∧
      LeftByPrepare answer after (unlimitedStack stack).link (went = .Nothing)) ∧ (unlimitedStack stack).link.deferred = .Never ∧
      (unlimitedStack stack).link.now.val ≤ stack.last_now.val ∧ stack.last_now.val < U64.max / 2 := by
  obtain ⟨⟨⟨m, at_, _⟩, _⟩, settled⟩ := here
  obtain ⟨_, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨s, dev, set⟩) run settled m at_
  refine ⟨?_, (there.lower.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq ..)).never_deferred,
    there.lower.ready.any_limit.linkClock, there.clock_early⟩
  have medium := there.lower.medium
  have mtu := (PublicBase.device_mtus _ there.lower.lower).2
  rw [follows.base] at medium mtu
  have ready : LowerStackReady (unlimitedStack s.stack) := at_.lower.ready.any_limit
  obtain ⟨target, staged⟩ := at_.lower.lower.staged ready at_.lower.maxTime
  obtain ⟨plan, planned, idle⟩ := lower_step_unsent_prepared (lower_step_unlimited run).1 unsent
  obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run ready planned
  have clock : stack.last_now = s.stack.last_now := congrArg (·.last_now) same
  obtain ⟨link, asks, rel⟩ : ∃ link, p.link.takes.LayerInst.prepare link s.stack.last_now =
      p.link.takes.LayerInst.prepare (unlimitedStack s.stack).link s.stack.last_now ∧
      configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True link m.linkLog m.linkEvents :=
    ⟨_, (m.base.linkClock.prepare_bridge staged.link staged.targetTime).symm,
      by rw [← m.base.linkRel]; exact m.base.linkClock.at_target staged.link⟩
  replace prepared :=
    ColdWildcardLowerPrepared.of_link_prepare_eq (s := { unlimitedStack s.stack with link }) asks prepared
  rw [clock, ← idle]
  cases kind : m.base.medium with
  | Ip =>
    rw [kind] at rel
    obtain ⟨_, _, _, _, _, rel, last, left⟩ := last_link_prepare (bareIpLog_logsOwn _) prepared rel.1
    exact ⟨_, _, ⟨_, _, _, _, last, .inr (.inr ⟨rel, left.same.1.symm.trans
      ((LinkLayerTop.limited_medium ..).trans (medium.trans kind))⟩)⟩, left⟩
  | Ethernet =>
    simp only [kind, configuredLinkLogRelForMedium] at rel
    split at rel
    · obtain ⟨_, _, _, _, _, rel, last, left⟩ := last_link_prepare (linkConfigRel_logsOwn _) prepared rel.1
      exact ⟨_, _, ⟨_, _, _, _, last, .inl rel⟩, left⟩
    · rename_i small
      obtain ⟨_, _, _, _, _, rel, last, left⟩ := last_link_prepare (disabledV6EthConfigRel_logsOwn _) prepared rel.1
      exact ⟨_, _, ⟨_, _, _, _, last, .inr (.inl ⟨rel, (congrArg UScalar.val (left.same.2.symm.trans
        (LinkReceiveLimit.limited_device_mtu ..))).trans_lt (mtu.trans_lt (not_le.mp small))⟩)⟩, left⟩

/-- What a `prepare` of Link that had nothing to send leaves, and a packet sent by Link after it keeps. -/
theorem link_kept (laws : PublicPollStepLaws p) {Kept : p.link.State → U64 → Prop}
    (prepare : ∀ {after t}, LinkPreparedAt none after t → after.deferred = .Never → after.now.val ≤ t.val →
      t.val < U64.max / 2 → Kept after t)
    (any_limit : ∀ {s t}, Kept (LinkLayerTop.limited core.num.Usize.MAX s) t → Kept s t)
    (send_to : ∀ {s mid rq answer t}, Kept s t → Link.send_to p.link.mem s rq = ok (answer, mid) → Kept mid t)
    (wrap_resolved : ∀ {s mid s' rq mac out out' t}, Kept s t → Link.send_to p.link.mem s rq = ok (.Now mac, mid) →
      Link.wrap_resolved p.link.mem mid t rq mac out = ok (s', out') → Kept s' t) :
    RestKept p isIp now fun stack => Kept stack.link stack.last_now where
  lookups := fun kept => kept
  lower := fun here run =>
    let ⟨⟨_, _, prepared, left⟩, never, clock, early⟩ := here.lower_unsent_link laws run nofun
    let ⟨same, idle⟩ := left.resolve_right fun sent => sent.1.2 rfl
    any_limit (prepare (show LinkPreparedAt none (unlimitedStack _).link _ from idle.mpr rfl ▸ same ▸ prepared) never clock early)
  tcp := fun rests on step => by
    obtain rfl | rfl := on
    case inr =>
      obtain ⟨clock, -, same | ⟨_, _, chosen⟩⟩ := tcp_step_full_link step
      · rwa [same, clock]
      · rw [clock]; exact send_to rests chosen
    cases isIp with
    | true =>
      obtain ⟨link, _, clock⟩ := tcp_step_sent_bareIp_link_eq p.driver p.tcp p.udp step
      rwa [link, clock]
    | false =>
      obtain ⟨stayed, -⟩ | ⟨clock, _, _, chosen, ⟨link, _⟩ | ⟨_, _, _, _, wrapped, _⟩⟩ :=
        tcp_step_sent_eth_link_decomp p.driver p.tcp p.udp step
      · obtain ⟨link, -, clock⟩ := stayed.link
        rwa [link, clock]
      · rw [link, clock]; exact send_to rests chosen
      · rw [clock]; exact wrap_resolved rests chosen wrapped
  udp := fun rests on step => by
    obtain rfl | rfl := on
    case inr =>
      obtain ⟨clock, -, same | ⟨_, _, chosen⟩⟩ := udp_step_full_link step
      · rwa [same, clock]
      · rw [clock]; exact send_to rests chosen
    obtain ⟨stayed, -⟩ | ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    · obtain ⟨link, -, clock⟩ := stayed.link
      rwa [link, clock]
    rw [clock]
    cases ops with
    | bareIpShort _ _ _ _ link | bareIpWrap _ _ _ _ _ _ _ link => rwa [link]
    | ethShort _ _ _ _ _ chosen | ethV4 _ _ _ _ _ _ _ chosen => exact send_to rests chosen
    | ethV6 _ _ _ _ _ _ _ _ _ _ chosen _ _ _ _ _ wrapped _ link => rw [link]; exact wrap_resolved rests chosen wrapped

theorem LinkPreparedAt.rests {after : p.link.State} {t : U64} :
    LinkPreparedAt none after t → after.deferred = .Never → t.val < U64.max / 2 → TimersRest after t :=
  fun ⟨_, _, _, _, run, kind⟩ never early => kind.elim
    (fun rel => rel.rests_of_prepare run never (by omega))
    (·.elim (fun small => .inr (.inl small.2)) fun bare => .inl bare.2)

theorem link_rest_kept (laws : PublicPollStepLaws p) :
    RestKept p isIp now fun stack => TimersRest stack.link stack.last_now :=
  link_kept laws (fun prepared never _ early => prepared.rests never early) TimersRest.any_limit.mp TimersRest.send_to
    TimersRest.wrap_resolved

theorem link_none_due_kept (laws : PublicPollStepLaws p) :
    RestKept p isIp now fun stack => NoneDue stack.link stack.last_now :=
  link_kept laws (fun ⟨_, _, _, _, run, kind⟩ never clock early => kind.elim (·.none_due early clock run never)
      (·.elim (·.1.none_due early clock run never) (·.1.none_due early clock run)))
    (fun none_ => by simpa only [NoneDue, LinkReceiveLimit.limited_now, LinkLayerTop.limited_owed_len, LinkLayerTop.limited_due,
      LinkLayerTop.limited_owed_up_len, LinkLayerTop.limited_arp_due] using none_)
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
    (woke : p.link.takes.LayerInst.wake out.ifaceState.stack.link = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨-, quiet, rests⟩ := run.rests (link_none_due_kept laws) laws none here
  exact rests.wake_later (StackEffect.of_owes_nothing quiet).2 woke

end StackGlue.Poll
