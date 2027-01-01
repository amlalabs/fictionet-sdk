import LinkLayer.Top.Form.PlacesHeard
import LinkLayer.Top.ArriveReads
import StackProofs.Top.Glue.PollLinkSettingsStamped
import StackProofs.Top.Glue.PollPublicPollJoinState
import LinkLayer.Top.ArriveLimit
import LinkLayer.Top.LimitKept
import LinkLayer.Top.SendAnyLimit
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore

/-! # The receive limit in one native delivery

A frame within the limit is delivered as if there were none, and the limit stays. A
longer one reaches neither IP nor the transports: on Ethernet Link's clock moves to the
call, and the layers above are told that they may send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
open StackDriven.Prepare (ipTakes ipLayer)
open LinkLayerForm
open Machines.Calls (Stamped)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem sync_link_due_unlimited {s s' : stackOn! lm im} (run : Stack.sync_link_due lm.mem im.mem s = ok s') :
    Stack.sync_link_due lm.mem im.mem (unlimitedStack s) = ok (unlimitedStack s') ∧
      s'.link = s.link ∧ s'.ip = s.ip ∧ s'.last_now = s.last_now := by
  rw [StackEffect.sync_link_due_eq] at run ⊢
  simp only [LinkLayerTop.limited_due, LinkLayerTop.limited_arp_due]
  by_cases earlier : s.link.due < s.link.arp_due
  · rw [ite_eq_left earlier] at run
    cases Library.ok_inj run
    exact ⟨ite_eq_left earlier, rfl, rfl, rfl⟩
  · rw [ite_eq_right earlier] at run
    cases Library.ok_inj run
    exact ⟨ite_eq_right earlier, rfl, rfl, rfl⟩

/-- What a frame over the limit does. -/
structure OverLimitDelivery {U : Type} (above : Upper U) (s : stackOn! lm im) (u : U) (s' : stackOn! lm im) (u' : U) : Prop where
  link : (s.link.medium = .Ip ∧ s'.link = s.link) ∨
    (s.link.medium = .Ethernet ∧ fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok s'.link)
  ip : (ipLayer im).unblocked s.ip = ok s'.ip
  told : above.unblocked u = ok u'
  due : Stack.sync_link_due lm.mem im.mem { s with link := s'.link, ip := s'.ip } = ok s'

theorem deliver_frame_limit {U : Type} {above : Upper U} {s s' : stackOn! lm im} {u u' : U} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem above s u frame = ok (s', u')) :
    (frame.length ≤ s.link.receive_limit.val ∧ s'.link.receive_limit = s.link.receive_limit ∧
        Stack.deliver_frame lm.mem im.mem above (unlimitedStack s) u frame = ok (unlimitedStack s', u')) ∨
      (s.link.receive_limit.val < frame.length ∧ OverLimitDelivery above s u s' u') := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨answer, link⟩, arrived, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨mid, out⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, due, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have long (over : s.link.receive_limit.val < frame.length) (done : answer = .Done)
      (moved : (s.link.medium = .Ip ∧ link = s.link) ∨
        (s.link.medium = .Ethernet ∧ fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok link)) :
      s.link.receive_limit.val < frame.length ∧ OverLimitDelivery above s u next out := by
    subst done
    unfold Stack.link_took at went
    obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    obtain ⟨-, sameLink, sameIp, -⟩ := sync_link_due_unlimited due
    exact ⟨over, by rw [sameLink]; exact moved, by rw [sameIp]; exact ipRun, told, by rw [sameLink, sameIp]; exact due⟩
  have own := LinkLayerTop.receive_limit_eq lm.mem s.link
  rcases Nat.lt_or_ge s.link.receive_limit.val frame.length with over | fits
  · cases medium : s.link.medium with
    | Ip =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrived.symm.trans (LinkLayerTop.arrive_over_limit_bare medium own over))
      exact .inr (long over rfl (.inl ⟨medium, rfl⟩))
    | Ethernet =>
      obtain ⟨_, moved, dropped⟩ := LinkLayerTop.arrive_over_limit_ethernet (now := s.last_now) medium own over
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrived.symm.trans dropped)
      exact .inr (long over rfl (.inr ⟨medium, moved⟩))
  · have kept := LinkLayerTop.arrive_keeps_receive_limit arrived
    obtain ⟨_, compared, left⟩ := LinkLayerTop.arrive_any_limit own fits (by scalar_tac)
      (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX) arrived
    cases Library.ok_inj ((LinkLayerTop.set_receive_limit_eq ..).symm.trans left)
    refine .inl ⟨fits, ?_⟩
    have arrivedFree : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        lm.mem
        (unlimitedStack s).link (unlimitedStack s).last_now { bytes := frame } =
          ok (answer, LinkLayerTop.limited core.num.Usize.MAX link) :=
      compared
    suffices free : mid.link.receive_limit = s.link.receive_limit ∧ (match answer with
        | .Done =>
            Stack.link_took lm.mem im.mem above { unlimitedStack s with link := LinkLayerTop.limited core.num.Usize.MAX link } u
        | .Up packet => do
          let (o, i, upper2) ← deliver_ip_packet above im.mem s.ip u s.last_now packet
          match o with
          | none => ok ({ unlimitedStack s with link := LinkLayerTop.limited core.num.Usize.MAX link, ip := i }, upper2)
          | some why =>
            Stack.ip_refused lm.mem im.mem above
              { unlimitedStack s with link := LinkLayerTop.limited core.num.Usize.MAX link, ip := i } upper2 s.last_now why
        | .Held => do
          let upper2 ← above.unblocked u
          ok ({ unlimitedStack s with link := LinkLayerTop.limited core.num.Usize.MAX link }, upper2)
        | .Refused _ => ok ({ unlimitedStack s with link := LinkLayerTop.limited core.num.Usize.MAX link }, u)) =
          ok (unlimitedStack mid, out) by
      obtain ⟨dueFree, sameLink, -, -⟩ := sync_link_due_unlimited due
      refine ⟨by rw [sameLink]; exact free.1, ?_⟩
      unfold Stack.deliver_frame
      rw [arrivedFree, Std.bind_ok]
      cases answer <;>
        exact (congrArg (Std.bind · _) free.2).trans (by simp only [Std.bind_ok, Std.uncurry_apply_pair, dueFree])
    cases answer with
    | Done =>
      unfold Stack.link_took at went ⊢
      obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      exact ⟨kept, by simp only [ipRun, told, Std.bind_ok]⟩
    | Refused why => cases Library.ok_inj went; exact ⟨kept, rfl⟩
    | Held =>
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      exact ⟨kept, by simp only [told, Std.bind_ok]⟩
    | Up packet =>
      obtain ⟨⟨refusal, _, _⟩, handed, went⟩ := Library.bind_ok_inv went
      simp only [Std.uncurry_apply_pair] at went
      simp only [handed, Std.bind_ok, Std.uncurry_apply_pair]
      cases refusal with
      | none => cases Library.ok_inj went; exact ⟨kept, rfl⟩
      | some why =>
        unfold Stack.ip_refused at went ⊢
        obtain ⟨_, refused, went⟩ := Library.bind_ok_inv went
        obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
        cases Library.ok_inj went
        have free := (LinkLayerTop.refused_any_limit link core.num.Usize.MAX s.last_now why).trans
          ((congrArg (Std.bind · _) refused).trans (Std.bind_ok ..))
        have same_ := LinkLayerTop.refused_keeps_receive_limit (now := s.last_now) (why := why) refused
        refine ⟨same_.trans kept, ?_⟩
        refine (congrArg (Std.bind · _) free).trans ?_
        simp only [told, Std.bind_ok]

/-! ## Link's clock step, at the relation of each medium -/

variable {p : PublicProfile}

/-- A later time is a step of Link's history, at the relation of each size of Ethernet. -/
theorem configured_clock_step {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : p.link.State}
    {log : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkRelForMedium cfg deviceMtu .Ethernet link log h)
    (now : U64) :
    ∃ ticks, OnlyTime ((linkConfigRfc cfg).clock log now) ticks ∧
      configuredLinkRelForMedium cfg deviceMtu .Ethernet (LinkEffect.advancedLink link now) (log ++ ticks.map .normal) h := by
  have time : (LinkEffect.advancedNow link.now now).val = (linkConfigRfc cfg).clock log now := by
    rw [LinkEffect.advancedNow_val, ← configuredLinkRel_latest rel]; rfl
  unfold configuredLinkRelForMedium at rel ⊢
  dsimp only at rel ⊢
  split at rel <;> rename_i size
  · rw [ite_eq_left size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, next⟩ := rel.tick_to (targetClock := LinkEffect.advancedNow link.now now)
      (by rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
    exact ⟨ticks, time ▸ timed.1, next, limit⟩
  · rw [ite_eq_right size]
    obtain ⟨rel, limit⟩ := rel
    have below := rel.now_lt_max
    have value := LinkEffect.advancedNow_val link.now now
    obtain ⟨ticks, just, next⟩ := rel.tick_to (later := LinkEffect.advancedNow link.now now)
      (by omega) (by omega)
    exact ⟨ticks, time ▸ just.1, next, limit⟩

/-- A later time is a step of Link's history, at the relation of each size of Ethernet. -/
theorem configured_clock_step_with_arp_record {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : p.link.State}
    {log : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkRelForMedium cfg deviceMtu .Ethernet link log h)
    (now : U64) (within : link.now.val < U64.max) :
    ∃ ticks, OnlyTime ((linkConfigRfc cfg).clock log now) ticks ∧
      configuredLinkRelForMedium cfg deviceMtu .Ethernet (LinkEffect.advancedLink link now) (log ++ ticks.map .normal) h ∧
      (LinkArpRecord cfg link log →
        LinkArpRecord cfg (LinkEffect.advancedLink link now) (log ++ ticks.map .normal)) := by
  have time : (LinkEffect.advancedNow link.now now).val = (linkConfigRfc cfg).clock log now := by
    rw [LinkEffect.advancedNow_val, ← configuredLinkRel_latest rel]; rfl
  have lower : link.now.val ≤ (LinkEffect.advancedNow link.now now).val := by
    rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _
  have upper : (LinkEffect.advancedNow link.now now).val < U64.max := by
    rw [LinkEffect.advancedNow_val]
    have clamped : min now.val (U64.max - 1) < U64.max := by omega
    exact Nat.max_lt.mpr ⟨clamped, within⟩
  unfold configuredLinkRelForMedium at rel ⊢
  dsimp only at rel ⊢
  split at rel <;> rename_i size
  · rw [ite_eq_left size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, stage, record⟩ :=
      (LinkClockRel.of_linkConfigRel rel).later_with_arp_record lower upper
    obtain ⟨cs, stage⟩ := stage
    exact ⟨ticks, time ▸ timed.1, ⟨⟨cs, stage.at_target⟩, limit⟩, record⟩
  · rw [ite_eq_right size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, stage, record⟩ :=
      (DisabledV6EthClockRel.of_configRel rel).later_with_arp_record lower upper
    exact ⟨ticks, time ▸ timed.1, ⟨stage.at_target, limit⟩, record⟩

/-- After a frame over the limit Link is at its history again, with nothing passed: the call's clock is past the
one the history had reached. What Link logs there is normal and on that clock. -/
theorem OverLimitDelivery.linkWentWithArpRecord {U : Type} {above : Upper U} {s s' : stackOn! p.link p.ip} {u u' : U}
    (over : OverLimitDelivery above s u s' u') {m : PublicModel p} (medium : s.link.medium = m.base.medium)
    {link : p.link.State} (from_ : link = (unlimitedStack s).link ∨
      ∃ target, m.base.linkClock.Stage (unlimitedStack s).link target m.linkLog m.linkEvents ∧
        target.val ≤ (Machines.callNow s.last_now).val ∧ link = m.base.linkClock.atTarget (unlimitedStack s).link target)
    (rel : m.base.link.Rel₁ link m.linkLog m.linkEvents) :
    ∃ es, m.base.link.Rel₁ (unlimitedStack s').link (m.linkLog ++ es) m.linkEvents ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ Stamped m.linkRules m.linkLog s.last_now (m.linkLog ++ es) ∧
      (m.base.medium = .Ethernet → link.now.val < U64.max → LinkArpRecord m.base.linkCfg link m.linkLog →
        LinkArpRecord m.base.linkCfg (unlimitedStack s').link (m.linkLog ++ es)) ∧
      LinkPlacesHeard m.base.linkCfg m.linkLog es := by
  have bridge : p.link.takes.arrive (unlimitedStack s).link s.last_now { bytes := Slice.new U8 } =
      p.link.takes.arrive link s.last_now { bytes := Slice.new U8 } := by
    rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
    · rfl
    · exact m.base.linkClock.arrive_bridge _ staged reached
  have kind : link.medium = s.link.medium := by
    rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
    · exact LinkLayerTop.limited_medium ..
    · exact (m.base.linkClock.atTarget_fields staged).1.trans (LinkLayerTop.limited_medium ..)
  rcases over.link with ⟨ip, same_⟩ | ⟨ethernet, same_⟩
  · rw [LinkLayerTop.arrive_empty_bare ((LinkLayerTop.limited_medium ..).trans ip),
      LinkLayerTop.arrive_empty_bare (kind.trans ip)] at bridge
    have whole : (unlimitedStack s').link = link := by
      change LinkLayerTop.limited core.num.Usize.MAX s'.link = _
      rw [same_]; exact (Library.ok_pair_inj bridge).2
    exact ⟨[], by rw [whole, List.append_nil]; exact rel, by simp, by rw [List.append_nil]; exact .refl _ _,
      fun eth => (by rw [← medium, ip] at eth; cases eth), .quiet (by simp)⟩
  · rw [LinkLayerTop.arrive_empty ((LinkLayerTop.limited_medium ..).trans ethernet),
      LinkLayerTop.arrive_empty (kind.trans ethernet)] at bridge
    have whole : (unlimitedStack s').link = LinkEffect.advancedLink link s.last_now := by
      rw [← (Library.ok_pair_inj bridge).2]
      change LinkLayerTop.limited core.num.Usize.MAX s'.link = _
      refine (Library.ok_inj ((LinkEffect.advance_eq ..).symm.trans ((LinkLayerTop.advance_any_limit ..).trans ?_))).symm
      rw [same_]; exact Std.bind_ok ..
    have shape := m.base.linkRel
    rw [← medium, ethernet] at shape
    obtain ⟨ticks, just, next, record⟩ :
        ∃ ticks, OnlyTime ((linkConfigRfc m.base.linkCfg).clock m.linkLog s.last_now) ticks ∧
          configuredLinkRelForMedium m.base.linkCfg m.base.mtu .Ethernet
            (LinkEffect.advancedLink link s.last_now) (m.linkLog ++ ticks.map .normal) m.linkEvents ∧
          (link.now.val < U64.max → LinkArpRecord m.base.linkCfg link m.linkLog →
            LinkArpRecord m.base.linkCfg (LinkEffect.advancedLink link s.last_now) (m.linkLog ++ ticks.map .normal)) := by
      by_cases within : link.now.val < U64.max
      · obtain ⟨ticks, just, next, record⟩ := configured_clock_step_with_arp_record (shape ▸ rel) s.last_now within
        exact ⟨ticks, just, next, fun _ => record⟩
      · obtain ⟨ticks, just, next⟩ := configured_clock_step (shape ▸ rel) s.last_now
        exact ⟨ticks, just, next, fun clock => (within clock).elim⟩
    change configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu .Ethernet True
      (LinkEffect.advancedLink link s.last_now) (m.linkLog ++ ticks.map .normal) m.linkEvents at next
    rw [← shape, ← whole] at next
    rw [← m.base.linkRfc] at just
    exact ⟨_, next, linkEvNormal_map_normal ticks, m.base.settings_stamped rel next (onlyTime_settings just)
      (requestsPutOff_of_no_request6 fun _ _ _ _ here => by
        obtain ⟨_, _, same⟩ := List.mem_map.mp here
        cases same),
      fun _ within kept => whole.symm ▸ record within kept, .settings (onlyTime_settings just)⟩

#print axioms OverLimitDelivery.linkWentWithArpRecord

#print axioms deliver_frame_limit
end StackGlue.Poll
