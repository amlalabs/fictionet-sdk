import StackProofs.Top.Glue.PollLinkSettingsStamped
import StackProofs.Top.Glue.PollPublicPollJoinState
import LinkLayer.Effect.ReceiveLimit.Arrive
import LinkLayer.Effect.ReceiveLimit.EgressRefused
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore

/-! # The receive limit in one native delivery

A frame within the limit is delivered as if there were none, and the limit stays. A
longer one reaches neither IP nor the transports: on Ethernet Link's clock moves to the
call, and the layers above are told that they may send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState
open StackDriven.Prepare (ipTakes ipLayer)
open LinkLayerForm
open Machines.Calls (Stamped)
open LinkReceiveLimit (unboundedReceive unboundedReceive_refused public_link_receive_of_run)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem sync_link_due_unlimited {s s' : Stack R MB} (run : Stack.sync_link_due s = ok s') :
    Stack.sync_link_due (unlimitedStack s) = ok (unlimitedStack s') ∧
      s'.link = s.link ∧ s'.ip = s.ip ∧ s'.last_now = s.last_now := by
  rw [StackEffect.sync_link_due_eq] at run ⊢
  by_cases earlier : s.link.due < s.link.arp_due
  · rw [ite_eq_left earlier] at run
    cases Library.ok_inj run
    exact ⟨ite_eq_left earlier, rfl, rfl, rfl⟩
  · rw [ite_eq_right earlier] at run
    cases Library.ok_inj run
    exact ⟨ite_eq_right earlier, rfl, rfl, rfl⟩

/-- What a frame over the limit does. -/
structure OverLimitDelivery {U : Type} (above : Upper U) (s : Stack R MB) (u : U) (s' : Stack R MB) (u' : U) : Prop where
  link : (s.link.medium = .Ip ∧ s'.link = s.link) ∨
    (s.link.medium = .Ethernet ∧ s'.link = LinkEffect.advancedLink s.link (Machines.callNow s.last_now))
  ip : (ipLayer R MB).unblocked s.ip = ok s'.ip
  told : above.unblocked u = ok u'
  due : Stack.sync_link_due { s with link := s'.link, ip := s'.ip } = ok s'

theorem deliver_frame_limit {U : Type} {above : Upper U} {s s' : Stack R MB} {u u' : U} {frame : Slice U8}
    (run : Stack.deliver_frame above s u frame = ok (s', u')) :
    (frame.length ≤ s.link.receive_limit.val ∧ s'.link.receive_limit = s.link.receive_limit ∧
        Stack.deliver_frame above (unlimitedStack s) u frame = ok (unlimitedStack s', u')) ∨
      (s.link.receive_limit.val < frame.length ∧ OverLimitDelivery above s u s' u') := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨answer, link⟩, arrived, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨mid, out⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, due, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have long (over : s.link.receive_limit.val < frame.length) (done : answer = .Done)
      (moved : (s.link.medium = .Ip ∧ link = s.link) ∨
        (s.link.medium = .Ethernet ∧ link = LinkEffect.advancedLink s.link (Machines.callNow s.last_now))) :
      s.link.receive_limit.val < frame.length ∧ OverLimitDelivery above s u next out := by
    subst done
    unfold Stack.link_took at went
    obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    obtain ⟨-, sameLink, sameIp, -⟩ := sync_link_due_unlimited due
    exact ⟨over, by rw [sameLink]; exact moved, by rw [sameIp]; exact ipRun, told, by rw [sameLink, sameIp]; exact due⟩
  cases public_link_receive_of_run arrived with
  | oversizedIp over medium => exact .inr (long over rfl (.inl ⟨medium, rfl⟩))
  | oversizedEthernet over medium => exact .inr (long over rfl (.inr ⟨medium, rfl⟩))
  | fitting fits compared kept =>
    refine .inl ⟨fits, ?_⟩
    have arrivedFree : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        (unlimitedStack s).link (unlimitedStack s).last_now { bytes := frame } = ok (answer, unboundedReceive link) :=
      compared
    suffices free : mid.link.receive_limit = s.link.receive_limit ∧ (match answer with
        | .Done => Stack.link_took above { unlimitedStack s with link := unboundedReceive link } u
        | .Up packet => do
          let (o, i, upper2) ← deliver_ip_packet above s.ip u s.last_now packet
          match o with
          | none => ok ({ unlimitedStack s with link := unboundedReceive link, ip := i }, upper2)
          | some why =>
            Stack.ip_refused above { unlimitedStack s with link := unboundedReceive link, ip := i } upper2 s.last_now why
        | .Held => do
          let upper2 ← above.unblocked u
          ok ({ unlimitedStack s with link := unboundedReceive link }, upper2)
        | .Refused _ => ok ({ unlimitedStack s with link := unboundedReceive link }, u)) = ok (unlimitedStack mid, out) by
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
      exact ⟨kept, by simp only [ipRun, told, Std.bind_ok]; rfl⟩
    | Refused why => cases Library.ok_inj went; exact ⟨kept, rfl⟩
    | Held =>
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      exact ⟨kept, by simp only [told, Std.bind_ok]; rfl⟩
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
        obtain ⟨free, same_⟩ := unboundedReceive_refused refused
        refine ⟨same_.trans kept, ?_⟩
        refine (congrArg (Std.bind · _) free).trans ?_
        simp only [told, Std.bind_ok]
        rfl

/-! ## Link's clock step, at the relation of each medium -/

/-- The empty frame: Link moves its clock and reads nothing. -/
theorem link_arrive_empty {link : ArrayLink} (medium : link.medium = .Ethernet) (now : U64) :
    linkTakes.arrive link now { bytes := Slice.new U8 } =
      ok (.Done, LinkEffect.advancedLink link (Machines.callNow now)) := by
  have self_ : { link with medium := .Ethernet } = link := by rw [← medium]
  have none_ : ¬ Slice.len (Slice.new U8) > link.receive_limit := by simp
  refine (LinkEffect.arrive_effect Mem link now _ _).mpr
    (.short (now1 := Machines.callNow now) (s1 := LinkEffect.advancedLink link (Machines.callNow now))
      (Machines.call_time_eq now) medium (by rw [self_, LinkEffect.advance_eq]) none_ ?_ ?_ ?_)
  · unfold fictionet_layer_link.Link.unicast4_here; simp [fictionet_layer_link.MIN_FRAME]
  · simp [fictionet_layer_link.MIN_FRAME]
  · unfold fictionet_layer_link.Link.arrive_short fictionet_layer_link.complete_short
    simp [fictionet_layer_link.HEADER]

/-- On a bare IP link the empty frame changes nothing. -/
theorem link_arrive_empty_ip {link : ArrayLink} (medium : link.medium = .Ip) (now : U64) :
    ∃ answer, linkTakes.arrive link now { bytes := Slice.new U8 } = ok (answer, link) := by
  have self_ : { link with medium := .Ip } = link := by rw [← medium]
  have none_ : ¬ Slice.len (Slice.new U8) > link.receive_limit := by simp
  obtain ⟨answer, read⟩ : ∃ answer, fictionet_layer_link.arrive_ip (Slice.new U8)
      (decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU)) = ok answer := by
    unfold fictionet_layer_link.arrive_ip
    simp [core.slice.Slice.is_empty]
  have run := (LinkEffect.arrive_effect Mem link now _ _).mpr (.ip (Machines.call_time_eq now) medium none_ read)
  rw [self_] at run
  exact ⟨answer, run⟩

variable {p : PublicProfile}

/-- A later time is a step of Link's history, at the relation of each size of Ethernet. -/
theorem configured_clock_step {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : ArrayLink}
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
theorem configured_clock_step_with_arp_record {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : ArrayLink}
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
theorem OverLimitDelivery.linkWentWithArpRecord {U : Type} {above : Upper U} {s s' : Stack p.R p.MB} {u u' : U}
    (over : OverLimitDelivery above s u s' u') {m : PublicModel p} (medium : s.link.medium = m.base.medium)
    {link : StackDriven.LinkState} (from_ : link = (unlimitedStack s).link ∨
      ∃ target, m.base.linkClock.Stage (unlimitedStack s).link target m.linkLog m.linkEvents ∧
        target.val ≤ (Machines.callNow s.last_now).val ∧ link = m.base.linkClock.atTarget (unlimitedStack s).link target)
    (rel : m.base.link.Rel₁ link m.linkLog m.linkEvents) :
    ∃ es, m.base.link.Rel₁ (unlimitedStack s').link (m.linkLog ++ es) m.linkEvents ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ Stamped m.linkRules m.linkLog s.last_now (m.linkLog ++ es) ∧
      (m.base.medium = .Ethernet → link.now.val < U64.max → LinkArpRecord m.base.linkCfg link m.linkLog →
        LinkArpRecord m.base.linkCfg (unlimitedStack s').link (m.linkLog ++ es)) := by
  have bridge : linkTakes.arrive (unlimitedStack s).link s.last_now { bytes := Slice.new U8 } =
      linkTakes.arrive link s.last_now { bytes := Slice.new U8 } := by
    rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
    · rfl
    · exact m.base.linkClock.arrive_bridge _ staged reached
  have kind : link.medium = s.link.medium := by
    rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
    · rfl
    · exact (m.base.linkClock.atTarget_fields staged).1
  rcases over.link with ⟨ip, same_⟩ | ⟨ethernet, same_⟩
  · obtain ⟨_, first⟩ := link_arrive_empty_ip (link := (unlimitedStack s).link) ip s.last_now
    obtain ⟨_, second⟩ := link_arrive_empty_ip (link := link) (kind.trans ip) s.last_now
    rw [first, second] at bridge
    have whole : (unlimitedStack s').link = link := by
      change unboundedReceive s'.link = _
      rw [same_]; exact (Library.ok_pair_inj bridge).2
    exact ⟨[], by rw [whole, List.append_nil]; exact rel, by simp, by rw [List.append_nil]; exact .refl _ _,
      fun eth => by rw [← medium, ip] at eth; cases eth⟩
  · rw [link_arrive_empty (link := (unlimitedStack s).link) ethernet, link_arrive_empty (kind.trans ethernet)] at bridge
    have whole : (unlimitedStack s').link = LinkEffect.advancedLink link s.last_now := by
      have again : LinkEffect.advancedLink link (Machines.callNow s.last_now) = LinkEffect.advancedLink link s.last_now := by
        simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, Machines.callNow_callNow]
      rw [← again, ← (Library.ok_pair_inj bridge).2]
      change unboundedReceive s'.link = _
      rw [same_]; rfl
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
    exact ⟨_, next, linkEvNormal_map_normal ticks, m.base.settings_stamped rel next (onlyTime_settings just),
      fun _ within kept => whole.symm ▸ record within kept⟩

/-- An over-limit frame keeps the old Link log shape and stamps. -/
theorem OverLimitDelivery.linkWent {U : Type} {above : Upper U} {s s' : Stack p.R p.MB} {u u' : U}
    (over : OverLimitDelivery above s u s' u') {m : PublicModel p} (medium : s.link.medium = m.base.medium)
    {link : StackDriven.LinkState} (from_ : link = (unlimitedStack s).link ∨
      ∃ target, m.base.linkClock.Stage (unlimitedStack s).link target m.linkLog m.linkEvents ∧
        target.val ≤ (Machines.callNow s.last_now).val ∧ link = m.base.linkClock.atTarget (unlimitedStack s).link target)
    (rel : m.base.link.Rel₁ link m.linkLog m.linkEvents) :
    ∃ es, m.base.link.Rel₁ (unlimitedStack s').link (m.linkLog ++ es) m.linkEvents ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ Stamped m.linkRules m.linkLog s.last_now (m.linkLog ++ es) := by
  obtain ⟨es, next, normal, stamped, _⟩ := over.linkWentWithArpRecord medium from_ rel
  exact ⟨es, next, normal, stamped⟩

#print axioms OverLimitDelivery.linkWentWithArpRecord

#print axioms deliver_frame_limit
#print axioms OverLimitDelivery.linkWent

end StackGlue.Poll
