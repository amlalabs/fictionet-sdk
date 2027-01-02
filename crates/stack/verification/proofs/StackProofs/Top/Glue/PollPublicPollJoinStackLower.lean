import LinkLayer.Top.Written
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollPublicPollJoinLinkArp
import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollLinkAddressesKept
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerIp
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerSent
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit
import StackProofs.Top.Glue.PollLinkDeviceFramesLower
import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollEgressSteps

/-! # One lower step of a public poll

Link sends a frame of its own, or a packet IP owed; or the device has no room; or there
is nothing. What each of the two layers logged, what passed between them and what the
device took are of the same native call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

open LinkLayerForm (LinkConfigEv)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Crossed

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

theorem ColdWildcardLowerPrepared.alone {s mid : stackOn! lm im} {plan : Option tx.LowerStep} {lhe : List PollLinkEv}
    {ihe : List IpEv} (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) : LowerAlone lhe ihe := by
  cases prepared <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Link and IP agree on what passed between them, and no transport saw any of it. -/
theorem ColdWildcardLowerCrossed.alone {s out : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) : LowerAlone lhe ihe := by
  cases crossed with
  | nothing prepared | full prepared => exact prepared.alone
  | link prepared =>
    obtain ⟨⟨up, down⟩, above, below⟩ := prepared.alone
    exact ⟨⟨by simpa using up, by simpa using down⟩, above, below⟩
  | ip => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Each frame the device was given is one Link wrote, with the same octets. -/
theorem ColdWildcardLowerCrossed.device_frames {s out : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) :
    linkDeviceFrames lhe = frames.map .transmitted := by
  have still : ∀ {mid : stackOn! lm im} {plan lhe ihe}, ColdWildcardLowerPrepared s mid plan lhe ihe →
      linkDeviceFrames lhe = [] := fun prepared => by cases prepared <;> rfl
  cases crossed with
  | nothing prepared | full prepared => exact still prepared
  | link prepared => rw [linkDeviceFrames_append, still prepared]; rfl
  | ip => rfl

/-- No lower step leaves a frame alone. -/
theorem ColdWildcardLowerCrossed.no_offered {s out : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) :
    ∀ b, .offered b ∉ lhe := by
  have prep : ∀ {mid : stackOn! lm im} {plan lhe ihe}, ColdWildcardLowerPrepared s mid plan lhe ihe →
      ∀ b, .offered b ∉ lhe := fun p b mem => by cases p <;> simp at mem
  cases crossed with
  | nothing p | full p => exact prep p
  | link p => intro b mem; simp [prep p b] at mem
  | ip => intro b mem; simp at mem

end Crossed

variable {p : PublicProfile}

private theorem append_link_stamps {rules : Machines.Rfc LinkConfigEv
      _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above _root_.Link.Calls.Down}
    {l mid out : List LinkConfigEv} {now : U64}
    (first : Stamped rules l now mid) (next : Stamped rules mid now out) :
    Stamped rules l now out := by
  obtain ⟨_, rfl, timed, on⟩ := next
  exact first.grow timed on

private def ArpPreparedWrites (base : PublicBase p) (l : List LinkConfigEv) (now : U64)
    (before : p.link.State) (h : List PollLinkEv) (plan : Option tx.LowerStep) : Prop :=
  match plan with
  | none => True
  | some (.Link planned) =>
    ∀ buffer wire : Slice U8, ∀ after : p.link.State, buffer.length = planned.len.val →
      p.link.takes.LayerInst.emit before now buffer = ok (after, wire) →
      ∃ es, base.link.Rel₁ after (l ++ es) (h ++ [.down (.unit () wire.val)]) ∧
        Stamped base.link.r₁ l now (l ++ es) ∧ (∀ e ∈ es, LinkEvNormal e) ∧
        LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es)
  | some (.Ip planned) =>
    ∀ buffer wire : Slice U8, ∀ after : p.link.State, planned.link_len.val ≤ buffer.length →
      buffer.length = planned.total.val →
      p.link.takes.LayerInst.wrap before now planned.request buffer = ok (after, wire) →
      ∃ es, base.link.Rel₁ after (l ++ es) (h ++ [.above (.unit planned.request (buffer.val.drop planned.link_len.val)),
          .down (.unit () (wire.val ++ List.replicate (planned.frame_len.val - planned.total.val) 0#u8))]) ∧
        Stamped base.link.r₁ l now (l ++ es) ∧ (∀ e ∈ es, LinkEvNormal e) ∧
        LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es)

/-- The Ethernet record of the actual lower preparation, including the
empty and full-buffer paths. Each append comes from the call that selected it. -/
theorem ColdWildcardLowerPrepared.arp_went (spec : PublicIpSpec p) {m : PublicModel p}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    {s mid : stackOn! p.link p.ip} {plan : Option tx.LowerStep} {lhe : List PollLinkEv} {ihe : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe)
    {l : List LinkConfigEv} {h : List PollLinkEv} (eth : m.base.medium = .Ethernet)
    (prior : m.base.link.Rel₁ s.link l h) (bounded : s.link.now.val < U64.max)
    (ipRel : PublicIpRel m s.ip il ih) (ipClock : s.ip.host.now.val ≤ callTime s.last_now)
    (record : LinkLayerForm.LinkArpRecord m.base.linkCfg s.link l) :
    ∃ es, m.base.link.Rel₁ mid.link (l ++ es) (h ++ lhe) ∧ Stamped m.base.link.r₁ l s.last_now (l ++ es) ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ LinkLayerForm.LinkArpRecord m.base.linkCfg mid.link (l ++ es) ∧
      ArpPreparedWrites m.base (l ++ es) s.last_now mid.link (h ++ lhe) plan := by
  let base := m.base
  have prepareFirst {out : p.link.State} {offer}
      (native : p.link.takes.LayerInst.prepare s.link s.last_now = ok (offer, out)) :
      ∃ es, base.link.Rel₁ out (l ++ es) h ∧ Stamped base.link.r₁ l s.last_now (l ++ es) ∧
        (∀ e ∈ es, LinkEvNormal e) ∧ LinkLayerForm.LinkArpRecord base.linkCfg out (l ++ es) ∧
        ArpLinkWrites base (l ++ es) s.last_now out h offer := by
    obtain ⟨es, there, stamped, normal, arp, writes⟩ := base.prepare_with_arp_record prior native bounded
    exact ⟨es, there, stamped, normal, arp eth record, writes⟩
  cases prepared with
  | idle native _ =>
    obtain ⟨first, prepared, stamp, normal, arp, _⟩ := prepareFirst native
    exact ⟨first, by simpa only [List.append_nil] using prepared, stamp, normal, arp, trivial⟩
  | @link header native _ =>
    obtain ⟨first, prepared, stamp, normal, arp, writes⟩ := prepareFirst native
    have early := base.arp_clock_lt_of_stamped eth prior prepared bounded stamp
    exact ⟨first, by simpa only [List.append_nil] using prepared, stamp, normal, arp,
      fun buffer wire after length emitted => by
        simpa only [List.append_nil] using writes header rfl buffer wire after length emitted eth early arp⟩
  | @ip _ requested hd total idle readyIp header size =>
    obtain ⟨first, prepared, stamp, normal, arp, _⟩ := prepareFirst idle
    obtain ⟨_, _, called, after, _, ready, _, _⟩ := (base.normalLinkPack (l ++ first)).m₁.header _
      ⟨prepared, .refl⟩
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans header)
    have kept : LinkLayerForm.LinkArpRecord base.linkCfg mid.link (l ++ first) := by
      simpa only [List.append_nil] using base.header_arp_record (es := []) (tail := []) prepared
        (by simpa only [List.append_nil] using after.1) header (by simp) (by simp) arp
    refine ⟨first, by simpa only [List.append_nil] using after.1, stamp, normal, kept, ?_⟩
    intro buffer wire next enough bufferLength wrapped
    obtain ⟨_, _, _, ipRan, _, _, someIp, _⟩ := (spec m).prepareAt s.last_now ipRel ipClock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRan.symm.trans readyIp)
    have measured : requested.len.val = requested.requested.bytes.val := (someIp requested rfl).2.1
    have fitting : _root_.Link.Calls.linkSized requested.requested (buffer.length - hd.len.val) := by
      change buffer.length - hd.len.val = requested.requested.bytes.val
      change buffer.length = total.val at bufferLength
      omega
    obtain ⟨actualLink, actualWire, suffix, actual, wireLen, _, _, out, at_, time⟩ :=
      (ready hd rfl).2.2.1 s.last_now buffer enough fitting
    obtain ⟨linkEq, wireEq⟩ := Library.ok_pair_inj (actual.symm.trans wrapped)
    subst actualLink
    subst actualWire
    have finalStamp : Stamped base.link.r₁ (l ++ first) s.last_now (l ++ first ++ suffix) :=
      (Stamped.refl _ _).grow at_ time
    have early := base.arp_clock_lt_of_stamped eth prior after.1 bounded stamp
    have finalClock := base.arp_clock_lt_of_stamped eth after.1 out.1 early finalStamp
    have finalRecord := base.wrap_arp_record eth after.1 out.1 out.2.extract wrapped finalClock kept
    refine ⟨suffix, ?_, finalStamp, out.2.extract, finalRecord⟩
    have len : wire.val.length = total.val := by
      change wire.length = total.val
      exact wireLen.trans bufferLength
    have padded : pad hd.least.val wire.val = wire.val ++
        List.replicate ((if total < hd.least then hd.least else total).val - total.val) 0#u8 := by
      unfold pad
      rw [len]
      congr 2
      split
      · rfl
      · rename_i notShort
        have : ¬ total.val < hd.least.val := notShort
        omega
    rw [padded] at out
    simpa only [List.append_nil] using out.1
  | refused idle _ header _ again =>
    obtain ⟨first, prepared, stamp, normal, arp, _⟩ := prepareFirst idle
    obtain ⟨_, _, called, _, _, _, _, refused⟩ := (base.normalLinkPack (l ++ first)).m₁.header _
      ⟨prepared, .refl⟩
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans header)
    obtain ⟨rejected, reached, timed, on⟩ := refused _ rfl s.last_now
    have kept := base.header_arp_record prepared reached.1 header reached.2.extract (by simp) arp
    have time := stamp.grow timed on
    have early := base.arp_clock_lt_of_stamped eth prior reached.1 bounded time
    obtain ⟨tail, out, tailStamp, tailNormal, outArp, writes⟩ := base.prepare_with_arp_record reached.1 again early
    refine ⟨first ++ rejected ++ tail, by simpa only [List.append_assoc] using out,
      by simpa only [List.append_assoc] using append_link_stamps time tailStamp,
      fun event member => (List.mem_append.mp member).elim
        (fun member => (List.mem_append.mp member).elim (normal event) (reached.2.extract event))
        (tailNormal event), (by simpa only [List.append_assoc] using outArp eth kept), ?_⟩
    have ready := outArp eth kept
    have afterBound := base.arp_clock_lt_of_stamped eth reached.1 out early tailStamp
    cases ‹Option (layer.Header fictionet_interface_frames.Device)› with
    | none => exact trivial
    | some header =>
      intro buffer wire next length emitted
      simpa only [List.append_assoc, List.append_nil] using
        writes header rfl buffer wire next length emitted eth afterBound ready
  | deferred idle _ header want again _ _ _ =>
    obtain ⟨first, prepared, stamp, normal, arp, _⟩ := prepareFirst idle
    obtain ⟨_, _, called, after, _⟩ := base.link.m₁.header _ prepared
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans header)
    have kept := base.header_arp_record (es := []) (tail := []) prepared
      (by simpa only [List.append_nil] using after) header (by simp) (by simp) arp
    have headerBound := base.arp_clock_lt_of_stamped eth prior after bounded stamp
    obtain ⟨lookup, reached, lookupStamp, lookupNormal, arrived⟩ := want.elim
      (base.want_retry_arp_record eth after headerBound · (by simpa only [List.append_nil] using kept))
      fun ⟨same, _⟩ => ⟨[], by rw [same, List.append_nil]; exact after, by rw [List.append_nil]; exact .refl _ _, by simp,
        by rw [same]; exact kept⟩
    have early := base.arp_clock_lt_of_stamped eth prior reached bounded (append_link_stamps stamp lookupStamp)
    obtain ⟨tail, out, tailStamp, tailNormal, outArp, writes⟩ := base.prepare_with_arp_record reached again early
    refine ⟨first ++ lookup ++ tail, by simpa only [List.append_assoc, List.append_nil] using out,
      by simpa only [List.append_assoc] using append_link_stamps (append_link_stamps stamp lookupStamp) tailStamp,
      fun event member => (List.mem_append.mp member).elim
        (fun member => (List.mem_append.mp member).elim (normal event) (lookupNormal event))
        (tailNormal event), (by simpa only [List.append_assoc] using outArp eth arrived), ?_⟩
    have ready := outArp eth arrived
    have afterBound := base.arp_clock_lt_of_stamped eth reached out early tailStamp
    cases ‹Option (layer.Header fictionet_interface_frames.Device)› with
    | none => exact trivial
    | some header =>
      intro buffer wire next length emitted
      simpa only [List.append_assoc, List.append_nil] using
        writes header rfl buffer wire next length emitted eth afterBound ready

/-- Both ARP facts at the actual lower result and its log, whether the
device took a prepared frame, had no room or had nothing to take. -/
theorem ColdWildcardLowerCrossed.arp_went (spec : PublicIpSpec p) {m : PublicModel p}
    {s out : stackOn! p.link p.ip} {now : fictionet_core.Time} {dev dev' : p.D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed p.driver now s out dev dev' went lhe ihe frames)
    {l : List LinkConfigEv} {h : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (eth : m.base.medium = .Ethernet) (prior : m.base.link.Rel₁ s.link l h)
    (early : s.link.now.val < U64.max)
    (ipRel : PublicIpRel m s.ip il ih) (ipClock : s.ip.host.now.val ≤ callTime s.last_now)
    (record : LinkLayerForm.LinkArpRecord m.base.linkCfg s.link l) :
    ∃ es, m.base.link.Rel₁ out.link (l ++ es) (h ++ lhe) ∧ Stamped m.base.link.r₁ l s.last_now (l ++ es) ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ LinkLayerForm.LinkArpRecord m.base.linkCfg out.link (l ++ es) := by
  cases crossed with
  | nothing prepared | full prepared =>
    obtain ⟨es, after, time, normal, arp, _⟩ := prepared.arp_went spec eth prior early ipRel ipClock record
    exact ⟨es, after, time, normal, arp⟩
  | @link _ _ _ len buf _ body wire _ _ prepared _ enough part emitted _ _ _ _ =>
    obtain ⟨first, _, time, normal, _, writes⟩ := prepared.arp_went spec eth prior early ipRel ipClock record
    have length : body.length = len.val := by
      change len.val ≤ buf.val.length at enough
      rw [Slice.length, part, List.length_take]
      omega
    obtain ⟨tail, after, tailTime, tailNormal, arp⟩ := writes body wire out.link length emitted
    exact ⟨first ++ tail, by simpa only [List.append_assoc] using after,
      by simpa only [List.append_assoc] using append_link_stamps time tailTime,
      fun e member => (List.mem_append.mp member).elim (normal e) (tailNormal e),
      by simpa only [List.append_assoc] using arp⟩
  | @ip _ plan buf _ body packet framed wire _ _ prepared _ enough _ _ framedIs wrapped wireLength carries _ _ =>
    obtain ⟨first, _, time, normal, _, writes⟩ := prepared.arp_went spec eth prior early ipRel ipClock record
    have length : framed.length = plan.total.val := (LinkLayerTop.Written.wrap wrapped).length.symm.trans wireLength
    have enoughHead : plan.link_len.val ≤ framed.length := by rw [length]; exact prepared.ip_plan_ordered.1
    have kept : framed.val.drop plan.link_len.val = packet.val := by
      have enoughBuffer := prepared.ip_plan_ordered.1.trans
        (prepared.ip_plan_ordered.2.trans (show plan.frame_len.val ≤ buf.val.length from enough))
      rw [framedIs, List.drop_left' (by simp [List.length_take, Nat.min_eq_left enoughBuffer])]
    obtain ⟨tail, after, tailTime, tailNormal, arp⟩ := writes framed wire out.link enoughHead length wrapped
    rw [kept] at after
    exact ⟨first ++ tail, by simpa only [List.append_assoc, List.append_nil] using after,
      by simpa only [List.append_assoc] using append_link_stamps time tailTime,
      fun e member => (List.mem_append.mp member).elim (normal e) (tailNormal e),
      by simpa only [List.append_assoc] using arp⟩

/-- The law of the lower step, from part C's law of IP. -/
theorem public_lower_step_law (spec : PublicIpSpec p) : PublicLowerStepLaw p := by
  intro before now went stack dev run settled m at_
  obtain ⟨free, limit⟩ := lower_step_unlimited run
  have ready : LowerStackReady (unlimitedStack before.ifaceState.stack) := at_.lower.ready.any_limit
  obtain ⟨cap, _, within⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have selectLink {start : stackOn! p.link p.ip} {lhe : List PollLinkEv} {ihe : List IpEv} {frames}
      (crossed : ColdWildcardLowerCrossed p.driver now start (unlimitedStack stack) before.dev dev went lhe ihe frames)
      {le ie} (returned : ColdWildcardLowerReturn (m.base.normalLinkPack m.linkLog) m.base.ipCfg [] []
        [] publicInitialSix m.base.ipStart start (unlimitedStack stack) m.linkLog m.linkEvents m.ipLog m.ipEvents le lhe ie ihe)
      (rel : m.base.link.Rel₁ start.link m.linkLog m.linkEvents)
      (ipRel : PublicIpRel m start.ip m.ipLog m.ipEvents)
      (ipClock : start.ip.host.now.val ≤ callTime start.last_now)
      (same : ∀ (_ : m.base.medium = .Ethernet), start.link =
        { (unlimitedStack before.ifaceState.stack).link with now := start.link.now })
      (early : start.link.now.val < U64.max) :
      ∃ es, m.base.link.Rel₁ (unlimitedStack stack).link (m.linkLog ++ es) (m.linkEvents ++ lhe) ∧
        Stamped m.linkRules m.linkLog start.last_now (m.linkLog ++ es) ∧
        (∀ e ∈ es, LinkEvNormal e) ∧
        (m.base.medium = .Ethernet →
          LinkLayerForm.LinkArpRecord m.base.linkCfg (unlimitedStack stack).link (m.linkLog ++ es)) := by
    by_cases eth : m.base.medium = .Ethernet
    · obtain ⟨es, after, time, normal, arp⟩ := crossed.arp_went spec eth rel early ipRel ipClock
        (at_.lower.arp.at_link eth (same eth) rel)
      exact ⟨es, after, time, normal, fun _ => arp⟩
    · exact ⟨le, returned.lower.link.1, ⟨le, rfl, returned.linkAt, returned.linkOnTime⟩,
        returned.lower.link.2.extract, fun ethernet => (eth ethernet).elim⟩
  obtain ⟨lhe, _, ie, ihe, _, ops, crossed, returned, trace, rfl, le, linkedRel, linkedTime, linkedNormal, arp⟩ :
    ∃ lhe le₀ ie ihe frames ops,
      ColdWildcardLowerCrossed p.driver now (unlimitedStack before.ifaceState.stack) (unlimitedStack stack) before.dev dev
        went lhe ihe frames ∧
      ColdWildcardLowerReturn (m.base.normalLinkPack m.linkLog) m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack before.ifaceState.stack) (unlimitedStack stack) m.linkLog m.linkEvents m.ipLog m.ipEvents le₀ lhe ie ihe ∧
      LinkDeviceTransmitTrace p.driver now before.dev dev lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames ∧
      ∃ le, m.base.link.Rel₁ (unlimitedStack stack).link (m.linkLog ++ le) (m.linkEvents ++ lhe) ∧
        Stamped m.linkRules m.linkLog before.ifaceState.stack.last_now (m.linkLog ++ le) ∧
        (∀ e ∈ le, LinkEvNormal e) ∧
        (m.base.medium = .Ethernet →
          LinkLayerForm.LinkArpRecord m.base.linkCfg (unlimitedStack stack).link (m.linkLog ++ le)) := by
    rcases at_.lower.lower with staged | aligned
    · obtain ⟨_, due, arpDue, _⟩ := m.base.linkClock.atTarget_fields staged.link
      have reached : m.linkTarget.val ≤ (unlimitedStack before.ifaceState.stack).last_now.val :=
        staged.targetTime.trans (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)
      have moved : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver
          { unlimitedStack before.ifaceState.stack with
            link := m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget } now before.dev =
          ok (went, unlimitedStack stack, dev) :=
        (lower_step_of_prepare_lower_eq
          (m.base.linkClock.prepare_lower_bridge staged.link staged.targetTime)).trans free
      obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run
        (pack := m.base.normalLinkPack m.linkLog)
        (before := { unlimitedStack before.ifaceState.stack with
          link := m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget })
        ⟨⟨m.base.linkClock.at_target staged.link, .refl⟩, staged.ip, staged.clock⟩
        ⟨by dsimp only; rw [due, arpDue]; exact ready.linkDue,
          by dsimp only; rw [m.base.linkClock.atTarget_clock staged.link]; exact reached, ready.ipClock⟩ moved
      have crossed' := crossed.of_link_prepare_eq (m.base.linkClock.prepare_bridge staged.link staged.targetTime)
      obtain ⟨ops, trace, exactFrames⟩ := crossed'.link_device_transmit
      have same eth := m.base.ethernet_atTarget eth
        (unlimitedStack before.ifaceState.stack).link m.linkTarget
      have stamp := m.base.linkClock.atTarget_clock staged.link
      let start : stackOn! p.link p.ip := { unlimitedStack before.ifaceState.stack with
        link := m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget }
      have sameLink (eth : m.base.medium = .Ethernet) : start.link =
          { (unlimitedStack before.ifaceState.stack).link with now := start.link.now } := by
        change _ = { (unlimitedStack before.ifaceState.stack).link with
          now := (m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget).now }
        rw [stamp]
        exact same eth
      have early : start.link.now.val < U64.max := by
        change (m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget).now.val < U64.max
        rw [stamp]
        exact lt_of_le_of_lt reached cap
      exact ⟨lhe, le, ie, ihe, frames, ops, crossed', { returned with }, trace, exactFrames,
        selectLink (start := start) crossed returned (m.base.linkClock.at_target staged.link) ⟨staged.ip, .refl⟩ staged.clock
          sameLink early⟩
    · obtain ⟨le, lhe, ie, ihe, frames, ops, crossed, returned, trace, exactFrames⟩ :=
        coldWildcardMany_lower_step_device_transmit (pack := m.base.normalLinkPack m.linkLog)
          ⟨⟨aligned.link, .refl⟩, aligned.ip, aligned.clock⟩ ready free
      exact ⟨lhe, le, ie, ihe, frames, ops, crossed, returned, trace, exactFrames,
        selectLink (start := unlimitedStack before.ifaceState.stack) crossed returned aligned.link ⟨aligned.ip, .refl⟩
          aligned.clock (fun _ => by cases (unlimitedStack before.ifaceState.stack).link; rfl)
          (lt_of_le_of_lt ready.linkClock cap)⟩
  obtain ⟨_, owes, leaves⟩ := settled
  obtain ⟨ie', ip, ipStamped, outputs, gets⟩ := crossed.ip_went spec ⟨at_.lower.lower.ip, .refl⟩
    (at_.lower.lower.elim (·.clock) (·.clock)) owes
  have quiet : ∀ e ∈ ie', IpEvSetsNothing e := fun e inside => (ip.2.extract e inside).1
  have written := returned.stack
  have clock : stack.last_now = before.ifaceState.stack.last_now := by
    simpa only using congrArg Stack.last_now written
  have gen : stack.config_gen = before.ifaceState.stack.config_gen := by
    simpa only using congrArg Stack.config_gen written
  have medium : stack.link.medium = m.base.medium := by
    have link := linkedRel
    rw [m.base.linkRel] at link
    exact (LinkLayerTop.limited_medium ..).symm.trans (configuredLinkRelForMedium_media link).1
  obtain ⟨sources, addresses, sizes, _⟩ := lower_step_keeps_udp_source_fields run
  have frames := crossed.device_frames.trans (List.map_map ..)
  have linked : ∀ op, DeviceTransmitFrame.fromIp op ∉ ops := fun op here => by
    have length := congrArg List.length (trace.linkFrames.symm.trans frames)
    rw [List.length_map] at length
    exact Bool.noConfusion (List.filterMap_length_eq_length.mp length _ here)
  have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack stack) m.linkTarget (m.linkLog ++ le) (m.linkEvents ++ lhe) (m.ipLog ++ ie') (m.ipEvents ++ ihe) :=
    .inr ⟨linkedRel, ip.1, returned.lower.clock⟩
  have ipAt : PublicIpAt m before.ifaceState.stack.last_now (m.ipLog ++ ie') :=
    .of_clock ipStamped ip.2.extract (ip.1.clock (clock ▸ returned.lower.clock))
  exact .lower_wrote (applied := m.applied) (target := m.linkTarget) (owed := ⟨stack.ip⟩) at_
    { at_.lower with
      lower
      ready := returned.ready.of_any_limit
      sources := at_.lower.sources.of_cache_eq sources addresses
      anyIpCopied := (congrArg (fun lists => (addressListsOf lists).any_ip) addresses).trans
        (at_.lower.anyIpCopied.trans (lower_step_keeps_installed_routes run).anyIp.symm)
      sizesCopied := by change PayloadsAt _ stack.sizes; rw [sizes]; exact at_.lower.sizesCopied
      medium
      bare := fun bare => by
        have before_ : before.ifaceState.stack.link.medium = .Ip := at_.lower.medium.trans (medium.symm.trans bare)
        exact ((lower_step_lookups_left run).same (not_not_intro before_)).trans (at_.lower.bare before_)
      marked := by rw [gen]; exact at_.lower.marked
      maxTime := by rw [clock]; exact at_.lower.maxTime
      timeRead := by rw [clock]; exact at_.lower.timeRead
      installed := at_.lower.installed.of_same (lower_step_keeps_installed_routes run)
      owed := ⟨rfl⟩
      called := lower_step_keeps_link linkCalled_calls.toLinkDrains run at_.lower.called
      held := .quiet (m := m) at_.lower lower (lower_step_keeps_link (held4_keeps _).toLinkDrains run rfl)
        linkedNormal crossed.alone.linked quiet
      arp := PublicArpRecorded.of_aligned linkedRel arp }
    (fun was => was.lower (s := before.ifaceState.stack) at_.lower.lower.ip ipAt within at_.lower.medium
      (fun e here => (ip.2.extract e here).2.2) owes leaves
        gets)
    crossed.alone frames (fun op here => (linked op here).elim) ⟨ops, trace.device, rfl⟩ limit
    rfl rfl quiet linkedNormal linkedTime
    ipAt
    crossed.no_offered
    ⟨fun sent read => by
      change ipOwedOutputs (m.ipLog ++ ie') = _
      rw [ipOwedOutputs_append, outputs, crossed.sent ready read], crossed.alone.unasked rfl⟩

#print axioms ColdWildcardLowerCrossed.alone
#print axioms ColdWildcardLowerCrossed.device_frames
#print axioms ColdWildcardLowerPrepared.arp_went
#print axioms ColdWildcardLowerCrossed.arp_went
#print axioms public_lower_step_law

end StackGlue.Poll
