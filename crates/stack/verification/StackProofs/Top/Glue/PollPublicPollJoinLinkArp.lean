import LinkLayer.Top.LimitKept
import LinkLayer.Top.WantRetry
import LinkLayer.Top.Form.Ethernet.Prepare
import LinkLayer.Top.Form.DisabledV6.Prepare
import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.Form.DisabledV6.Arrive
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNetTraceLeftOnly
import StackProofs.Top.Glue.PollNetTraceStepQuietLink

/-! # The ARP record at each Ethernet call in a poll

The relation, clock, and ARP rows belong to the same suffix selected by the native call.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (linkTakes)
open StackHeadlineJoin (linkApi)
open LinkLayerForm (LinkConfigEv LinkArpRecord)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

def LinkArpAt (base : PublicBase p) (s : StackDriven.LinkState) (l : List LinkConfigEv) : Prop :=
  base.medium = .Ethernet → s.now.val < U64.max ∧ LinkArpRecord base.linkCfg s l

/-- Read the actual preparation from Link Top at the same two logs used by the lower step. -/
theorem PublicBase.prepare_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {offer : Option (layer.Header fictionet_interface_frames.Device)}
    {l es : List LinkConfigEv} {h : List PollLinkEv}
    (ethernet : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h) (returned : base.link.Rel₁ after (l ++ es) h)
    (ordinary : ∀ e ∈ es, LinkEvNormal e) (run : linkTakes.LayerInst.prepare before now = ok (offer, after))
    (within : after.now.val < U64.max)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, ethernet] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at prior returned
    exact prior.1.prepare_arp_record returned.1 ordinary run within record
  · rw [ite_eq_right ipv6] at prior returned
    exact prior.1.prepare_arp_record returned.1 ordinary run within record


/-- A Link call's stamped suffix keeps the reached Ethernet clock below the
native end-of-time value. -/
theorem PublicBase.arp_clock_lt_of_stamped (base : PublicBase p)
    {before after : StackDriven.LinkState} {l out : List LinkConfigEv} {h tail : List PollLinkEv} {now : U64}
    (ethernet : base.medium = .Ethernet) (prior : base.link.Rel₁ before l h)
    (returned : base.link.Rel₁ after out tail) (early : before.now.val < U64.max)
    (stamped : Stamped base.link.r₁ l now out) : after.now.val < U64.max := by
  have shape := base.linkRel
  rw [ethernet] at shape
  rw [shape] at prior returned
  rw [base.linkRfc] at stamped
  obtain ⟨es, rfl, at_, _⟩ := stamped
  have clock := configuredLinkRel_latest prior
  have timed := latest_le_at at_
  rw [Machines.Rfc.clock, clock] at timed
  have capped : callTime now < U64.max := by unfold callTime; omega
  rw [← configuredLinkRel_latest returned, IpLayerTop.latest_append, clock]
  exact Nat.max_lt.mpr ⟨early, lt_of_le_of_lt timed (Nat.max_lt.mpr ⟨capped, early⟩)⟩

theorem LinkArpAt.step (base : PublicBase p) {s next : StackDriven.LinkState}
    {g l : List LinkConfigEv} {h k : List PollLinkEv} {now : U64}
    (before : LinkArpAt base s g) (prior : base.link.Rel₁ s g h)
    (after : base.link.Rel₁ next l k) (time : Stamped base.link.r₁ g now l)
    (record : base.medium = .Ethernet → LinkArpRecord base.linkCfg next l) :
    LinkArpAt base next l :=
  fun eth => ⟨base.arp_clock_lt_of_stamped eth prior after (before eth).1 time, record eth⟩

/-- A header reads the rows and only writes the lookup hint. Its refusal
append, when selected, is part of the same returned relation. -/
theorem PublicBase.header_arp_record (base : PublicBase p)
    {before after : StackDriven.LinkState} {l es : List LinkConfigEv} {h tail : List PollLinkEv}
    {request : fictionet_interface_packets.Frame U32} {answer}
    (prior : base.link.Rel₁ before l h) (returned : base.link.Rel₁ after (l ++ es) (h ++ tail))
    (run : linkTakes.LayerInst.header before request = ok (answer, after))
    (ordinary : ∀ e ∈ es, LinkEvNormal e) (noFrame : ∀ frame, .below frame ∉ tail)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  have kept := base.link.m₁.kept prior
  have keptAfter := base.link.m₁.kept returned
  rw [base.linkRfc] at kept keptAfter
  exact LinkLayerForm.header_arp_record run kept keptAfter ordinary noFrame record

/-- The ARP receipt of the Link-owned frame actually written to the device. -/
theorem PublicBase.emit_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {buffer wire : Slice U8} {l es : List LinkConfigEv} {h : List PollLinkEv}
    (eth : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h)
    (returned : base.link.Rel₁ after (l ++ es) (h ++ [.down (.unit () wire.val)]))
    (normal : ∀ e ∈ es, LinkEvNormal e) (run : linkTakes.LayerInst.emit before now buffer = ok (after, wire))
    (within : after.now.val < U64.max) (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, eth] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at prior returned
    exact prior.1.emit_arp_record returned.1 normal run within record
  · rw [ite_eq_right ipv6] at prior returned
    exact prior.1.emit_arp_record returned.1 normal run within record

/-- The ARP receipt of the transport frame that Link actually wrapped. -/
theorem PublicBase.wrap_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {buffer wire : Slice U8} {l es : List LinkConfigEv} {h : List PollLinkEv}
    {request : fictionet_interface_packets.Frame U32} {body padded : List U8}
    (eth : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h)
    (returned : base.link.Rel₁ after (l ++ es) (h ++ [.above (.unit request body), .down (.unit () padded)]))
    (normal : ∀ e ∈ es, LinkEvNormal e) (run : linkTakes.LayerInst.wrap before now request buffer = ok (after, wire))
    (within : after.now.val < U64.max) (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, eth] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at prior returned
    exact prior.1.wrap_arp_record returned.1 normal run within record
  · rw [ite_eq_right ipv6] at prior returned
    exact prior.1.wrap_arp_record returned.1 normal run within record

/-- What the selected preparation proves about the later write of its own frame. -/
def ArpLinkWrites (base : PublicBase p) (l : List LinkConfigEv) (now : U64)
    (before : StackDriven.LinkState) (h : List PollLinkEv)
    (offer : Option (layer.Header fictionet_interface_frames.Device)) : Prop :=
  ∀ hd, offer = some hd → ∀ buffer wire : Slice U8, ∀ after : StackDriven.LinkState, buffer.length = hd.len.val →
    linkTakes.LayerInst.emit before now buffer = ok (after, wire) →
    base.medium = .Ethernet → before.now.val < U64.max →
    LinkLayerForm.LinkArpRecord base.linkCfg before l →
    ∃ es, base.link.Rel₁ after (l ++ es) (h ++ [.down (.unit () wire.val)]) ∧
      Stamped base.link.r₁ l now (l ++ es) ∧ (∀ e ∈ es, LinkEvNormal e) ∧
      LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es)

/-- The actual Link preparation supplies the stamped history and its ARP
facts together. The same selected suffix is used for both. -/
theorem PublicBase.prepare_with_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {offer : Option (layer.Header fictionet_interface_frames.Device)}
    {l : List LinkConfigEv} {h : List PollLinkEv}
    (prior : base.link.Rel₁ before l h)
    (run : linkTakes.LayerInst.prepare before now = ok (offer, after))
    (bounded : before.now.val < U64.max) :
    ∃ es, base.link.Rel₁ after (l ++ es) h ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (∀ e ∈ es, LinkEvNormal e) ∧
      (base.medium = .Ethernet → LinkLayerForm.LinkArpRecord base.linkCfg before l →
        LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es)) ∧
      ArpLinkWrites base (l ++ es) now after h offer := by
  obtain ⟨chosenOffer, chosenLink, es, chosen, reached, timed, some_, none_⟩ :=
    (base.normalLinkPack l).m₁.prepare now ⟨prior, .refl⟩
  have same := Library.ok_pair_inj (chosen.symm.trans run)
  obtain ⟨offerEq, linkEq⟩ := same
  subst chosenOffer
  subst chosenLink
  have stamped : Stamped base.link.r₁ l now (l ++ es) := by
    cases offer with
    | none => exact (Stamped.refl _ _).grow_quiet timed (none_ rfl).1
    | some header => exact (Stamped.refl _ _).grow timed (some_ header rfl).2.2.1
  refine ⟨es, reached.1, stamped, reached.2.extract,
    (fun eth record => base.prepare_arp_record eth prior reached.1 reached.2.extract run
      (base.arp_clock_lt_of_stamped eth prior reached.1 bounded stamped) record), ?_⟩
  intro header offered buffer wire next length emitted eth beforeBound record
  obtain ⟨_, _, tail, actual, _, out, at_, time⟩ :=
    (some_ header offered).2.2.2.1 buffer length
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans emitted)
  have stamps : Stamped base.link.r₁ (l ++ es) now (l ++ es ++ tail) :=
    (Stamped.refl _ _).grow at_ time
  have normal : ∀ e ∈ tail, LinkEvNormal e := fun event member =>
    have tailNormal : EventTailFrom LinkEvNormal l (l ++ (es ++ tail)) := by
      simpa only [List.append_assoc] using out.2
    tailNormal.extract event (List.mem_append_right es member)
  exact ⟨tail, out.1, stamps, normal,
    base.emit_arp_record eth reached.1 out.1 normal emitted
      (base.arp_clock_lt_of_stamped eth reached.1 out.1 beforeBound stamps) record⟩

/-- Reuse the literal retry lookup and its returned Link log. Resolving the
next hop can displace a pair, so its Top receipt supplies both ARP facts. -/
theorem PublicBase.want_arp_record (base : PublicBase p)
    {before after : StackDriven.LinkState} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {l : List LinkConfigEv} {h : List PollLinkEv}
    (ethernet : base.medium = .Ethernet)
    (beforeRfc : base.link.Rel₁ before l h) (bounded : before.now.val < U64.max)
    (run : linkTakes.LayerInst.want before now request = ok after)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    ∃ es, base.link.Rel₁ after (l ++ es) h ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  have wanted := run
  have shape := base.linkRel
  rw [ethernet] at shape
  rw [shape] at beforeRfc ⊢
  rw [base.linkRfc]
  unfold configuredLinkLogRelForMedium at beforeRfc ⊢
  dsimp only at beforeRfc ⊢
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at beforeRfc ⊢
    obtain ⟨_, es, called, afterRfc, at_, time, plain, pairs, stamps⟩ :=
      LinkLayerForm.linkConfigRel_want_with_arp_record now request beforeRfc.1
    obtain rfl := Library.ok_inj (called.symm.trans wanted)
    exact ⟨es, ⟨afterRfc, (LinkLayerTop.want_keeps_receive_limit wanted).trans beforeRfc.2⟩,
      (Stamped.refl _ _).grow at_ time, fun e inside => LinkConfigEv.normal_of_not_setting (plain e inside),
      ⟨pairs bounded record.1, stamps record.2⟩⟩
  · rw [ite_eq_right ipv6] at beforeRfc ⊢
    obtain ⟨_, es, called, afterRfc, at_, time, plain, pairs, stamps⟩ :=
      LinkLayerForm.disabledV6EthConfigRel_want_with_arp_record now request beforeRfc.1
    obtain rfl := Library.ok_inj (called.symm.trans wanted)
    exact ⟨es, ⟨afterRfc, (LinkLayerTop.want_keeps_receive_limit wanted).trans beforeRfc.2⟩,
      (Stamped.refl _ _).grow at_ time, fun e inside => LinkConfigEv.normal_of_not_setting (plain e inside),
      ⟨pairs record.1, stamps record.2⟩⟩

theorem PublicBase.want_retry_arp_record (base : PublicBase p)
    {before after : StackDriven.LinkState} {now : U64} {retry : layer.Retry}
    {request : fictionet_interface_packets.Frame U32} {l : List LinkConfigEv} {h : List PollLinkEv}
    (ethernet : base.medium = .Ethernet)
    (beforeRfc : base.link.Rel₁ before l h) (bounded : before.now.val < U64.max)
    (run : linkTakes.LayerInst.want_retry before now request = ok (some retry, after))
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    ∃ es, base.link.Rel₁ after (l ++ es) h ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) :=
  base.want_arp_record ethernet beforeRfc bounded (LinkLayerTop.want_of_want_retry _ run) record

/-- The actual unsent branch keeps the record on the selected Link suffix. -/
theorem PublicBase.unsent_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {l es : List LinkConfigEv} {h tail : List PollLinkEv}
    (eth : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h) (returned : base.link.Rel₁ after (l ++ es) (h ++ tail))
    (ordinary : ∀ e ∈ es, LinkEvNormal e) (noFrame : ∀ frame, .below frame ∉ tail)
    (run : linkTakes.LayerInst.unsent before now why = ok after)
    (within : after.now.val < U64.max)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, eth] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases large : 1280 ≤ base.mtu.val
  · rw [ite_eq_left large] at prior returned
    exact prior.1.unsent_arp_record returned.1
      ordinary noFrame run within record
  · rw [ite_eq_right large] at prior returned
    exact prior.1.unsent_arp_record returned.1
      ordinary noFrame run within record

/-- The actual deferred branch keeps the record on the selected Link suffix. -/
theorem PublicBase.deferred_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64}
    {l es : List LinkConfigEv} {h tail : List PollLinkEv}
    (eth : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h) (returned : base.link.Rel₁ after (l ++ es) (h ++ tail))
    (ordinary : ∀ e ∈ es, LinkEvNormal e) (noFrame : ∀ frame, .below frame ∉ tail)
    (run : linkTakes.LayerInst.deferred before now = ok after)
    (within : after.now.val < U64.max)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, eth] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases large : 1280 ≤ base.mtu.val
  · rw [ite_eq_left large] at prior returned
    exact prior.1.deferred_arp_record returned.1
      ordinary noFrame run within record
  · rw [ite_eq_right large] at prior returned
    exact prior.1.deferred_arp_record returned.1
      ordinary noFrame run within record

/-- An actual upper call keeps the reached ARP record on its returned log. -/
theorem PublicBase.call_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {now : U64} {request : fictionet_interface_packets.LinkCall} {answer_ : fictionet_interface_packets.LinkAnswer}
    {l es : List LinkConfigEv} {h : List PollLinkEv} (eth : base.medium = .Ethernet)
    (prior : base.link.Rel₁ before l h)
    (returned : base.link.Rel₁ after (l ++ es) (h ++ [.above (.call request), .up (.answer answer_)]))
    (ordinary : ∀ e ∈ es, LinkEvNormal e) (run : linkApi.call before now request = ok (answer_, after))
    (within : after.now.val < U64.max) (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) := by
  rw [base.linkRel, eth] at prior returned
  unfold configuredLinkLogRelForMedium at prior returned
  dsimp only at prior returned
  by_cases large : 1280 ≤ base.mtu.val
  · rw [ite_eq_left large] at prior returned
    exact prior.1.call_arp_record returned.1 ordinary run within record
  · rw [ite_eq_right large] at prior returned
    exact prior.1.call_arp_record returned.1 ordinary run within record

/-- The actual Ethernet receive, its optional upper refusal, and both ARP
facts on the exact Link log of each returned state. With IPv6 on, it gives a place away
only for a neighbor its message names. -/
theorem PublicBase.arrive_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : List PollLinkEv} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer_ : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (eth : base.medium = .Ethernet) (prior : base.link.Rel₁ before l h)
    (fits : frame.bytes.length ≤ before.receive_limit.val) (early : before.now.val < U64.max)
    (ran : StackDriven.Prepare.linkTakes.arrive before now frame = ok (answer_, after))
    (notHeld : answer_ ≠ .Held) (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    (∃ es, base.link.Rel₁ after (l ++ es) (h ++ .below frame :: answer answer_) ∧
      Stamped base.link.r₁ l now (l ++ es) ∧ (∀ ev ∈ es, LinkEvNormal ev) ∧
      LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) ∧
      (1280 ≤ base.mtu.val → LinkLayerForm.LinkPlacesForHeard base.linkCfg l es) ∧
      (∀ packet, answer_ = .Up packet → ∀ why, ∃ next tail,
        StackDriven.Prepare.linkTakes.refused after now why = ok next ∧
        base.link.Rel₁ next (l ++ es ++ tail) (h ++ .below frame :: answer answer_ ++ [.above (.refusal why)]) ∧
        Stamped base.link.r₁ l now (l ++ es ++ tail) ∧ (∀ ev ∈ tail, LinkEvNormal ev) ∧
        LinkLayerForm.LinkArpRecord base.linkCfg next (l ++ es ++ tail) ∧
        (1280 ≤ base.mtu.val → LinkLayerForm.LinkPlacesForHeard base.linkCfg (l ++ es) tail))) ∨
    (answer_ = .Done ∧ ∃ es, base.link.Rel₁ after (l ++ es) (h ++ [.offered frame]) ∧
      Stamped base.link.r₁ l now (l ++ es) ∧ (∀ ev ∈ es, LinkEvNormal ev) ∧
      LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) ∧
      (1280 ≤ base.mtu.val → LinkLayerForm.LinkPlacesForHeard base.linkCfg l es) ∧
      (LinkLeftOnly base.link.r₁ l h → LinkLeftOnly base.link.r₁ (l ++ es) (h ++ [.offered frame]))) := by
  have shape := base.linkRel
  rw [eth] at shape
  have limited : after.receive_limit = before.receive_limit := LinkLayerTop.arrive_keeps_receive_limit ran
  have initial := shape ▸ prior
  rw [shape, base.linkRfc]
  unfold configuredLinkLogRelForMedium at initial ⊢
  dsimp only at initial ⊢
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at initial ⊢
    obtain ⟨actual, out, chosen, _, result⟩ :=
      LinkLayerForm.linkConfigRel_arrive_with_arp_record now frame initial.1 fits
    obtain ⟨sameAnswer, sameLink⟩ := Library.ok_pair_inj (chosen.symm.trans ran)
    subst actual
    subst out
    rcases result with took | offered
    · obtain ⟨es, returned, at_, time, _, refuses, plain, keeps, places⟩ := took
      have here : Stamped (LinkLayerForm.linkConfigRfc base.linkCfg) l now (l ++ es) := ⟨es, rfl, at_, time⟩
      have there := And.intro returned (limited.trans initial.2)
      have relation : base.link.Rel₁ after (l ++ es) (h ++ .below frame :: answer answer_) := by
        rw [shape]
        unfold configuredLinkLogRelForMedium
        dsimp only
        rw [ite_eq_left ipv6]
        exact there
      have bound := base.arp_clock_lt_of_stamped eth prior relation early (base.linkRfc.symm ▸ here)
      have afterArp := keeps bound record
      exact .inl ⟨es, there, here, (fun e member => LinkConfigEv.normal_of_not_setting (plain e member)),
        afterArp, fun _ => places, fun packet up why => by
          obtain ⟨out, tail, run, there, timed, on, normal, kept, places⟩ := refuses packet up why trivial
          exact ⟨out, tail, run, ⟨there, (LinkLayerTop.refused_keeps_receive_limit run).trans (limited.trans initial.2)⟩,
            here.grow timed on, fun e member => LinkConfigEv.normal_of_not_setting (normal e member), kept afterArp,
            fun _ => places⟩⟩
    · obtain ⟨done, _, waits, control, es, returned, at_, time, plain, keeps, places⟩ := offered
      have here : Stamped (LinkLayerForm.linkConfigRfc base.linkCfg) l now (l ++ es) := ⟨es, rfl, at_, time⟩
      have there := And.intro returned (limited.trans initial.2)
      have relation : base.link.Rel₁ after (l ++ es) (h ++ [.offered frame]) := by
        rw [shape]
        unfold configuredLinkLogRelForMedium
        dsimp only
        rw [ite_eq_left ipv6]
        exact there
      have bound := base.arp_clock_lt_of_stamped eth prior relation early (base.linkRfc.symm ▸ here)
      exact .inr ⟨done, es, there, here, (fun e member => LinkConfigEv.normal_of_not_setting (plain e member)),
        keeps bound record, fun _ => places, fun left => left.append_log.leave
          (StackAccept.kept_of_offered ((LinkLayerForm.linkConfigRel_logsOwn base.linkCfg).kept returned))
          control (returned.not_finished waits)⟩
  · rw [ite_eq_right ipv6] at initial ⊢
    obtain ⟨actual, out, chosen, _, result⟩ :=
      LinkLayerForm.disabledV6EthConfigRel_arrive_with_arp_record now frame initial.1 fits
    obtain ⟨sameAnswer, sameLink⟩ := Library.ok_pair_inj (chosen.symm.trans ran)
    subst actual
    subst out
    rcases result with took | offered
    · obtain ⟨es, returned, at_, time, _, refuses, plain, keeps⟩ := took
      have here : Stamped (LinkLayerForm.linkConfigRfc base.linkCfg) l now (l ++ es) := ⟨es, rfl, at_, time⟩
      have afterArp := keeps record
      exact .inl ⟨es, ⟨returned notHeld, limited.trans initial.2⟩, here,
        (fun e member => LinkConfigEv.normal_of_not_setting (plain e member)),
        afterArp, (absurd · ipv6), fun packet up why => by
          obtain ⟨out, tail, run, there, timed, on, normal, kept⟩ := refuses packet up why trivial
          exact ⟨out, tail, run, ⟨there, (LinkLayerTop.refused_keeps_receive_limit run).trans (limited.trans initial.2)⟩,
            here.grow timed on, fun e member => LinkConfigEv.normal_of_not_setting (normal e member), kept afterArp,
            (absurd · ipv6)⟩⟩
    · obtain ⟨done, _, waits, control, es, returned, at_, time, plain, keeps⟩ := offered
      exact .inr ⟨done, es, ⟨returned, limited.trans initial.2⟩, ⟨es, rfl, at_, time⟩,
        (fun e member => LinkConfigEv.normal_of_not_setting (plain e member)), keeps record, (absurd · ipv6),
        fun left => left.append_log.leave
          (StackAccept.kept_of_offered ((LinkLayerForm.disabledV6EthConfigRel_logsOwn base.linkCfg).kept returned))
          control (returned.not_finished waits)⟩

/-- Pull true notices in the order Link hands them up, and keep the ARP
record even when the upper layer refuses the selected notice. -/
theorem PublicBase.pull_arp_record (base : PublicBase p) {before : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : List PollLinkEv} (now : U64)
    (eth : base.medium = .Ethernet) (prior : base.link.Rel₁ before l h) (early : before.now.val < U64.max)
    (record : LinkLayerForm.LinkArpRecord base.linkCfg before l) :
    ∃ answer_ after es, linkTakes.pull before now = ok (answer_, after) ∧
      base.link.Rel₁ after (l ++ es) (h ++ pulled answer_) ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (∀ ev ∈ es, LinkEvNormal ev) ∧ LinkLayerForm.LinkArpRecord base.linkCfg after (l ++ es) ∧
      (1280 ≤ base.mtu.val → LinkLayerForm.LinkPlacesForHeard base.linkCfg l es) ∧
      (∀ packet, answer_ = .Up packet → ∀ why, ∃ next tail,
        linkTakes.refused after now why = ok next ∧
        base.link.Rel₁ next (l ++ es ++ tail) (h ++ [.up (.record packet), .above (.refusal why)]) ∧
        Stamped base.link.r₁ l now (l ++ es ++ tail) ∧ (∀ ev ∈ tail, LinkEvNormal ev) ∧
        LinkLayerForm.LinkArpRecord base.linkCfg next (l ++ es ++ tail) ∧
        (1280 ≤ base.mtu.val → LinkLayerForm.LinkPlacesForHeard base.linkCfg (l ++ es) tail)) := by
  rw [base.linkRel, eth] at prior ⊢
  rw [base.linkRfc]
  unfold configuredLinkLogRelForMedium at prior ⊢
  dsimp only at prior ⊢
  by_cases ipv6 : 1280 ≤ base.mtu.val
  · rw [ite_eq_left ipv6] at prior ⊢
    obtain ⟨answer_, after, es, run, returned, timed, on, refused, normal, pairs, requests, places⟩ :=
      LinkLayerForm.linkConfigRel_pull_with_arp_record now prior.1
    have limit := (LinkLayerTop.pull_keeps_receive_limit run).trans prior.2
    have clock := (Stamped.refl (r := LinkLayerForm.linkConfigRfc base.linkCfg) l now).grow timed on
    have arp := And.intro (pairs early record.1) (requests record.2)
    refine ⟨answer_, after, es, run, ⟨returned, limit⟩, clock,
      fun ev member => LinkConfigEv.normal_of_not_setting (normal ev member), arp, fun _ => places, ?_⟩
    intro packet up why
    obtain ⟨next, tail, again, returned, timed, on, normal, pairs, requests, places⟩ := refused packet up why trivial
    exact ⟨next, tail, again, ⟨returned, (LinkLayerTop.refused_keeps_receive_limit again).trans limit⟩,
      clock.grow timed on, fun ev member => LinkConfigEv.normal_of_not_setting (normal ev member),
      ⟨pairs arp.1, requests arp.2⟩, fun _ => places⟩
  · rw [ite_eq_right ipv6] at prior ⊢
    obtain ⟨answer_, after, es, run, returned, timed, on, refused, normal, keeps⟩ :=
      LinkLayerForm.disabledV6EthConfigRel_pull_with_arp_record now prior.1
    have limit := (LinkLayerTop.pull_keeps_receive_limit run).trans prior.2
    have clock := (Stamped.refl (r := LinkLayerForm.linkConfigRfc base.linkCfg) l now).grow timed on
    have arp := keeps record
    refine ⟨answer_, after, es, run, ⟨returned, limit⟩, clock,
      fun ev member => LinkConfigEv.normal_of_not_setting (normal ev member), arp, (absurd · ipv6), ?_⟩
    intro packet up why
    obtain ⟨next, tail, again, returned, timed, on, normal, keeps⟩ := refused packet up why trivial
    exact ⟨next, tail, again, ⟨returned, (LinkLayerTop.refused_keeps_receive_limit again).trans limit⟩,
      clock.grow timed on, fun ev member => LinkConfigEv.normal_of_not_setting (normal ev member), keeps arp,
      (absurd · ipv6)⟩

/-- Interpret a native pull using one selected suffix on either medium. -/
theorem PublicBase.pulled_with_arp_record (base : PublicBase p) {before after : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : List PollLinkEv} {now : U64}
    {answer_ : layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (prior : base.link.Rel₁ before l h) (record : LinkArpAt base before l)
    (run : linkTakes.pull before now = ok (answer_, after)) :
    ∃ es, base.link.Rel₁ after (l ++ es) (h ++ pulled answer_) ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (∀ ev ∈ es, LinkEvNormal ev) ∧ LinkArpAt base after (l ++ es) := by
  by_cases eth : base.medium = .Ethernet
  · obtain ⟨p, s, es, ran, returned, clock, plain, carried, _⟩ :=
      base.pull_arp_record now eth prior (record eth).1 (record eth).2
    obtain ⟨same, state⟩ := Library.ok_pair_inj (ran.symm.trans run)
    subst p
    subst s
    exact ⟨es, returned, clock, plain, record.step _ prior returned clock (fun _ => carried)⟩
  · obtain ⟨p, s, es, ran, returned, at_, on, _⟩ := (base.normalLinkPack l).m₁.pull now ⟨prior, .refl⟩
    obtain ⟨same, state⟩ := Library.ok_pair_inj (ran.symm.trans run)
    subst p
    subst s
    exact ⟨es, returned.1, ⟨es, rfl, at_, on⟩, returned.2.extract, fun h => (eth h).elim⟩

#print axioms PublicBase.arrive_arp_record
#print axioms PublicBase.pull_arp_record

end StackGlue.Poll
