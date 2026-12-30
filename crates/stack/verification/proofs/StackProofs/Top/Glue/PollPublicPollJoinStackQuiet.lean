import StackProofs.Top.Glue.PollPublicPollJoinKept
import StackProofs.Top.Glue.PollPublicPollJoinSteps

/-! # A step of Link and IP alone, with no device and nothing for the transports

Link and IP go on from their histories; the model gets exactly what they added. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The model after Link and IP went on alone. -/
def PublicModel.lowerWent (m : PublicModel p) (applied : iface.Addressing) (target : U64) (le : List LinkConfigEv)
    (lhe : List PollLinkEv) (ie : List IpNativeRoutedEv) (ihe : List IpEv) (owed : IpOwedPoint p.ip) :
    PublicModel p :=
  { m with
    applied, linkTarget := target
    linkLog := m.linkLog ++ le, linkEvents := m.linkEvents ++ lhe
    ipLog := m.ipLog ++ ie, ipEvents := m.ipEvents ++ ihe, owed }

/-- What it shows: the moves and the crossings of the two layers. -/
def lowerSeen (p : PublicProfile) (le : List LinkConfigEv) (lhe : List PollLinkEv) (ie : List IpNativeRoutedEv)
    (ihe : List IpEv) : List (PublicObservation p) :=
  le.map .linkStep ++ lhe.map .link ++ ie.map .ipStep ++ ihe.map .ip

theorem PublicModel.lowerWent_follows (m : PublicModel p) (applied : iface.Addressing) (target : U64)
    (le : List LinkConfigEv) (lhe : List PollLinkEv) (ie : List IpNativeRoutedEv) (ihe : List IpEv)
    {owed : IpOwedPoint p.ip} :
    m.Follows (lowerSeen p le lhe ie ihe) (m.lowerWent applied target le lhe ie ihe owed) := by
  constructor <;> simp [lowerSeen, PublicModel.lowerWent, PublicObservation.linkSteps, PublicObservation.links,
    PublicObservation.ipSteps, PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps,
    PublicObservation.udpSteps, PublicObservation.udps, PublicObservation.udpEnds, List.filterMap_map, UdpRowsMade.same]

/-- Link's side of a reached lower part, at its form. -/
theorem PublicLowerReached.linkKept {s : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p s m) :
    Kept m.base.link.r₁ _root_.Link.Calls.linkReading m.linkLog m.linkEvents := by
  rcases at_.lower with staged | aligned
  · exact m.base.link.m₁.kept (m.base.linkClock.at_target staged.link)
  · exact m.base.link.m₁.kept aligned.link

theorem PublicLowerReached.ipKept {s : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p s m) :
    Kept (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading m.ipLog m.ipEvents := by
  obtain ⟨_, _, _, _, _, _, st⟩ := at_.lower.ip
  exact st.kept

/-- What the two layers added is joined, and the transports saw nothing of it. -/
structure LowerAlone (lhe : List PollLinkEv) (ihe : List IpEv) : Prop where
  linked : LinkedRecords lhe ihe
  ups : ups (unlesson ipLessonCall ipLessonAnswer ihe) = []
  aboves : aboves (unlesson ipLessonCall ipLessonAnswer ihe) = []

/-- No transport asked IP to send in it. -/
theorem LowerAlone.unasked {m next : PublicModel p} {lhe : List PollLinkEv} {ihe : List IpEv} (alone : LowerAlone lhe ihe)
    (events : next.ipEvents = m.ipEvents ++ ihe) : PublicUnasked m next := by
  have none_ {asked} (plain : lessonEv ipLessonCall ipLessonAnswer (.above asked : IpEv) = false) : .above asked ∉ ihe :=
    fun here => List.not_mem_nil (alone.aboves ▸
      List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨here, by rw [plain]; rfl⟩, rfl⟩ : asked ∈ [])
  exact ⟨ihe, events, fun _ _ => none_ rfl, fun _ => none_ rfl⟩

theorem PublicCrossed.lowerWent {s : p.Iface} {m : PublicModel p} {applied : iface.Addressing} {target : U64}
    {le : List LinkConfigEv} {lhe : List PollLinkEv} {ie : List IpNativeRoutedEv} {ihe : List IpEv}
    {owed : IpOwedPoint p.ip} (crossed : PublicCrossed p m) (inside : m.Inside m.ipLog → m.Inside (m.ipLog ++ ie))
    (alone : LowerAlone lhe ihe)
    (at_ : PublicLowerReached p s (m.lowerWent applied target le lhe ie ihe owed)) :
    PublicCrossed p (m.lowerWent applied target le lhe ie ihe owed) := by
  obtain ⟨items, H, crossing, written, records, merge⟩ := crossed.upper
  have linked := crossed.lower.linked
  refine ⟨⟨at_.linkKept, at_.ipKept, ⟨?_, ?_⟩⟩, at_.ipKept, crossed.tcp, crossed.udp, inside crossed.inside, items, H, crossing,
      written, ⟨?_, ?_⟩, merge⟩
  · change Machines.Calls.ups (_ ++ _) = (came (_ ++ _)).map _
    rw [ups_append, came_append, List.map_append, linked.up, alone.linked.up]
  · change Machines.Calls.aboves (_ ++ _) = (downs (_ ++ _)).map _
    rw [aboves_append, downs_append, List.map_append, linked.down, alone.linked.down]
  · change Machines.Calls.ups (unlesson _ _ (_ ++ _)) = _
    rw [unlesson_append, ups_append, records.up, alone.ups, List.append_nil]
  · change Machines.Calls.aboves (unlesson _ _ (_ ++ _)) = _
    rw [unlesson_append, aboves_append, records.down, alone.aboves, List.append_nil]

/-- The step of the model when only Link and IP moved, with the frames the device took. -/
theorem PublicPollRan.lower_wrote {before : p.State} {next : p.Iface} {dev : p.D} {m : PublicModel p}
    {applied : iface.Addressing} {target : U64} {le : List LinkConfigEv} {lhe : List PollLinkEv}
    {ie : List IpNativeRoutedEv} {ihe : List IpEv} {writes : List (DeviceTransmitFrame p.D)}
    {device : List (PublicDeviceEvent p.D) → Prop} {extra : PublicModel p → Prop}
    {owed : IpOwedPoint p.ip} (at_ : PublicPollAt p before m)
    (lower : PublicLowerReached p next (m.lowerWent applied target le lhe ie ihe owed))
    (inside : m.Inside m.ipLog → m.Inside (m.ipLog ++ ie)) (alone : LowerAlone lhe ihe)
    (frames : linkDeviceFrames lhe = writes.map fun w => .transmitted w.operation.emitted.val)
    (bypass : ∀ op, .fromIp op ∈ writes → m.base.medium = .Ip)
    (native : device (writes.map .transmitted))
    (limit : next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit)
    (changed : next.changed = before.ifaceState.changed)
    (addressing : next.cx.addressing = before.ifaceState.cx.addressing)
    (ipQuiet : ∀ e ∈ ie, IpEvSetsNothing e)
    (linkNormal : ∀ e ∈ le, LinkEvNormal e)
    (linkStamped : Stamped m.linkRules m.linkLog before.ifaceState.stack.last_now (m.linkLog ++ le))
    (ipStamped : PublicIpAt m before.ifaceState.stack.last_now (m.ipLog ++ ie))
    (noOffered : ∀ b, .offered b ∉ lhe)
    (holds : extra (m.lowerWent applied target le lhe ie ihe owed))
    (now : next.now = before.ifaceState.now := by rfl) :
    PublicPollRan p before ⟨next, dev, before.sockets⟩ m device extra := by
  have seen := m.lowerWent_follows applied target le lhe ie ihe (owed := owed)
  have noTcpStep : PublicObservation.tcpSteps (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) = [] := by
    simp [lowerSeen, PublicObservation.tcpSteps, List.filterMap_map]
  have noTcp : PublicObservation.tcps (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) = [] := by
    simp [lowerSeen, PublicObservation.tcps, List.filterMap_map]
  have noUdp : PublicObservation.udps (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) = [] := by
    simp [lowerSeen, PublicObservation.udps, List.filterMap_map]
  have quiet : PublicPollQuiet before ⟨next, dev, before.sockets⟩
      (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) m.udp.log.sends :=
    .of_normal changed addressing
      (by simpa [lowerSeen, PublicObservation.ipSteps, List.filterMap_map] using ipQuiet)
      (by simpa [lowerSeen, PublicObservation.linkSteps, List.filterMap_map] using linkNormal)
      ⟨[], by rw [noUdp]; exact .nil⟩ (by simp [noTcp]) (by rw [noUdp]; rfl)
      (by rw [noUdp]; exact List.forall_mem_nil _) ((PublicUnheard.of_none noTcp noUdp).marked (.refl _))
  refine ⟨m.lowerWent applied target le lhe ie ihe owed, writes.map .transmitted ++ lowerSeen p le lhe ie ihe,
    ?_, ?_, ?_, ?_, ?_, ?_, limit, quiet.kept noTcpStep noTcp noUdp rfl rfl,
    ⟨at_.sameClock lower now, rfl, linkStamped, ipStamped, .refl _ _⟩,
    at_.of_link_quiet rfl rfl rfl noOffered lower at_.tcp ?_ (at_.crossed.lowerWent inside alone lower) at_.synced, holds⟩
  · have none_ : m.Follows (writes.map .transmitted) m := by
      constructor <;> simp [PublicObservation.linkSteps, PublicObservation.links, PublicObservation.ipSteps,
        PublicObservation.ips, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udpSteps,
        PublicObservation.udps, PublicObservation.udpEnds, List.filterMap_map, UdpRowsMade.same]
    exact none_.trans seen
  · have shown : PublicObservation.device (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) =
        writes.map .transmitted := by
      simp [lowerSeen, PublicObservation.device, List.filterMap_map]
    rw [shown]; exact native
  · have links : PublicObservation.links (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) = lhe := by
      simp [lowerSeen, PublicObservation.links, List.filterMap_map]
    have device : PublicObservation.deviceLinkFrames (writes.map .transmitted ++ lowerSeen p le lhe ie ihe) =
        writes.map (fun w => .transmitted w.operation.emitted.val) := by
      simp [lowerSeen, PublicObservation.deviceLinkFrames, List.filterMap_map]
    rw [links, frames, device]
  · intro op here
    exact bypass op (by simpa [lowerSeen] using here)
  · simp [lowerSeen, PublicObservation.framesRead, List.filterMap_map]
  · simp [lowerSeen, PublicObservation.framesOverLimit, List.filterMap_map]
  · exact { at_.udp with }

/-- The same with no device call. -/
theorem PublicPollRan.lower_alone {before : p.State} {next : p.Iface} {m : PublicModel p}
    {applied : iface.Addressing} {target : U64} {le : List LinkConfigEv} {lhe : List PollLinkEv}
    {ie : List IpNativeRoutedEv} {ihe : List IpEv} {extra : PublicModel p → Prop}
    {owed : IpOwedPoint p.ip} (at_ : PublicPollAt p before m)
    (lower : PublicLowerReached p next (m.lowerWent applied target le lhe ie ihe owed))
    (inside : m.Inside m.ipLog → m.Inside (m.ipLog ++ ie)) (alone : LowerAlone lhe ihe) (frames : linkDeviceFrames lhe = [])
    (limit : next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit)
    (changed : next.changed = before.ifaceState.changed)
    (addressing : next.cx.addressing = before.ifaceState.cx.addressing)
    (ipQuiet : ∀ e ∈ ie, IpEvSetsNothing e)
    (linkNormal : ∀ e ∈ le, LinkEvNormal e)
    (linkStamped : Stamped m.linkRules m.linkLog before.ifaceState.stack.last_now (m.linkLog ++ le))
    (ipStamped : PublicIpAt m before.ifaceState.stack.last_now (m.ipLog ++ ie))
    (noOffered : ∀ b, .offered b ∉ lhe)
    (holds : extra (m.lowerWent applied target le lhe ie ihe owed))
    (now : next.now = before.ifaceState.now := by rfl) :
    PublicPollRan p before (before.withIface next) m (PublicNoDevice before (before.withIface next)) extra :=
  .lower_wrote (writes := []) at_ lower inside alone frames (fun _ here => nomatch here) ⟨rfl, rfl⟩ limit
    changed addressing ipQuiet linkNormal linkStamped ipStamped noOffered holds now

#print axioms PublicPollRan.lower_wrote
#print axioms PublicPollRan.lower_alone

end StackGlue.Poll
