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
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section Crossed

variable {R MB : Usize} {D : Type} {driver : device.Device D} {now : time.Instant}

theorem ColdWildcardLowerPrepared.alone {s mid : Stack R MB} {plan : Option tx.LowerStep} {lhe : List PollLinkEv}
    {ihe : List IpEv} (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) : LowerAlone lhe ihe := by
  cases prepared <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Link and IP agree on what passed between them, and no transport saw any of it. -/
theorem ColdWildcardLowerCrossed.alone {s out : Stack R MB} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) : LowerAlone lhe ihe := by
  cases crossed with
  | nothing prepared | full prepared => exact prepared.alone
  | link prepared =>
    obtain ⟨⟨up, down⟩, above, below⟩ := prepared.alone
    exact ⟨⟨by simpa using up, by simpa using down⟩, above, below⟩
  | ip => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Each frame the device was given is one Link wrote, with the same octets. -/
theorem ColdWildcardLowerCrossed.device_frames {s out : Stack R MB} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) :
    linkDeviceFrames lhe = frames.map .transmitted := by
  have still : ∀ {mid : Stack R MB} {plan lhe ihe}, ColdWildcardLowerPrepared s mid plan lhe ihe →
      linkDeviceFrames lhe = [] := fun prepared => by cases prepared <;> rfl
  cases crossed with
  | nothing prepared | full prepared => exact still prepared
  | link prepared => rw [linkDeviceFrames_append, still prepared]; rfl
  | ip => rfl

/-- No lower step leaves a frame alone. -/
theorem ColdWildcardLowerCrossed.no_offered {s out : Stack R MB} {dev dev' : D} {went : iface.Went}
    {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lhe ihe frames) :
    ∀ b, .offered b ∉ lhe := by
  have prep : ∀ {mid : Stack R MB} {plan lhe ihe}, ColdWildcardLowerPrepared s mid plan lhe ihe →
      ∀ b, .offered b ∉ lhe := fun p b mem => by cases p <;> simp at mem
  cases crossed with
  | nothing p | full p => exact prep p
  | link p => intro b mem; simp [prep p b] at mem
  | ip => intro b mem; simp at mem

end Crossed

variable {p : PublicProfile}

/-- The law of the lower step, from part C's law of IP. -/
theorem public_lower_step_law (spec : PublicIpSpec p) : PublicLowerStepLaw p := by
  intro before now went stack dev run m at_
  obtain ⟨free, limit⟩ := lower_step_unlimited run
  have ready : LowerStackReady (unlimitedStack before.ifaceState.stack) :=
    ⟨at_.lower.ready.linkDue, at_.lower.ready.linkClock, at_.lower.ready.ipClock⟩
  obtain ⟨le, lhe, ie, ihe, _, ops, crossed, returned, trace, rfl⟩ : ∃ le lhe ie ihe frames ops,
      ColdWildcardLowerCrossed p.driver now (unlimitedStack before.ifaceState.stack) (unlimitedStack stack) before.dev dev
        went lhe ihe frames ∧
      ColdWildcardLowerReturn (m.base.normalLinkPack m.linkLog) m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack before.ifaceState.stack) (unlimitedStack stack) m.linkLog m.linkEvents m.ipLog m.ipEvents le lhe ie ihe ∧
      LinkDeviceTransmitTrace p.driver now before.dev dev lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
    rcases at_.lower.lower with staged | aligned
    · obtain ⟨_, due, arpDue, _⟩ := m.base.linkClock.atTarget_fields staged.link
      have reached : m.linkTarget.val ≤ (unlimitedStack before.ifaceState.stack).last_now.val :=
        staged.targetTime.trans (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)
      have moved : iface.egress.InterfaceOf.lower_step p.driver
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
      exact ⟨le, lhe, ie, ihe, frames, ops, crossed', { returned with }, trace, exactFrames⟩
    · exact coldWildcardMany_lower_step_device_transmit (pack := m.base.normalLinkPack m.linkLog)
        ⟨⟨aligned.link, .refl⟩, aligned.ip, aligned.clock⟩ ready free
  obtain ⟨ie', ip, ipStamped, outputs⟩ := crossed.ip_went spec ⟨at_.lower.lower.ip, .refl⟩
    (at_.lower.lower.elim (·.clock) (·.clock))
  have written := returned.stack
  have clock : stack.last_now = before.ifaceState.stack.last_now := by
    simpa only using congrArg Stack.last_now written
  have gen : stack.config_gen = before.ifaceState.stack.config_gen := by
    simpa only using congrArg Stack.config_gen written
  have medium : stack.link.medium = m.base.medium := by
    have link := returned.lower.link.1
    rw [m.base.linkRel] at link
    exact (configuredLinkRelForMedium_media link).1
  obtain ⟨sources, addresses, sizes⟩ := lower_step_keeps_udp_source_fields run
  have frames := crossed.device_frames.trans (List.map_map ..)
  have linked : ∀ op, DeviceTransmitFrame.fromIp op ∉ ops := fun op here => by
    have length := congrArg List.length (trace.linkFrames.symm.trans frames)
    rw [List.length_map] at length
    exact Bool.noConfusion (List.filterMap_length_eq_length.mp length _ here)
  have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack stack) m.linkTarget (m.linkLog ++ le) (m.linkEvents ++ lhe) (m.ipLog ++ ie') (m.ipEvents ++ ihe) :=
    .inr ⟨returned.lower.link.1, ip.1, returned.lower.clock⟩
  exact .lower_wrote (applied := m.applied) (target := m.linkTarget) (owed := ⟨stack.ip⟩) at_
    { at_.lower with
      lower
      ready := ⟨returned.ready.linkDue, returned.ready.linkClock, returned.ready.ipClock⟩
      sources := at_.lower.sources.of_cache_eq sources addresses
      anyIpCopied := (congrArg (fun lists => (addressListsOf lists).any_ip) addresses).trans
        (at_.lower.anyIpCopied.trans (lower_step_keeps_installed_routes run).anyIp.symm)
      sizesCopied := by change PayloadsAt _ stack.sizes; rw [sizes]; exact at_.lower.sizesCopied
      medium
      marked := by rw [gen]; exact at_.lower.marked
      maxTime := by rw [clock]; exact at_.lower.maxTime
      timeRead := by rw [clock]; exact at_.lower.timeRead
      installed := at_.lower.installed.of_same (lower_step_keeps_installed_routes run)
      owed := ⟨rfl⟩
      called := lower_step_keeps_link linkCalled_keeps run at_.lower.called
      held := .quiet (m := m) at_.lower lower (lower_step_keeps_link (held4_keeps _) run rfl)
        returned.lower.link.2.extract crossed.alone.linked ip.2.extract }
    crossed.alone frames (fun op here => (linked op here).elim) ⟨ops, trace.device, rfl⟩ limit
    rfl rfl ip.2.extract returned.lower.link.2.extract ⟨le, rfl, returned.linkAt, returned.linkOnTime⟩ ipStamped
    crossed.no_offered
    ⟨fun sent read => by
      change ipOwedOutputs (m.ipLog ++ ie') = _
      rw [ipOwedOutputs_append, outputs, crossed.sent ready read], crossed.alone.units rfl⟩

#print axioms ColdWildcardLowerCrossed.alone
#print axioms ColdWildcardLowerCrossed.device_frames
#print axioms public_lower_step_law

end StackGlue.Poll
