import LinkLayer.Top.DeferralOnRecord
import LinkLayer.Top.FrameOffered
import LinkLayer.Top.RestsAt
import StackProofs.Top.Glue.PollEndRefusedLink
import StackProofs.Top.Glue.PollLinkRestsOnRecord
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet

/-! # The device's "later" goes on Link's record

Where the egress loop of a poll ends, the device may have refused a frame, and one of Link's own may wait. The code does not
tell Link. The refusal is on Link's record all the same, at the clock of the stack, and the timers that wait for the device are not
late by it (`public_link_rested`). No native step is made: the state stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- With IPv6 or without. -/
private theorem configured_deferral {c : _root_.Link.Calls.Config} {mtu : U32} {s : p.link.State}
    {l : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkLogRelForMedium c mtu .Ethernet True s l h)
    (offered : FrameOffered s) (none_ : NoAnycast l) (now : U64) :
    DeferralOnRecord (configuredLinkLogRelForMedium c mtu .Ethernet True) c s l h now := by
  by_cases wide : 1280 ≤ mtu.val <;> simp only [configuredLinkLogRelForMedium, wide, ↓reduceIte] at rel
  · have made := rel.1.record_deferral offered none_ now
    exact ⟨by simp only [configuredLinkLogRelForMedium, wide, ↓reduceIte]; exact ⟨made.rel, rel.2⟩, made.onTime, made.ahead⟩
  · have made := rel.1.record_deferral now
    exact ⟨by simp only [configuredLinkLogRelForMedium, wide, ↓reduceIte]; exact ⟨made.rel, rel.2⟩, made.onTime, made.ahead⟩

/-- Where Link stands at the clock of the stack, its state is at its record. -/
private theorem PublicLowerReached.link_at (at_ : PublicLowerReached p state.ifaceState m)
    (time : state.ifaceState.stack.link.now = state.ifaceState.stack.last_now) :
    configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True (unlimitedStack state.ifaceState.stack).link
      m.linkLog m.linkEvents := by
  obtain ⟨target, staged⟩ := at_.lower.staged at_.ready.any_limit at_.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms at_.maxTime).2] at early
  obtain rfl : (unlimitedStack state.ifaceState.stack).link.now = target :=
    UScalar.eq_of_val_eq (le_antisymm (m.base.linkClock.clock_le staged.link)
      (early.trans_eq (congrArg UScalar.val ((LinkReceiveLimit.limited_now ..).trans time).symm)))
  exact m.base.link_log_at staged.link

/-- The device refused a frame: its "later" goes on Link's record. -/
private theorem public_deferral_ran (at_ : PublicPollAt p state m) (offered : FrameOffered state.ifaceState.stack.link)
    (time : state.ifaceState.stack.link.now = state.ifaceState.stack.last_now) (none_ : NoAnycast m.linkLog) :
    PublicPollRan p state state m (PublicNoDevice state state) fun next =>
      (AheadBy id next.base.linkCfg next.linkLog (state.ifaceState.stack.last_now.val + 1) ∧
        next.linkLog = m.linkLog ++ [.normal (.deferred state.ifaceState.stack.last_now.val)]) ∧
      PublicBookStill m next := by
  have medium : m.base.medium = .Ethernet := at_.lower.medium.symm.trans offered.1
  have rel := at_.lower.link_at time
  rw [medium] at rel
  obtain ⟨after, onTime, ahead⟩ := configured_deferral rel (FrameOffered.any_limit.mpr offered) none_
    state.ifaceState.stack.last_now
  rw [LinkReceiveLimit.limited_now] at after onTime ahead
  have latest := configuredLinkRel_latest rel
  have rules : m.linkRules = linkConfigRfc m.base.linkCfg := m.base.linkRfc
  have clock : m.linkRules.clock m.linkLog state.ifaceState.stack.last_now = state.ifaceState.stack.link.now.val := by
    have read := (callTime_eq_val_of_le_max_instant at_.lower.maxTime).2.2
    rw [Machines.Rfc.clock, rules, latest, LinkReceiveLimit.limited_now, read, ← time]
    exact max_self _
  rw [← medium, ← m.base.linkRel] at after
  have alone : LowerAlone [.deferred (Machines.callTime state.ifaceState.stack.last_now)] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine .lower_alone (next := state.ifaceState) (applied := m.applied) (target := m.linkTarget) (owed := m.owed)
    (le := [.normal (.deferred state.ifaceState.stack.link.now.val)]) (ie := []) at_ ?_ (by rw [List.append_nil]; exact id) alone
        rfl rfl rfl rfl (List.forall_mem_nil _)
    (fun _ member => ⟨_, List.mem_singleton.mp member⟩) ⟨_, rfl, ?_, ?_⟩ (by rw [List.append_nil]; exact .refl _ _)
    (by simp) ⟨⟨by rw [← time]; exact ahead, by rw [← time]; rfl⟩, rfl, rfl, List.append_nil _, alone.unasked rfl,
      fun _ _ => ⟨_, rfl, .deferral⟩⟩
  · have ip := at_.lower.lower.ip
    have ipClock := at_.lower.lower.elim (·.clock) (·.clock)
    exact { at_.lower with
      lower := .inr ⟨after, by simpa [PublicModel.lowerWent] using ip, ipClock⟩
      owed := ⟨at_.lower.owed.layer⟩
      arp := .of_aligned after fun ethernet => (at_.lower.arp ethernet _ latest).deferral
        (m.base.linkRfc ▸ m.base.link.m₁.kept (by rw [m.base.linkRel, medium]; exact rel)) (by simp)
        (m.base.linkRfc ▸ m.base.link.m₁.kept after) }
  · rw [clock, rules]; exact deferral_at _
  · rw [clock, rules]; exact onTime

/-- **Where the egress loop ends, Link's record says that no timer of it is late.** The device's "later" goes on that
record only when the device refused a frame, and then once, at the clock of the stack. -/
theorem public_link_rested (laws : PublicPollStepLaws p) {start : p.State} {now : fictionet_core.Time}
    {isIp udpEmpty before changed noFull : Bool} {refused : Prop}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start state before changed noFull)
    (full : noFull = false → refused) (here : PublicLoopState p isIp start) (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) :
    PublicPollMade p state state m (PublicNoDevice state state) (PublicNoSteps p) fun next =>
      (PublicSynced p state next ∧ LinkRestsOnRecord refused state next) ∧ (next.linkLog = m.linkLog ∨
        refused ∧
          next.linkLog = m.linkLog ++ [.normal (.deferred state.ifaceState.stack.last_now.val)]) := by
  by_cases none_ : NoAnycast m.linkLog
  · obtain rests | ⟨isFull, time⟩ := egress_loop_link_leaves laws run here
    · exact .still at_ ⟨⟨synced, fun _ => .inl rests⟩, .inl rfl⟩
    cases medium : state.ifaceState.stack.link.medium with
    | Ip => exact .still at_ ⟨⟨synced, fun _ => .inl (.inl medium)⟩, .inl rfl⟩
    | Ethernet =>
      obtain ⟨_, settled⟩ := (run.keeps laws here .nothing fun _ _ => trivial).1.2.settled (time ▸ Nat.min_le_left ..)
      have offered := FrameOffered.of_settled settled medium
      exact PublicPollRan.madeNone at_ ((public_deferral_ran at_ offered time none_).weaken (fun _ h => h) fun _ base _ made =>
        ⟨⟨⟨by unfold PublicSynced; rwa [base], fun _ => .inr ⟨full isFull, ⟨_, made.1.2⟩, made.1.1⟩⟩,
          .inr ⟨full isFull, made.1.2⟩⟩, made.2⟩)
  · exact .still at_ ⟨⟨synced, fun no => absurd no none_⟩, .inl rfl⟩

end StackGlue.Poll
