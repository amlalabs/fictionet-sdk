import StackProofs.Top.Glue.PollLinkSettingsStamped
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTime
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached

/-! # What a call that sets something logs at Link and IP is on the stack's clock

`PublicLowerReached.settings_stamped`: from one reached state to another, where Link logged settings at the
stack's clock and IP events at IP's, or with no time of their own. -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls LinkLayerForm IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before next : p.Iface} {m n : PublicModel p}

/-- Link's history is reached at a time that is not after the stack's clock. -/
theorem PublicLowerReached.linkStage (at_ : PublicLowerReached p before m) :
    ∃ target, target.val ≤ before.stack.last_now.val ∧
      m.base.linkClock.Stage (unlimitedStack before.stack).link target m.linkLog m.linkEvents := by
  obtain ⟨target, staged⟩ := at_.lower.staged ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩ at_.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms at_.maxTime).2] at early
  exact ⟨target, early, staged.link⟩

/-- The clock IP moves to is the time of a call at the stack's. -/
theorem PublicLowerReached.clocked_now (at_ : PublicLowerReached p before m) :
    (clocked before.stack).ip.host.now.val = callTime before.stack.last_now := by
  rw [StackGlue.Poll.clocked_now, callNow_val]
  exact Nat.max_eq_right (at_.lower.elim (·.clock) (·.clock))

/-- On Ethernet the clock of a direct call of Link is the stack's. -/
theorem PublicLowerReached.ethernet_clock (at_ : PublicLowerReached p before m)
    (on : before.stack.link.medium = .Ethernet) :
    m.linkRules.clock m.linkLog before.stack.last_now = before.stack.last_now.val :=
  let ⟨_, early, stage⟩ := at_.linkStage
  m.base.ethernet_clock (at_.medium.symm.trans on) stage early (callNow_eq_of_le_max_instant_ms at_.maxTime).1

theorem PublicLowerReached.settings_stamped (at_ : PublicLowerReached p before m) (after : PublicLowerReached p next n)
    {link : List LinkConfigEv} {ip : List IpNativeRoutedEv} {T : U64} (base : n.base = m.base)
    (linkLog : n.linkLog = m.linkLog ++ link) (ipLog : n.ipLog = m.ipLog ++ ip)
    (settings : ∀ e ∈ link, SettingAt (m.linkRules.clock m.linkLog T) e)
    (starts : RequestsPutOff m.base.linkCfg (m.linkRules.clock m.linkLog T) m.linkLog link)
    (timed : ∀ e ∈ ip, ∀ t, m.ipRules.time e = some t → t = (clocked before.stack).ip.host.now.val)
    (at_time : T = before.stack.last_now := by rfl) :
    Stamped m.linkRules m.linkLog T n.linkLog ∧ PublicIpAt m T n.ipLog := by
  cases at_time
  obtain ⟨_, _, stage⟩ := at_.linkStage
  obtain ⟨_, _, stage'⟩ := after.linkStage
  have linkRel := m.base.linkClock.at_target stage
  have linkRel' := n.base.linkClock.at_target stage'
  have ipRel' := after.lower.ip
  generalize m.base.linkClock.atTarget _ _ = there at linkRel
  generalize n.base.linkClock.atTarget _ _ = there' at linkRel'
  rw [base, linkLog] at linkRel'
  rw [base, ipLog] at ipRel'
  rw [linkLog, ipLog]
  have at_time : m.ipRules.At (callTime before.stack.last_now) ip := fun e inside t time =>
    (timed e inside t time).trans at_.clocked_now
  exact ⟨m.base.settings_stamped linkRel linkRel' settings starts,
    .call at_time (ipOwnClock_onTime.1 (at_.lower.ip.calledInTime ipRel' at_time).onTime)⟩

#print axioms PublicLowerReached.settings_stamped

end StackGlue.Poll
