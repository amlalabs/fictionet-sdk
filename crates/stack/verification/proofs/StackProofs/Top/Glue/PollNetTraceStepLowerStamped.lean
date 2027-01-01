import StackProofs.Top.Glue.PollNetTraceStepLowerShown
import StackProofs.Top.Glue.PollPublicPollJoinTimed
import StackProofs.Top.Glue.PollPublicSettingsStamped
import StackProofs.Top.Glue.PollSetIpAddrsClock

/-! # What a call that is no poll logs at Link and at IP is on the stack's clock

For a poll the case `poll` of `PublicCall.Saw` says so. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Where the layers hand nothing up, Link's events are settings at the clock of the call, and IP's are at IP's, or have no
time of their own. -/
theorem PublicCall.Saw.lower_settings {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (still : call.handsUp = false)
    (reached : PublicReached p before m) :
    (∀ e ∈ PublicObservation.linkSteps seen,
      SettingAt (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) e) ∧
    (∀ e ∈ PublicObservation.ipSteps seen, ∀ t, m.ipRules.time e = some t →
      t = (clocked before.ifaceState.stack).ip.host.now.val) ∧
    RequestsPutOff m.base.linkCfg (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now)
      m.linkLog (PublicObservation.linkSteps seen) := by
  have shown := saw.lowerShown
  cases call with
  | poll | pollEgress | pollIngressSingle => exact nomatch still
  | setIpAddrs =>
    obtain ⟨link, ip⟩ := shown.2.2.1 still
    rw [link, ip]
    exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), requestsPutOff_of_no_request6 (by simp)⟩
  | applyRoutes =>
    obtain ⟨_, _, _, ⟨link, ip, adds, -, rfl, -⟩, told, rfl⟩ := saw.of_setting rfl rfl
    obtain ⟨-, noLink, noIp⟩ := told.quiet
    obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) link ip
    rw [PublicObservation.linkSteps_append, PublicObservation.ipSteps_append, noLink, noIp, linkRead, ipRead, List.append_nil,
      List.append_nil]
    exact ⟨adds.settingAt, adds.ipTime, adds.requestsPutOff⟩
  | learnNeighbour4 _ _ _ _ _ =>
    obtain ⟨ip, link⟩ := shown
    rw [ip]
    refine ⟨link.settingAt reached.lower.ethernet_clock, (fun _ no => nomatch no), requestsPutOff_of_no_request6 ?_⟩
    intro _ _ _ _ hm
    rcases link.event hm with ⟨_, h⟩ | h <;> cases h
  | setHardwareAddr _ _ _ _ =>
    obtain ⟨ip, link⟩ := shown
    rw [ip]
    refine ⟨fun e here => ?_, (fun _ no => nomatch no), requestsPutOff_of_no_request6 ?_⟩
    · rcases link with none_ | ⟨_, _, _, _, one⟩
      · rw [none_] at here; exact nomatch here
      · rw [one] at here; exact List.mem_singleton.mp here ▸ trivial
    · intro _ _ _ _ hm
      rcases link with none_ | ⟨_, _, _, _, one⟩
      · rw [none_] at hm; cases hm
      · rw [one] at hm; cases List.mem_singleton.mp hm
  | setAnyIp _ _ _ _ | joinGroup4 _ _ _ _ | joinGroup6 _ _ _ _ | leaveGroup4 _ _ _ _ | leaveGroup6 _ _ _ _ =>
    obtain ⟨link, _, -, ip⟩ := shown
    rw [link, ip]
    exact ⟨(fun _ no => nomatch no), (fun _ here _ timed => by cases List.mem_singleton.mp here; cases timed),
      requestsPutOff_of_no_request6 (by simp)⟩
  | setReassemblyTimeout _ _ _ _ =>
    obtain ⟨link, ip⟩ := shown
    rw [link, ip]
    exact ⟨(fun _ no => nomatch no), (fun _ here _ timed => by cases List.mem_singleton.mp here; cases timed),
      requestsPutOff_of_no_request6 (by simp)⟩
  | _ =>
    obtain ⟨link, ip⟩ := shown
    rw [link, ip]
    exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), requestsPutOff_of_no_request6 (by simp)⟩

/-- **The step of a call that is no poll** adds to the logs of Link and IP at the stack's clock, and leaves nothing
late there. -/
theorem PublicCall.Saw.lowerStamped {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (noPoll : call.isPoll = false)
    (follows : m.Follows seen next) (reached : PublicReached p before m) (there : PublicReached p after next) :
    Stamped m.linkRules m.linkLog before.ifaceState.stack.last_now next.linkLog ∧
      PublicIpAt m before.ifaceState.stack.last_now next.ipLog := by
  cases up : call.handsUp with
  | false =>
    obtain ⟨link, ip, starts⟩ := saw.lower_settings up reached
    exact reached.lower.settings_stamped there.lower follows.base follows.linkLog follows.ipLog link starts ip
  | true =>
    cases call with
    | setIpAddrs _ answer _ _ ran =>
      obtain rfl : answer = true := up
      obtain ⟨_, _, _, _, gives, gave, _, ⟨no, -⟩ | ⟨-, told⟩⟩ := saw.addresses
      · cases no
      obtain ⟨link, ip⟩ := gave.stamped reached told.reached
      have timed := told.timed
      rw [show (before.withIface _).ifaceState.stack.last_now = _ from reached.give_ip_addrs_clock gives] at timed
      have link' := timed.link
      rw [PublicModel.linkRules, gave.follows.base] at link'
      exact ⟨link.trans link', ip.trans gave.follows.base timed.ip⟩
    | poll | pollEgress | pollIngressSingle => cases noPoll
    | _ => cases up

#print axioms PublicCall.Saw.lowerStamped

end StackGlue.Poll
