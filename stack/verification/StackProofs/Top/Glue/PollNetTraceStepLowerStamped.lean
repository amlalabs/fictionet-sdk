import StackProofs.Top.Glue.PollNetTraceStepLowerShown
import StackProofs.Top.Glue.PollPublicSettingsStamped

/-! # What a call that is no poll logs at Link and at IP is on the stack's clock

For a poll the case `poll` of `PublicCall.Saw` says so. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem LearnShownWithForget.settingAt {R MB : Usize} {medium : fictionet_layer_link.Medium}
    {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize} {events : List LinkConfigEv} {time : Nat}
    (shown : LearnShownWithForget medium before after address mac events)
    (clock : medium = .Ethernet → time = before.last_now.val) : ∀ e ∈ events, SettingAt time e := by
  cases medium with
  | Ip => obtain rfl := shown; exact fun _ no => nomatch no
  | Ethernet =>
    rw [clock rfl]
    obtain ⟨own, ⟨just, _⟩, ⟨_, rfl⟩ | ⟨_, forgot, rfl, lost⟩⟩ := shown
    · exact onlyTime_settings just
    · intro e member
      rcases List.mem_append.mp member with earlier | erased
      · rcases List.mem_append.mp earlier with timed | taught
        · exact onlyTime_settings just e timed
        · exact List.mem_singleton.mp taught ▸ trivial
      · obtain ⟨forget, occurred, rfl⟩ := List.mem_map.mp erased
        obtain ⟨entry, _, _, rfl⟩ := lost forget occurred
        exact .inr (.inr (.inl ⟨entry.1, entry.2, rfl⟩))

/-- Link's events are settings at the clock of the call, and IP's have no time of their own. -/
theorem PublicCall.Saw.lower_settings {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (noPoll : call.isPoll = false)
    (reached : PublicReached p before m) :
    (∀ e ∈ PublicObservation.linkSteps seen,
      SettingAt (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) e) ∧
    (∀ e ∈ PublicObservation.ipSteps seen, m.ipRules.time e = none) ∧
    RequestsPutOff m.base.linkCfg (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now)
      m.linkLog (PublicObservation.linkSteps seen) := by
  have shown := saw.lowerShown
  cases call with
  | poll | pollEgress | pollIngressSingle | pollMaintenance => exact nomatch noPoll
  | setIpAddrs =>
    obtain ⟨_, _, gave, links, ips⟩ := (saw.of_setting rfl).addresses
    rw [links, ips]
    rcases gave with ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, rfl⟩ | ⟨_, link, ip, adds, _, rfl⟩⟩
    · exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), requestsPutOff_of_no_request6 (fun _ _ _ _ no => nomatch no)⟩
    · exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), requestsPutOff_of_no_request6 (fun _ _ _ _ no => nomatch no)⟩
    · obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) link ip
      rw [linkRead, ipRead]
      exact ⟨adds.settingAt, adds.ipUntimed, adds.requestsPutOff⟩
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
  | setAnyIp _ _ _ _ | joinGroup4 _ _ _ _ | joinGroup6 _ _ _ _ | leaveGroup4 _ _ _ _ | leaveGroup6 _ _ _ _
  | setReassemblyTimeout _ _ _ _ =>
    obtain ⟨link, ip⟩ := shown
    rw [link, ip]
    exact ⟨(fun _ no => nomatch no), (fun _ here => List.mem_singleton.mp here ▸ rfl), requestsPutOff_of_no_request6 (by simp)⟩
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
      Stamped m.ipRules m.ipLog before.ifaceState.stack.last_now next.ipLog :=
  let ⟨link, ip, starts⟩ := saw.lower_settings noPoll reached
  reached.lower.settings_stamped there.lower follows.base follows.linkLog follows.ipLog link starts ip

#print axioms PublicCall.Saw.lowerStamped

end StackGlue.Poll
