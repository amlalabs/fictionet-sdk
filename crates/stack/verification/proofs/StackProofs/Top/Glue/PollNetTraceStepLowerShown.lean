import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceStepQuietCalls
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # What each public call logs at Link and at IP, in one statement

`PublicCall.LowerShown` is what each public call adds to Link's log and to IP's log: what the law of the four
polls says (`PublicPollQuiet`), of `setIpAddrs`, of each of the nine calls that set one thing, and that every
other call logs nothing there. `PublicCall.Saw.lowerShown`: the step the native code of a call made shows it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What the law of the call says its step added to Link's log and to IP's log. -/
def PublicCall.LowerShown {before after : p.State} (call : PublicCall p before after)
    (seen : List (PublicObservation p)) : Prop :=
  match call with
  | .poll .. | .pollEgress .. | .pollIngressSingle .. | .pollMaintenance .. =>
    ∃ prior, PublicPollQuiet before after seen prior call.Tells
  | .setIpAddrs _ answer next _ _ =>
    (∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)) ∧
      (∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e) ∧
      (answer = false → PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []) ∧
      (answer = true →
        (InterfaceHolds before.ifaceState next.cx.addressing ∧
          PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []) ∨
        (¬ InterfaceHolds before.ifaceState next.cx.addressing ∧
          ∃ keep4 keep6, PublicObservation.ipSteps seen =
            (commitEvents before.ifaceState.stack next.stack keep4 keep6).map .evolved))
  | .setAnyIp on _ _ _ => PublicObservation.linkSteps seen = [] ∧
      PublicObservation.ipSteps seen = [.evolved (.setting (.anyIp on (anyIpReadingOf before.ifaceState.stack)))]
  | .joinGroup4 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.join4 group) before.ifaceState.stack next.stack answer)))]
  | .joinGroup6 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.join6 group) before.ifaceState.stack next.stack answer)))]
  | .leaveGroup4 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.leave4 group) before.ifaceState.stack next.stack answer)))]
  | .leaveGroup6 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.leave6 group) before.ifaceState.stack next.stack answer)))]
  | .setReassemblyTimeout timeout answer _ _ => PublicObservation.linkSteps seen = [] ∧
      PublicObservation.ipSteps seen = [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
  | .setHardwareAddr address answer _ _ => PublicObservation.ipSteps seen = [] ∧
      (PublicObservation.linkSteps seen = [] ∨
        ∃ (station : Std.Array U8 6#usize) (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false),
          address = some station ∧ answer = true ∧
          PublicObservation.linkSteps seen = [setAddressEv station (station_individual valid)])
  | .learnNeighbour4 address link next _ _ => PublicObservation.ipSteps seen = [] ∧
      LearnShownWithForget before.ifaceState.stack.link.medium before.ifaceState.stack next.stack address link
        (PublicObservation.linkSteps seen)
  | _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []

/-- The event of a setter of the station address holds the octets given, and the address is the one
Link's rules read of them. -/
theorem setAddressEv_reads (station : Std.Array U8 6#usize)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false) :
    ∃ address, setAddressEv station (station_individual valid) = .directSetAddress address ∧
      address.hw = station.val.map _root_.Link.ofWire ∧ address.mac = _root_.Link.Calls.linkMacOrDefault station :=
  ⟨_, rfl, macOf_toList station,
    (_root_.Link.Calls.linkMacOrDefault_eq_of_individual station (station_individual valid)).symm⟩

/-- **The step the native code of a call made** shows what the law of the call says of Link's log and of
IP's. -/
theorem PublicCall.Saw.lowerShown {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) : call.LowerShown seen := by
  have set (noPoll : call.isPoll = false) (tcp : ∀ calls, ¬ call.TcpCallsOf calls)
      (udp : ∀ record, ¬ call.UdpCallsOf m record) (made : ¬ call.UdpMadeOf m next seen) :
      (seen = [] ∧ ∀ next shown, ¬ call.SettingOf m next shown) ∨ call.SettingOf m next seen := by
    rcases saw.cases noPoll with ⟨_, none_, _, _, no⟩ | ⟨calls, _, named, _⟩ | ⟨record, named, _⟩ | set | sent
    · exact .inl ⟨none_, no⟩
    · exact (tcp calls named).elim
    · exact (udp record named).elim
    · exact .inr set
    · exact (made sent).elim
  cases call with
  | poll _ _ _ _ | pollEgress _ _ _ _ | pollIngressSingle _ _ _ _ | pollMaintenance _ _ _ _ =>
    exact ⟨_, (saw.of_poll rfl).1⟩
  | setIpAddrs _ _ _ _ ran =>
    have gives := (StackEffect.set_ip_addrs_ran ran).1
    obtain ⟨_, _, gave, links, ips⟩ := (saw.of_setting rfl).addresses
    rw [PublicCall.LowerShown, links, ips]
    rcases gave with ⟨_, rfl, _, rfl⟩ |
      ⟨_, _, _, _, _, _, listed, split, _, routed, ⟨holds, rfl, _, rfl⟩ | ⟨other, link, ip, adds, _, rfl⟩⟩
    · exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), (fun _ => ⟨rfl, rfl⟩), (fun no => nomatch no)⟩
    · rw [← (set_ip_addrs_shown gives listed split routed).1] at holds
      exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), (fun no => nomatch no), fun _ => .inl ⟨holds, rfl, rfl⟩⟩
    · obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) link ip
      rw [linkRead, ipRead]
      exact ⟨adds.noIpSetting, adds.linkQuiet, (by rintro rfl; exact adds),
        by rintro rfl; rw [(set_ip_addrs_shown gives listed split routed).1]; exact .inr ⟨other, adds.1⟩⟩
  | learnNeighbour4 _ _ _ _ _ =>
    obtain ⟨events, shown, _, rfl⟩ := saw.of_setting rfl
    have reads := configurationSeen_reads (p := p) events []
    simp only [configurationSeen, List.map_nil, List.append_nil] at reads
    exact ⟨reads.2.1, by rw [reads.1]; exact shown⟩
  | syncSockets _ _ =>
    rcases saw.of_setting rfl with ⟨_, _, rfl⟩ | ⟨_, _, link, ip, _⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨link, ip⟩
  | setAnyIp =>
    obtain ⟨_, _, _, ⟨-, rfl⟩, told, rfl⟩ := saw.of_setting rfl
    obtain ⟨-, link, ip⟩ := told.quiet
    obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) [] _
    exact ⟨by rw [PublicObservation.linkSteps_append, linkRead, link]; rfl,
      by rw [PublicObservation.ipSteps_append, ipRead, ip]; rfl⟩
  | joinGroup4 _ _ _ _ | joinGroup6 _ _ _ _ | leaveGroup4 _ _ _ _ | leaveGroup6 _ _ _ _ =>
    rcases set rfl (fun _ => id) (fun _ => id) id with ⟨_, no⟩ | named
    · exact (no _ _ (And.intro rfl rfl)).elim
    · obtain ⟨_, rfl⟩ := named
      exact ⟨(configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | setReassemblyTimeout _ _ _ _ =>
    rcases set rfl (fun _ => id) (fun _ => id) id with ⟨_, no⟩ | named
    · exact (no _ _ (And.intro rfl rfl)).elim
    · obtain ⟨_, rfl⟩ := named
      exact ⟨by simp [lowerSeen, PublicObservation.linkSteps, List.filterMap_map],
        by simp [lowerSeen, PublicObservation.ipSteps, List.filterMap_map]⟩
  | setHardwareAddr _ _ _ _ =>
    rcases set rfl (fun _ => id) (fun _ => id) id with ⟨rfl, _⟩ | named
    · exact ⟨rfl, .inl rfl⟩
    · rcases named with ⟨station, valid, given, _, yes, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨rfl, .inr ⟨station, valid, given, yes, rfl⟩⟩
      · exact ⟨rfl, .inl rfl⟩
  | _ => exact saw.no_lower trivial

#print axioms PublicCall.Saw.lowerShown

end StackGlue.Poll
