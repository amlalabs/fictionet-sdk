import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceStepQuietCalls
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicContextKept
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # What each public call logs at Link and at IP, in one statement

`PublicCall.LowerShown` is what each public call adds to Link's log and to IP's log: what the law of the three
polls and of `applyRoutes` says (`PublicPollQuiet`), of `setIpAddrs`, of each of the nine calls that set one thing, and that every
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
  | .poll .. | .pollEgress .. | .pollIngressSingle .. | .applyRoutes .. =>
    ∃ prior, PublicPollQuiet before after seen prior call.Tells
  | .setIpAddrs cidrs answer _ _ _ =>
    (∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)) ∧
      (∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e) ∧
      (answer = false → PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []) ∧
      (answer = true → ∃ (given : p.Iface) (heard : List IpLayerTop.IpNativeRoutedEv),
        iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, given) ∧
            (∀ e ∈ heard, IpEvSetsNothing e) ∧
        ((InterfaceHolds before.ifaceState given.cx.addressing ∧ PublicObservation.ipSteps seen = heard) ∨
          (¬ InterfaceHolds before.ifaceState given.cx.addressing ∧ ∃ keep4 keep6, PublicObservation.ipSteps seen =
            (commitEvents before.ifaceState.stack given.stack keep4 keep6).map .evolved ++ heard)))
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

/-- A list that is refused logs nothing at Link and at IP. -/
private theorem AddressesGiven.refused_lower {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs false given m mid taking) :
    PublicObservation.linkSteps taking = [] ∧ PublicObservation.ipSteps taking = [] := by
  rcases gave with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, no, _⟩ | ⟨_, link, ip, ⟨rfl, rfl⟩, _, rfl⟩⟩
  · exact ⟨rfl, rfl⟩
  · cases no
  · exact ⟨rfl, rfl⟩

private theorem AddressesGiven.linkQuiet {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs answer given m mid taking) :
    ∀ e ∈ PublicObservation.linkSteps taking, LinkEvQuiet e := by
  rcases gave with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, rfl⟩ | ⟨_, link, ip, adds, _, rfl⟩⟩
  · exact nofun
  · exact nofun
  · rw [(configurationSeen_reads (p := p) link ip).1]; exact adds.linkQuiet

/-- A list that is taken logs `commitEvents` at IP, and nothing when the interface holds its addressing. -/
theorem AddressesGiven.ipShown {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs true given m mid taking)
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before cidrs = ok (true, given)) :
    (InterfaceHolds before given.cx.addressing ∧ PublicObservation.ipSteps taking = []) ∨
      (¬ InterfaceHolds before given.cx.addressing ∧ ∃ keep4 keep6,
        PublicObservation.ipSteps taking = (commitEvents before.stack given.stack keep4 keep6).map .evolved) := by
  rcases gave with ⟨_, no, _⟩ |
    ⟨_, _, _, _, _, _, listed, split, _, routed, ⟨holds, _, _, rfl⟩ | ⟨other, link, ip, adds, _, rfl⟩⟩
  · cases no
  · rw [(set_ip_addrs_shown gives listed split routed).1]; exact .inl ⟨holds, rfl⟩
  · rw [(set_ip_addrs_shown gives listed split routed).1, (configurationSeen_reads (p := p) link ip).2.1]
    exact .inr ⟨other, adds.1⟩

/-- The sockets hear of the configuration after it. -/
private theorem PublicPollQuiet.then_told {before : p.State} {next : p.Iface} {told : p.Sockets} {m a : PublicModel p}
    {given heard : List (PublicObservation p)} {prior : List PublicUdpSend}
    (quiet : PublicPollQuiet before (before.withIface next) given prior)
    (still : SettingQuiet m a heard ∧ PublicObservation.linkSteps heard = [] ∧ PublicObservation.ipSteps heard = []) :
    PublicPollQuiet before ((before.withIface next).withSockets told) (given ++ heard) prior True := by
  obtain ⟨silent, link, ip⟩ := still
  have link : PublicObservation.linkSteps (given ++ heard) = PublicObservation.linkSteps given := by
    rw [PublicObservation.linkSteps_append, link, List.append_nil]
  have ip : PublicObservation.ipSteps (given ++ heard) = PublicObservation.ipSteps given := by
    rw [PublicObservation.ipSteps_append, ip, List.append_nil]
  have tcps : PublicObservation.tcps (given ++ heard) = PublicObservation.tcps given := by
    rw [PublicObservation.tcps, List.filterMap_append]
    exact (congrArg (_ ++ ·) silent.tcps).trans (List.append_nil _)
  obtain ⟨_, crossed⟩ := quiet.udpCrossed
  exact {
    changed := quiet.changed
    addressing := quiet.addressing
    noIpSetting := ip ▸ quiet.noIpSetting
    linkNormal := link ▸ quiet.linkNormal
    commitOfRoutes := ip ▸ quiet.commitOfRoutes
    noUserCall := tcps ▸ quiet.noUserCall
    noSend := by rw [PublicObservation.udps_append, PublicUdpLog.sends_append, quiet.noSend, silent.udpSilent.sends]; rfl
    udpCrossed := ⟨_, by rw [PublicObservation.udps_append]; exact crossed.append (silent.udpSilent.crossed _)⟩
    noUdpCall := by
      rw [PublicObservation.udps_append, PublicUdpLog.model_append, silent.udpSilent.model, List.append_nil]
      exact quiet.noUdpCall
    heard := fun _ => trivial }

/-- **The step the native code of a call made** shows what the law of the call says of Link's log and of
IP's. -/
theorem PublicCall.Saw.lowerShown {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) : call.LowerShown seen := by
  have set (still : call.handsUp = false) (tcp : ∀ calls, ¬ call.TcpCallsOf calls)
      (udp : ∀ record, ¬ call.UdpCallsOf m record) (made : ¬ call.UdpMadeOf m next seen) :
      (seen = [] ∧ ∀ next shown, ¬ call.SettingOf m next shown) ∨ call.SettingOf m next seen := by
    rcases saw.cases still with ⟨_, none_, _, _, no⟩ | ⟨calls, _, named, _⟩ | ⟨record, named, _⟩ | set | sent
    · exact .inl ⟨none_, no⟩
    · exact (tcp calls named).elim
    · exact (udp record named).elim
    · exact .inr set
    · exact (made sent).elim
  cases call with
  | poll _ _ _ _ | pollEgress _ _ _ _ | pollIngressSingle _ _ _ _ =>
    exact ⟨_, (saw.of_poll rfl).1⟩
  | setIpAddrs _ answer _ _ _ =>
    obtain ⟨given, _, taking, telling, gives, gave, rfl, told⟩ := saw.addresses
    rw [PublicCall.LowerShown, PublicObservation.ipSteps_append, PublicObservation.linkSteps_append]
    rcases told with ⟨rfl, -, -, -, rfl⟩ | ⟨rfl, told⟩
    · obtain ⟨link, ip⟩ := gave.refused_lower
      rw [link, ip]
      exact ⟨(fun _ no => nomatch no), (fun _ no => nomatch no), (fun _ => ⟨rfl, rfl⟩), (fun no => nomatch no)⟩
    · have gaveIp := gave.ipShown gives
      have quiet : ∀ e ∈ PublicObservation.ipSteps telling, IpEvSetsNothing e := fun e here =>
        ⟨told.kept.noIpSetting e here, fun ch is => nomatch (give_ip_addrs_applies gives).symm.trans
          (told.kept.commitOfRoutes ch (is ▸ here)).1⟩
      refine ⟨fun e here => ?_, fun e here => ?_, nofun, fun _ => ⟨given, PublicObservation.ipSteps telling, gives, quiet, ?_⟩⟩
      · rcases List.mem_append.mp here with here | here
        · rcases gaveIp with ⟨_, none_⟩ | ⟨_, _, _, one⟩
          · rw [none_] at here; cases here
          · rw [one] at here; rintro ev rfl; simp [commitEvents] at here
        · exact (quiet e here).1
      · exact (List.mem_append.mp here).elim (gave.linkQuiet e) fun here => (told.kept.linkNormal e here).quiet
      · exact gaveIp.imp (fun ⟨holds, none_⟩ => ⟨holds, by rw [none_]; rfl⟩) fun ⟨other, _, _, one⟩ =>
          ⟨other, _, _, by rw [one]⟩
  | learnNeighbour4 _ _ _ _ _ =>
    obtain ⟨events, shown, _, rfl⟩ := saw.of_setting rfl rfl
    have reads := configurationSeen_reads (p := p) events []
    simp only [configurationSeen, List.map_nil, List.append_nil] at reads
    exact ⟨reads.2.1, by rw [reads.1]; exact shown⟩
  | applyRoutes =>
    obtain ⟨_, _, _, ⟨_, _, -, -, -, quiet⟩, told, rfl⟩ := saw.of_setting rfl rfl
    exact ⟨_, quiet.then_told told.quiet⟩
  | setAnyIp =>
    obtain ⟨_, _, _, ⟨-, rfl⟩, told, rfl⟩ := saw.of_setting rfl rfl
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

/-- A commit in the step of a list of addresses is that of the configuration that takes the list. -/
theorem PublicCall.commit_given {before : p.State} {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    {next : p.Iface} {told : p.Sockets}
    {ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)}
    {seen : List (PublicObservation p)}
    (shown : (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next told ran).LowerShown seen)
    {change : IpLayerTop.IpCommit} (here : .evolved (.commit change) ∈ PublicObservation.ipSteps seen) :
    ∃ given, iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, given) ∧ next.cx = given.cx ∧
      ¬ InterfaceHolds before.ifaceState given.cx.addressing ∧
        change = commitOf (clocked before.ifaceState.stack) given.stack := by
  obtain ⟨-, -, refused, taken⟩ := shown
  cases answer with
  | false => rw [(refused rfl).2] at here; cases here
  | true =>
    obtain ⟨_, _, gives, quiet, ip⟩ := taken rfl
    obtain ⟨_, gives', context⟩ := set_ip_addrs_context ran
    cases Library.ok_inj (gives.symm.trans gives')
    rcases ip with ⟨-, ip⟩ | ⟨other, _, _, ip⟩ <;> rw [ip] at here
    · exact ((quiet _ here).2 _ rfl).elim
    · have here := (List.mem_append.mp here).resolve_right fun here => (quiet _ here).2 _ rfl
      exact ⟨_, gives, context, other, by simpa [commitEvents] using here⟩

#print axioms PublicCall.Saw.lowerShown
#print axioms PublicCall.commit_given

end StackGlue.Poll
