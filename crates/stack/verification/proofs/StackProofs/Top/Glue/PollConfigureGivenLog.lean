import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfigureGiven
import StackProofs.Top.Glue.PollPublicPollJoinRoutesExact

/-! # The addresses and broadcasts a configuration logs for Link

An install names an address asked for, an IPv6 withdrawal one left out, and a broadcast setting the broadcasts of the
networks asked for. A configuration with the addresses Link was given makes no call, so it sets nothing
(`ConfigurationAdds.only_time`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop LinkLayerForm LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {cfg : _root_.Link.Calls.Config} {prior : List LinkConfigEv}
  {time : Nat} {before after : stackOn! lm R MB} {requested : iface.Addressing} {accepted : Bool}
  {link : List LinkConfigEv} {ip : List IpNativeRoutedEv}

/-- Every event of a configuration passes time or is what one of its calls logs. -/
theorem ConfigurationLogged.of_call {calls : List ConfigureLinkCall} {event : LinkConfigEv}
    (logged : ConfigurationLogged cfg prior time before calls link) (here : event ∈ link) :
    (∃ own, event = .normal own) ∨ ∃ call ∈ calls, call.Logs before.link.broadcasts_capacity.val time event :=
  logged.each (P := fun event => (∃ own, event = .normal own) ∨ ∃ call ∈ calls, call.Logs _ time event)
    (fun own _ e here => .inl (linkEvNormal_map_normal own e here))
    (fun _ _ => .inl ⟨_, rfl⟩) (fun _ _ => .inl ⟨_, rfl⟩) (fun mem logs => .inr ⟨_, mem, logs⟩) event here

/-- **A broadcast setting** names the broadcasts of the networks asked for, and Link held others. -/
theorem ConfigurationAdds.broadcasts (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (ready : TablesReady before) (fits : FitsTables before.link requested) {all : List _root_.Link.Bytes}
    (here : .directSetIpv4Broadcasts all ∈ link) :
    ¬ LinkGiven before.link requested ∧
      ∃ set : List U32, all = set.map bytes4 ∧ set.map (·.bv) = directedOf (requested4 requested) := by
  cases accepted with
  | false => obtain ⟨rfl, -⟩ := adds; cases here
  | true =>
    obtain ⟨-, _, ⟨stages, _, _, _, _, -, -, rfl⟩, logged⟩ := adds
    obtain ⟨_, no⟩ | ⟨call, mem, logs⟩ := logged.of_call here
    · cases no
    cases call with
    | address4 => cases logs
    | request => obtain ⟨_, _, no⟩ := logs; cases no
    | broadcasts addresses =>
      obtain ⟨sets, rfl⟩ : stages.sameBroadcasts = false ∧ addresses = stages.broadcastSlice := by
        simpa [NativeStackConfigureStages.linkCallList] using mem
      refine ⟨fun given => stages.broadcasts_new ready.clocked fits sets given.broadcasts, _,
        LinkConfigEv.directSetIpv4Broadcasts.inj logs, ?_⟩
      rw [List.take_of_length_le (stages.broadcasts_fit.trans (Nat.le_min.mpr ⟨ready.places, Nat.le_refl 4⟩))]
      exact stages.broadcasts_asked ready.clocked fits

/-- **An IPv6 request** installs an address asked for that Link did not hold, or withdraws one it held that is left
out. -/
theorem ConfigurationAdds.requests6 (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (called : LinkLayerTop.LinkCalled .DEFAULT False before.link) {t : Nat} {request : StackBoundary.AddressRequest}
    {own : List _root_.Link.Nd.Host.OwnAddress} {reports : List StackBoundary.AddressReport}
    (here : .directRequest6 t request own reports ∈ link) :
    ∃ address, request = readAddressRequest (.Install address false none none) ∧
        address ∈ (requested6 requested).map Cidr6.address ∧ address ∉ heldAddrs6 before.link ∨
      request = readAddressRequest (.Withdraw address) ∧
        address ∉ (requested6 requested).map Cidr6.address ∧ address ∈ heldAddrs6 before.link := by
  cases accepted with
  | false => obtain ⟨rfl, -⟩ := adds; cases here
  | true =>
    obtain ⟨-, _, ⟨stages, _, _, gone, added, -, calls, rfl⟩, logged⟩ := adds
    obtain ⟨_, no⟩ | ⟨call, mem, logs⟩ := logged.of_call here
    · cases no
    cases call with
    | address4 => cases logs
    | broadcasts => cases logs
    | request asked =>
      obtain ⟨_, _, same⟩ := logs
      obtain ⟨-, rfl, -, -⟩ := LinkConfigEv.directRequest6.inj same
      obtain ⟨-, rfl, new⟩ := calls.returned_rows called.own_len called.own_distinct
      rw [stages.asked6_eq] at new mem
      simp only [NativeStackConfigureStages.linkCallList, List.mem_append] at mem
      rcases mem with (((mem | mem) | mem) | mem) | mem
      · simp at mem
      · simp at mem
      · split at mem <;> simp at mem
      · obtain ⟨_, gone, made⟩ := List.mem_map.mp mem
        obtain rfl := ConfigureLinkCall.request.inj made
        obtain ⟨row, kept, rfl⟩ := List.mem_map.mp gone
        obtain ⟨held, left⟩ := List.mem_filter.mp kept
        exact ⟨_, .inr ⟨rfl, of_decide_eq_true left, List.mem_map_of_mem held⟩⟩
      · obtain ⟨address, asks, made⟩ := List.mem_map.mp mem
        obtain rfl := ConfigureLinkCall.request.inj made
        exact ⟨address, .inl ⟨rfl, new address asks⟩⟩

/-- **An IPv4 install** names an address asked for. -/
theorem ConfigurationAdds.installs4 (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (rows : before.link.addresses_len.val ≤ 4) {address : _root_.Link.Bytes} (here : .directAddress4 (.install address) ∈ link) :
    ∃ cidr ∈ requested4 requested, address = bytes4 cidr.address := by
  cases accepted with
  | false => obtain ⟨rfl, -⟩ := adds; cases here
  | true =>
    obtain ⟨-, _, ⟨stages, _, _, _, _, calls, -, rfl⟩, logged⟩ := adds
    obtain ⟨_, no⟩ | ⟨call, mem, logs⟩ := logged.of_call here
    · cases no
    cases call with
    | broadcasts => cases logs
    | request => obtain ⟨_, _, no⟩ := logs; cases no
    | address4 request =>
      cases request with
      | Withdraw => cases logs
      | Install asked =>
        obtain rfl := StackBoundary.Address4Request.install.inj (LinkConfigEv.directAddress4.inj logs)
        have asked : asked ∈ installs4 requested.v4 stages.len4 0#usize := by
          simp only [NativeStackConfigureStages.linkCallList, calls.added rows, List.mem_append] at mem
          rcases mem with (((mem | mem) | mem) | mem) | mem
          · simp at mem
          · obtain ⟨_, added, same⟩ := List.mem_map.mp mem
            cases same
            exact List.mem_of_mem_filter added
          · split at mem <;> simp at mem
          · simp at mem
          · simp at mem
        rw [stages.installs4_eq] at asked
        obtain ⟨cidr, there, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp asked)
        exact ⟨cidr, there, rfl⟩

/-- **A configuration with the addresses Link was given** makes no call on it. -/
theorem ConfigureLinkCallsOf.none_given {calls : List ConfigureLinkCall}
    (made : ConfigureLinkCallsOf before after requested.v4 requested.n4 requested.v6 requested.n6 requested.routing calls)
    (ready : TablesReady before) (fits : FitsTables before.link requested) (given : LinkGiven before.link requested) :
    calls = [] := by
  obtain ⟨stages, _, _, _, _, calls4, calls6, rfl⟩ := made
  obtain ⟨rfl, rfl⟩ := calls4.none_same ready.rows (given.addrs4.trans stages.installs4_eq.symm)
  obtain ⟨rfl, rfl⟩ := calls6.none_same ready.called.own_len ready.called.own_distinct (by
    rw [stages.asked6_eq]; exact given.addrs6)
  have same : stages.sameBroadcasts = true := by
    by_contra other
    exact stages.broadcasts_new ready.clocked fits (Bool.eq_false_iff.mpr other) given.broadcasts
  simp [NativeStackConfigureStages.linkCallList, same]

/-- So it sets nothing there: Link's clock moved, and no more. -/
theorem ConfigurationAdds.only_time (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (ready : TablesReady before) (fits : FitsTables before.link requested)
    (given : LinkGiven before.link requested) :
    ∃ own, LinkLayerState.OnlyTime time own ∧ link = own.map .normal := by
  cases accepted with
  | false => obtain ⟨rfl, -⟩ := adds; exact ⟨[], List.forall_mem_nil _, rfl⟩
  | true =>
    obtain ⟨-, _, made, own, _, just, rfl, logs, _⟩ := adds
    obtain rfl := made.none_given ready fits given
    cases logs
    exact ⟨own, just, List.append_nil _⟩

#print axioms ConfigurationAdds.broadcasts
#print axioms ConfigurationAdds.requests6
#print axioms ConfigurationAdds.installs4
#print axioms ConfigureLinkCallsOf.none_given
#print axioms ConfigurationAdds.only_time

end StackGlue.Poll
