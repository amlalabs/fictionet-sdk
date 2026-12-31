import LinkLayer.Top.Address6
import LinkLayer.Top.AssignedKept
import StackProofs.Top.Accept.AddressingShown
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollConfigureGivenLog
import StackProofs.Top.Glue.PollLinkUncalled
import StackProofs.Top.Glue.PollNetTraceStepLowerShown
import StackProofs.Top.Glue.PollReachedTables
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # Link's addresses change on record only in the call that sets the interface's

`link4_asked`, `link6_asked` and `broadcasts_asked` are `link4`, `link6` and `broadcasts` of `SettingsAsked`. A poll sets
nothing at Link (`PublicPollQuiet.linkNormal`), so an address event is one of the configuration of an accepted
`set_ip_addrs` (`address_event_asked`), which asks for what the interface shows after it.

`link6_asked` takes as an argument that the IPv6 addresses Link's rules hold are among those of the native table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm LinkLayerState StackAccept StackGlue.Poll

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {step : Step} {g : Program}

/-- The event gives or takes addresses of the interface. -/
def SetsAddress : LinkEvent → Prop
  | .address4 _ | .address6 .. | .broadcasts _ => True
  | _ => False

/-- No event of Link's own asks for an IPv6 address. -/
theorem request6_of_normal (there : PublicReached p after next) (follows : m.Follows seen next) {e : LinkConfigEv}
    (here : e ∈ PublicObservation.linkSteps seen) (normal : LinkEvNormal e) : e.request6 = none := by
  obtain ⟨own, rfl⟩ := normal
  have plain := there.link_own_sets_nothing (own := own) (follows.linkLog ▸ List.mem_append_right _ here)
  cases own <;> first | rfl | exact (plain (by simp)).elim

/-- What Link logs when a list is taken is of the configuration that takes it. -/
theorem _root_.StackGlue.Poll.AddressesGiven.adds {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {m mid : PublicModel p} {taking : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs true given m mid taking)
    (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before cidrs = ok (true, given)) {e : LinkConfigEv}
    (here : e ∈ PublicObservation.linkSteps taking) : ∃ time ip,
      ConfigurationAdds m.base.linkCfg m.linkLog time before.stack given.stack given.cx.asked true
        (PublicObservation.linkSteps taking) ip ∧
      FitsTables before.stack.link given.cx.asked := by
  rcases gave with ⟨-, -, -, rfl⟩ |
    ⟨_, _, _, _, _, _, listed, split, fits, routed, ⟨-, -, -, rfl⟩ | ⟨-, link, ip, adds, -, rfl⟩⟩
  · cases here
  · cases here
  rw [(configurationSeen_reads link ip).1, (set_ip_addrs_shown gives listed split routed).1]
  exact ⟨_, ip, adds, ⟨fits.1, fits.2.1, fits.2.2⟩⟩

/-- An address event is logged by the configuration of an accepted `set_ip_addrs`, as a direct call of the stack. -/
theorem address_event_given (there : PublicReached p after next) (follows : m.Follows seen next)
    (saw : call.Saw m next seen) {e : LinkConfigEv} (here : e ∈ PublicObservation.linkSteps seen)
    (sets : SetsAddress (linkEventOf e)) :
    (∃ asked, shownBy call = .addresses asked true) ∧ ¬ LinkEvNormal e ∧
      ∃ time given link ip, e ∈ link ∧ ConfigurationAdds m.base.linkCfg m.linkLog time before.ifaceState.stack given
        after.ifaceState.cx.asked true link ip ∧
      FitsTables before.ifaceState.stack.link after.ifaceState.cx.asked := by
  have direct : ¬ LinkEvNormal e := by
    rintro ⟨own, rfl⟩
    have plain := there.link_own_sets_nothing (own := own) (follows.linkLog ▸ List.mem_append_right _ here)
    cases own <;> first | exact sets | exact plain (by simp)
  have low := saw.lowerShown
  cases call <;> simp only [PublicCall.LowerShown] at low
  case poll | pollEgress | pollIngressSingle | applyRoutes =>
    obtain ⟨_, low⟩ := low
    exact (direct (low.linkNormal e here)).elim
  case setHardwareAddr =>
    obtain ⟨-, none_ | ⟨station, valid, -, -, link⟩⟩ := low
    · rw [none_] at here; cases here
    · rw [link] at here
      obtain rfl := List.mem_singleton.mp here
      exact sets.elim
  case learnNeighbour4 =>
    obtain ⟨-, shown⟩ := low
    rcases shown.event here with ⟨ev, rfl⟩ | rfl
    · exact (direct ⟨ev, rfl⟩).elim
    · exact sets.elim
  case setIpAddrs cidrs answer next _ ran =>
    cases answer with
    | false => rw [(low.2.2.1 rfl).1] at here; cases here
    | true =>
      obtain ⟨_, _, _, _, gives, gave, rfl, ⟨no, -⟩ | ⟨-, told⟩⟩ := saw.addresses
      · cases no
      obtain ⟨_, gives', context⟩ := set_ip_addrs_context ran
      cases Library.ok_inj (gives.symm.trans gives')
      rw [PublicObservation.linkSteps_append] at here
      have logged := (List.mem_append.mp here).resolve_right fun here => direct (told.kept.linkNormal e here)
      obtain ⟨time, ip, adds⟩ := gave.adds gives logged
      rw [← context] at adds
      exact ⟨⟨_, rfl⟩, direct, time, _, _, ip, logged, adds⟩
  all_goals
    rw [low.1] at here
    cases here

private theorem address_event_asked (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) (shown : StepOf call step) {event : LinkEvent}
    (is : event ∈ (recordsSeen seen items).linkLog) (sets : SetsAddress event) :
    (∃ asked, step.call = .addresses asked true) ∧ ∃ e time given link ip, event = linkEventOf e ∧ ¬ LinkEvNormal e ∧ e ∈ link ∧
      ConfigurationAdds m.base.linkCfg m.linkLog time before.ifaceState.stack given step.addressing true link ip ∧
      FitsTables before.ifaceState.stack.link step.addressing := by
  obtain ⟨e, here, rfl⟩ := List.mem_map.mp is
  rw [shown.addressing_eq, shown.said]
  obtain ⟨accepted, direct, time, given, link, ip, adds⟩ := address_event_given there follows saw here sets
  exact ⟨accepted, e, time, given, link, ip, rfl, direct, adds⟩

/-- **`link4` for one public call.** -/
theorem link4_asked (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) (shown : StepOf call step) :
    ∀ asked, .address4 asked ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      ∀ a, asked = .install a → a ∈ shown4 step.addressing := by
  intro asked here
  obtain ⟨accepted, e, _, _, _, _, is, direct, logged, adds, -⟩ := address_event_asked there follows saw shown here trivial
  refine ⟨.inl accepted, ?_⟩
  rintro a rfl
  cases e with
  | normal own => exact (direct ⟨own, rfl⟩).elim
  | directAddress4 =>
    cases is
    obtain ⟨cidr, asks, rfl⟩ := adds.installs4 reached.lower.tablesReady.rows logged
    simp only [shown4, heldBy, Bool.false_eq_true, ↓reduceIte, List.map_map]
    exact List.mem_map.mpr ⟨cidr, asks, four_octets _⟩
  | _ => cases is

/-- The broadcasts of the networks asked for are the ones the text names. -/
theorem broadcasts4_eq (addressing : iface.Addressing) :
    broadcasts4 addressing = (directedOf (requested4 addressing)).map fun b => FictionetSpec.Ip.natBytes 4 b.toNat := by
  simp only [broadcasts4, heldBy, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map, directedOf, requested4]
  refine List.map_congr_left fun cidr mem => ?_
  have short : cidr.«prefix».val < 31 := by simpa using (List.mem_filter.mp mem).2
  exact congrArg _ ((broadcastOf4_iff cidr _).mpr ⟨short, rfl⟩).2.symm

/-- **`broadcasts` for one public call.** -/
theorem broadcasts_asked (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) (shown : StepOf call step) :
    ∀ all, .broadcasts all ∈ (recordsSeen seen items).linkLog →
      Resets g step.call ∧ ∀ a, a ∈ all ↔ a ∈ broadcasts4 step.addressing := by
  intro all here
  obtain ⟨accepted, e, _, _, _, _, is, direct, logged, adds, fits⟩ :=
    address_event_asked there follows saw shown here trivial
  refine ⟨.inl accepted, fun a => ?_⟩
  cases e with
  | normal own => exact (direct ⟨own, rfl⟩).elim
  | directSetIpv4Broadcasts =>
    cases is
    obtain ⟨-, set, rfl, asks⟩ := adds.broadcasts reached.lower.tablesReady fits logged
    rw [broadcasts4_eq, ← asks, List.map_map, List.map_congr_left fun x _ => (four_octets x).symm]
    exact .rfl
  | _ => cases is

/-- The addresses shown by the program use the same octets as Link. -/
theorem shown6_octets (addressing : iface.Addressing) :
    shown6 addressing = ((requested6 addressing).map (·.address)).map bytes16 := by
  simp only [shown6, heldBy, ↓reduceIte, List.map_map, requested6]
  exact List.map_congr_left fun cidr _ => sixteen_octets cidr.address

/-- **`link6` for one public call**, from what the rules' table holds of the native one. -/
theorem link6_asked {s : Settings} {r : Records} (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) (shown : StepOf call step)
    (native : LinkNow s r fun q => ∀ own ∈ q.state.nd.own,
      ∃ a ∈ heldAddrs6 before.ifaceState.stack.link, own.address.toList = bytes16 a) :
    ∀ t asked own reports, .address6 t asked own reports ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      (match asked with
        | .install a anycast preferred valid => anycast = false ∧ preferred = none ∧ valid = none ∧ a ∈ shown6 step.addressing ∧
            LinkNow s r fun q => ∀ own ∈ q.state.nd.own, own.address.toList ≠ a
        | .withdraw a => a ∉ shown6 step.addressing) := by
  intro t asked own reports here
  obtain ⟨accepted, e, _, _, _, _, is, direct, logged, adds, -⟩ := address_event_asked there follows saw shown here trivial
  refine ⟨.inl accepted, ?_⟩
  rw [shown6_octets]
  cases e with
  | normal own => exact (direct ⟨own, rfl⟩).elim
  | directRequest6 =>
    cases is
    obtain ⟨address, ⟨rfl, asks, absent⟩ | ⟨rfl, left, -⟩⟩ := adds.requests6 reached.lower.called logged
    · obtain ⟨q, runs, holds⟩ := native
      refine ⟨rfl, rfl, rfl, List.mem_map_of_mem asks, q, runs, fun own mem same => ?_⟩
      obtain ⟨held, inside, is⟩ := holds own mem
      exact absent (LinkAddress6.octets_inj (is.symm.trans same) ▸ inside)
    · rintro held
      obtain ⟨other, asks, same⟩ := List.mem_map.mp held
      exact left (LinkAddress6.octets_inj same ▸ asks)
  | _ => cases is

end StackAcceptJoin
