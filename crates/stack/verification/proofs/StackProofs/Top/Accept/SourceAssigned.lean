import LinkLayer.Top.AssignedIpv6
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.IpHeldStep
import StackProofs.Top.Glue.HopWaits

/-! # Link has the address that IP asks from in a poll

IP asks Link for an IPv6 hop from an address that Link told it is assigned (`request_from_marked`). Link has it assigned
still at the end of the poll, so it has IPv6 on (`CallRan.source_assigned`). On bare IP every address of the interface is
assigned at once. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm StackAcceptJoin StackGlue.Poll
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step}

theorem CallRan.source_assigned (c : CallRan o s n call m next seen entries calls items g r step)
    (same : after.ifaceState.cx.asked = before.ifaceState.cx.asked)
    (quiet : ∀ e ∈ PublicObservation.linkSteps seen, e.request6 = none)
    {past later : List IpNativeRoutedEv} (split : PublicObservation.ipSteps seen = past ++ later) {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix (m.ipLog ++ past) st) {a : U128}
    (marked : Marked st.q.six (natBytes 16 a.val)) :
    LinkNow s (r.and (recordsSeen seen items)) fun q =>
      (∃ a, q.state.nd.assigned a = true) ∧ q.state.nd.ipv6Disabled = false := by
  have reached := c.stood.with_.reached
  have follows := c.ordered.valid.follows
  refine c.there.linkNow c.holds c.starts c.records
    (P := fun q => (∃ a, q.nd.assigned a = true) ∧ q.nd.ipv6Disabled = false) ?_ fun _ _ => id
  cases medium : next.base.medium with
  | Ethernet =>
    have ethernet := (congrArg (·.medium) follows.base).symm.trans medium
    have assigned := (c.stood.assigned ethernet).carried reached c.there follows ethernet split runs marked
      fun e here asked is => absurd ((quiet e here).symm.trans is) nofun
    obtain ⟨cs, runs, _, reads⟩ := c.there.link_reads (c.there.lower.medium.trans medium)
    have assigned := (reads.assigned6 a).mpr assigned
    refine ⟨cs, runs, ⟨_, assigned⟩, ?_⟩
    obtain ⟨_, -, held⟩ := c.there.link_log_held
    by_cases six : 1280 ≤ next.base.mtu.val <;>
      simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at held
    · exact ipv6_on_of_assigned (.inl (.of_linkConfigRel held.1)) runs assigned
    · exact ipv6_on_of_assigned (.inr (.of_configRel held.1)) runs assigned
  | Ip =>
    obtain ⟨_, -, held⟩ := c.there.link_log_held
    simp only [medium, configuredLinkLogRelForMedium] at held
    obtain ⟨cs, ran, reads⟩ := held.1.reads
    obtain ⟨_, first, now⟩ := reached_rules reached
    have shown := (heldIn_rules now.addresses4 now.addresses6).1 (same ▸ c.stood.ipHeld)
    obtain ⟨entry, inside, -⟩ := marked
    have shown := ipNativeRoutedRuns_addressesAre first shown (fun change here =>
      PublicCall.commits_held call reached c.low change (split ▸ List.mem_append_left _ here)) runs
    obtain ⟨_, -, asked⟩ := shown.sixes _ (List.mem_map_of_mem inside)
    obtain ⟨cidr, asked, -⟩ := List.mem_map.mp asked
    obtain ⟨row, given, -⟩ := List.mem_map.mp
      ((c.there.lower.held.shown.1.addrs6 cidr.address).mpr (List.mem_map_of_mem asked))
    have own6 := reads.own6
    simp only [givenOwn, LinkLayerTop.limited_nd] at own6
    obtain ⟨own, here, -⟩ := List.mem_map.mp (own6 ▸ List.mem_map_of_mem given)
    have assigned := reads.all_assigned6 own here
    exact ⟨cs, ran, ⟨_, assigned⟩, held.1.ipv6_on_of_assigned ran assigned⟩

end StackAccept
