import LinkLayer.Top.WaitsAnyLimit
import LinkLayer.Top.OpenLookup
import LinkLayer.Top.WaitsOnRecord6
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.Full6Keeps
import StackProofs.Top.Glue.HopWaits

/-! # An IPv6 hop that Link still asks for, by the records

In a stack at rest the record of Link says why Link still asks for the hop (`still_asked6`): the hop is looked up, or every
place of the Neighbor Cache is kept from it. Or no IPv6 address of the host is assigned, and Link has none to ask from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

theorem still_asked6 (stood : Stood o s n state m g r) (rest : LowerAtRest state t.val) (small : t.val < U64.max)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet) {hop : U128}
    (asks : StillAsks6 state.ifaceState.stack.link hop state.ifaceState.stack.last_now) :
    NoneAssigned6 state.ifaceState.stack.link ∨ LinkWaits s r (bytes16 hop) ∨ NoRequestYet s r t.val (bytes16 hop) := by
  have reached := stood.with_.reached
  have medium : m.base.medium = .Ethernet := reached.lower.medium.symm.trans ethernet
  obtain ⟨_, _, wakes, past, -⟩ := rest.layers reached
  obtain ⟨-, told, -, due⟩ := link_quiet (by rw [stood.link.called.never_deferred]; exact nofun) wakes
    (past.elim (small.trans_eq ·.symm) id)
  obtain ⟨_, early, stage, -⟩ := reached.arp_stage medium
  rw [m.base.linkClock_stage, medium] at stage
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  case neg =>
    rw [configuredLinkStage_disabledV6 ipv6] at stage
    exact .inl (NoneAssigned6.any_limit.mp stage.1.none_assigned6)
  rw [configuredLinkStage_ethernet ipv6] at stage
  have asks := (LookupsKept.set_receive_limit (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX)).asks6 asks
  refine (stage.1.wait_recorded6 (early.trans rest.clock)
    (due.trans_eq (congrArg (·.val) (LinkLayerTop.limited_due ..).symm))
    ((congrArg (·.val) (LinkLayerTop.limited_owed_up_len ..)).trans told) reached.lower.unlimited_ready.linkClock asks).imp
    NoneAssigned6.any_limit.mp fun waits => ?_
  rw [unlimited_places] at waits
  obtain ⟨q, runs, waits⟩ := reached.linkNow stood.with_.holds stood.starts stood.with_.records
    (P := (WaitRecorded6 (LinkLayerTop.reading state.ifaceState.stack.link).places.neighbours6 ·.nd (ip6Of hop) t.val)) waits fun _ _ => id
  rcases waits with ⟨e, cached, reach⟩ | ⟨uncached, unlisted, others, nodup, most, kept⟩
  · exact .inl ⟨q, runs, .inr ⟨_, e, ip6Of_toList hop, cached, reach⟩⟩
  · refine .inr (.inr ⟨stood.medium ▸ ethernet, q, runs,
      .inl ⟨_, ip6Of_toList hop, uncached, unlisted, others, nodup, stood.with_.sizes.neighbours6.ge.trans most, fun b other => ?_⟩⟩)
    obtain ⟨e, cached, warm, listed | ⟨reach, place⟩⟩ := kept b other
    · exact ⟨e, cached, .inl listed⟩
    · exact ⟨e, cached, .inr (.inl
        ⟨reach, full6_keeps (asks_first runs stood.with_.made.refused) warm ⟨e, cached, reach⟩ place⟩)⟩

#print axioms still_asked6

end StackAccept
