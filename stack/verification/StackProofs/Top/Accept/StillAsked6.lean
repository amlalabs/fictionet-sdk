import LinkLayer.Top.OpenLookup
import LinkLayer.Top.WaitsOnRecord6
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.HopSolicited
import StackProofs.Top.Glue.HopWaits

/-! # An IPv6 hop that Link still asks for, by the records

In a stack at rest the record of Link says why Link still asks for the hop (`still_asked6`): the hop is looked up, or every
place of the Neighbor Cache is kept from it, or the host has no assigned IPv6 address to ask from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

/-- A lookup that keeps its place by Link's record keeps it as the whole-stack statement reads that. -/
private theorem keeps {q : _root_.Link.Calls.NdState} {now : Nat} {a b : _root_.Link.Nd.Ip6} (asks : AsksFirst q b)
    (warm : ¬ q.CoolingDown b now) (looks : LooksUp (q.cache b)) (keeps : LookupKeepsPlace q now b) :
    q.sent b ≤ 3 ∧ (0 < q.sent b ∧ now < q.since b + q.vars.retransTimer ∨
      (∃ t ∈ (q.nsTimes b).getLast?, now < t + q.vars.retransTimer) ∨ Forgot6 q now b.toList) ∧
      (FailedBefore q b now → q.CoolingDown a now) := by
  obtain ⟨most, early, owed⟩ := keeps
  refine ⟨most, ?_, fun ⟨til, failed, before, _⟩ => (warm ⟨til, failed, before⟩).elim⟩
  rcases Nat.eq_zero_or_pos (q.sent b) with none_ | some_
  · exact .inr ((owed ((asks looks).resolve_right (· none_))).imp_right fun others => ⟨b, rfl, looks, none_, early, others⟩)
  · exact .inl ⟨some_, early⟩

theorem still_asked6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet) {hop : U128}
    (asks : StillAsks6 state.ifaceState.stack.link hop state.ifaceState.stack.last_now) :
    LinkWaits s r (bytes16 hop) ∨ NoRequestYet s r t.val (bytes16 hop) ∨
      LinkNow s r fun q => ¬ ∃ a, q.state.nd.assigned a = true := by
  have reached := stood.with_.reached
  have medium : m.base.medium = .Ethernet := reached.lower.medium.symm.trans ethernet
  obtain ⟨_, _, wakes, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
  obtain ⟨-, told, -, due⟩ := link_quiet (by rw [stood.link.called.never_deferred]; exact nofun) wakes
    (past.elim (small.trans_eq ·.symm) id)
  obtain ⟨q, runs, waits⟩ := reached.linkNow stood.with_.holds stood.starts stood.with_.records
    (P := (WaitRecorded6 ·.nd (ip6Of hop) t.val)) (by
      obtain ⟨_, early, stage, -⟩ := reached.arp_stage medium
      rw [m.base.linkClock_stage, medium] at stage
      by_cases ipv6 : 1280 ≤ m.base.mtu.val
      · rw [configuredLinkStage_ethernet ipv6] at stage
        exact stage.1.wait_recorded6 (early.trans rest.clock) due told reached.lower.ready.linkClock asks
      · rw [configuredLinkStage_disabledV6 ipv6] at stage
        exact stage.1.wait_recorded6 _ _) fun _ _ => id
  rcases waits with ⟨e, cached, reach⟩ | none_ | ⟨uncached, unlisted, others, nodup, eight, kept⟩
  · exact .inl ⟨q, runs, .inr ⟨_, e, ip6Of_toList hop, cached, reach⟩⟩
  · exact .inr (.inr ⟨q, runs, none_⟩)
  · refine .inr (.inl (.inr ⟨stood.medium ▸ ethernet, q, runs,
      .inl ⟨_, ip6Of_toList hop, uncached, unlisted, others, nodup, eight, fun b other => ?_⟩⟩))
    obtain ⟨e, cached, warm, listed | ⟨reach, place⟩⟩ := kept b other
    · exact ⟨e, cached, .inl listed⟩
    · exact ⟨e, cached, .inr (.inl
        ⟨reach, keeps (asks_first runs stood.with_.made.refused) warm ⟨e, cached, reach⟩ place⟩)⟩

#print axioms still_asked6

end StackAccept
