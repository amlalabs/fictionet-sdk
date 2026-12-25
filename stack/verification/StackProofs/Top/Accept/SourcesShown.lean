import StackProofs.Top.Accept.UdpCrossedPrefix
import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Accept.UdpTurnHeld
import StackProofs.Top.Glue.PollNetTraceUdpWrittenCrossing

/-! # `CallShows.sources` of the whole-stack statement, for one call

A datagram that went, but for one sent with the permission to use 0.0.0.0, went from an address the
interface shows after the call, or `any_ip` is on.

It is proved of IP's own check. The unit in UDP's items is the one a step of UDP gave IP
(`PublicEndsMade.sent`); that step had IP's header for it, and IP gives one only to a source it holds
(`header_now_source`). What it holds is the interface's addressing (`HeldIn`). So it is true too of a
datagram whose source UDP chose, and of one that waited in its queue while the addresses changed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **`CallShows.sources`** for one call: `past` are the items of UDP's log before it, and `items` those it adds. -/
theorem sources_shown {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (reached : PublicReached p before m) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) (low : call.LowerShown seen)
    (held : HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.addressing)) {past items : List UdpItem}
    (old : UdpItemsOf m.udp.log past) (all : UdpItemsOf next.udp.log (past ++ items)) :
    ∀ request wire, .down (.unit request wire) ∈ passedIn items → request.initializing = false →
      before.ifaceState.stack.ip.host.config.any_ip = true ∨
        HoldsNow after.ifaceState.cx.addressing request.source := by
  intro request wire passed ready
  obtain ⟨_, _, crossedOld, endsOld, -⟩ := reached.crossed.upper
  obtain rfl := old.crossed_eq crossedOld
  obtain ⟨_, _, crossedAll, endsAll, -⟩ := there.crossed.upper
  obtain rfl := all.crossed_eq crossedAll
  have split : passedIn (past ++ items) = passedIn past ++ passedIn items := List.filterMap_append ..
  rw [split] at endsAll
  obtain ⟨index, id, _, here, ended, -⟩ := endsAll.sent_of_appended_unit (request := request) (wire := wire) (by
    simp only [Machines.Calls.writtenUnitsDown, Machines.Calls.downs, List.mem_filterMap]
    exact ⟨.unit request wire, ⟨_, passed, rfl⟩, rfl⟩)
  obtain ⟨rows, made, went⟩ := valid.ipSteps
  obtain ⟨_, sentAt, -⟩ := went.ends.sent
  obtain ⟨row, listed, ⟨turn, calls, _, request', is, -, -, units, -, -, -, ⟨_, _, crossing, finish⟩, -⟩, -⟩ :=
    sentAt ⟨ended, by
      rw [List.filterMap_append, List.length_append, ← List.Forall₂.length_eq endsOld]; exact Nat.le_add_right ..⟩
  have listed := List.mem_of_getElem? listed
  -- The unit that step gave IP is the one asked about: both finished as the same one of UDP's log.
  have same : request' = request := by
    obtain ⟨_, _, _, -, -, -, later, -⟩ := went.models.row_at listed
    obtain ⟨_, own, rfl, -⟩ := UdpItemsOf.of_crossing crossing
    obtain ⟨_, whole⟩ := own.finishes_prefix _ (later.udpLog ▸ all)
    have mine : (finishesIn _)[_]? = _ := finish.finishes
    have asked := List.filterMap_at_rank (f := PublicUdpHistoryItem.finish) (made := .written request wire)
      (items := passedIn past ++ passedIn items) (index := (passedIn past).length + index)
      (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact here) rfl
    rw [List.take_length_add_append, ← split, ← finishesIn, ← whole,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp mine).1] at asked
    exact (UdpFinish.written.inj (Option.some.inj (mine.symm.trans asked))).1
  subst same
  exact went.udp_source made reached low held listed is (by rw [units]; exact .head _) ready

#print axioms sources_shown

end StackAccept
