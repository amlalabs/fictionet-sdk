import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.AgainDue
import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.LimitPassed
import StackProofs.Top.Accept.LostSyn
import TcpLayer.Top.Calls.NothingLeftSyn
import TcpLayer.Top.Join.SynOnRecord

/-! # A stack at rest, and the SYN of each dial

`syn_gone_at_rest`: the SYN of every dial went out after it, or there is a reason (`SynGone`). `syn_again_at_rest`: and it
went again in time, or there is a reason (`SynAgain`). Each is a field of `NothingLeft` with no frame refused.

A dial that is over and heard nothing has timed out. One that sent no SYN was put off, by TCP's wake. One that has SYNs on
record sent them after the dial (`DialsSent`), in a frame or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {clock : Int}

/-- When the connection of a dial is over, there is a cause. -/
private theorem no_syn_of_over (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (over : Over codeOffsets s r d.nm) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.asked clock d := by
  refine .over over (or_iff_not_imp_left.mpr fun none_ => .inr (limit_passed stood rest.clock dialled over ?_ clock (Nat.le_refl _)))
  obtain ⟨same, outside⟩ := not_or.mp none_
  have := stood.with_.heard d dialled (K := fun _ => True) (.of_none outside)
  have same := not_not.mp same
  simpa using List.countP_eq_zero.mp (show (recordOf r (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) = 0 by omega)

/-- **The SYN of every dial went out after it, or there is a reason.** -/
theorem syn_gone_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, SynGone codeOffsets s r g False state.ifaceState.cx.asked clock d := by
  intro d dialled
  obtain ⟨cs, c, log, named, reads, now, took, stands⟩ := stood.with_.dial_now dialled
  by_cases over : ended (proj (entries log)) = true
  · exact .inr (no_syn_of_over stood rest dialled ⟨cs, c, _, named, reads, now, took, over⟩)
  obtain ⟨ends, begun⟩ := stands.resolve_left over
  have live := Bool.eq_false_iff.mpr over
  by_cases unsent : ourSyns (proj (entries log)) = []
  · obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
    obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
    exact .inr (.unsent (put_off_unsent stood rest ends ⟨cs, c, _, named, reads, now, took, rfl⟩
      (TcpTop.nothing_left_syn stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) later reads' named' now' live begun unsent)))
  refine or_iff_not_imp_left.mpr fun none_ => lost_unsent stood rest dialled
    ⟨cs, c, _, named, reads, now, took, live, ends, unsent, fun tx sent isSyn => ?_⟩
  obtain ⟨x, entry, more, is⟩ := stood.dial_sent dialled named reads now sent
  have went := stood.frameClocks.sent d dialled x entry tx more is
  have entry := Uniq.mem_subLog entry
  obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry is
  obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry is))
  refine went.resolve_left ?_ |>.resolve_left ?_
  all_goals refine fun went => none_ ⟨_, ?_,
    cs, c, _, named, reads, now, took, _, List.mem_filter.mpr ⟨List.mem_map_of_mem sent, isSyn⟩, rfl⟩
  · obtain ⟨⟨at_, frame⟩, went, _, _, unit, carries, -⟩ := went
    exact .inl ⟨at_, _, frame, went, carries.shows_syn unit encodes source destination isSyn, rfl⟩
  · obtain ⟨_, _, _, packet, ⟨_, _, _, among, is⟩, unit, carries, at_, late⟩ := went
    rcases is with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact .inr ⟨_, among, _, _, _, _, packet, rfl, at_ ▸ late, rfl, rfl, carries.shows_syn unit encodes source destination isSyn⟩

/-- **The SYN of every dial on bare IP went again in time, or there is a reason.** -/
theorem syn_again_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, SynAgain codeOffsets s r g False state.ifaceState.cx.asked clock d := by
  intro d dialled bare quiet silent last went
  by_cases over : Over codeOffsets s r d.nm
  · exact .inr (.inr (no_syn_of_over stood rest dialled over))
  · exact FinalOpen.again_due stood rest dialled bare quiet (.of_none silent) over went

end StackAccept
