import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialUnsent
import TcpLayer.Top.Calls.NothingLeftSyn
import TcpLayer.Top.Join.SynOnRecord

/-! # A stack at rest, and the SYN of each dial

`syn_gone_at_rest`: the SYN of every dial went out after it, or there is a reason (`SynGone`). `syn_again_at_rest`: and it
went again in time, or there is a reason (`SynAgain`). Each is a field of `NothingLeft` with no frame refused.

A dial that is over and heard nothing has timed out. One that sent no SYN was put off, by TCP's wake. One that has SYNs on
record sent them after the dial (`DialsSent`), in a frame or not.

NOT PROVED: the lemmas of `FinalOpenSyns` and `put_off_held`. -/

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
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  refine .over over (or_iff_not_imp_left.mpr fun none_ => .inr ?_)
  obtain ⟨cs, c, log, named, reads, now, took, over⟩ := over
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  have unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev := by
    have := stood.with_.heard d dialled
    have none_ := not_not.mp none_
    simpa using List.countP_eq_zero.mp (show (recordOf r (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) = 0 by omega)
  obtain ⟨pre, t, post, closed, late⟩ :=
    TcpTop.over_unheard (tcpHost_code s ▸ reads) named unheard (FinalOpen.dial_not_left stood dialled) place over
  exact FinalOpen.limit_passed stood rest dialled ⟨cs, c, _, named, reads, now, took, closed⟩ late

/-- **The SYN of every dial went out after it, or there is a reason.** -/
theorem syn_gone_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, SynGone codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  intro d dialled
  obtain ⟨cs, c, log, named, reads, now, took, stands⟩ := stood.dial_now dialled
  by_cases over : ended (proj (entries log)) = true
  · exact .inr (no_syn_of_over stood rest dialled ⟨cs, c, _, named, reads, now, took, over⟩)
  obtain ⟨ends, begun⟩ := stands.resolve_left over
  have live := Bool.eq_false_iff.mpr over
  by_cases unsent : ourSyns (proj (entries log)) = []
  · obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
    obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
    exact .inr (.unsent (put_off_unsent stood rest ends ⟨cs, c, _, named, reads, now, took, rfl⟩
      (TcpTop.nothing_left_syn stood.with_.reached.tcp.1 run later reads' named' now' live begun unsent)))
  refine or_iff_not_imp_left.mpr fun none_ => .unsent (FinalOpen.lost_unsent stood rest dialled
    ⟨cs, c, _, named, reads, now, took, live, unsent, fun syn ours => ?_⟩)
  have none_ (at_ window) (went : SynOf s.medium g d at_ syn.header.seq.toNat window) : False :=
    none_ ⟨at_, _, window, went, cs, c, _, named, reads, now, took, syn, ours, rfl⟩
  obtain ⟨among, isSyn⟩ := List.mem_filter.mp ours
  obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp among
  refine ⟨none_, tx, rfl, ?_⟩
  obtain ⟨x, entry, more, is⟩ := stood.dial_sent dialled named reads now sent
  cases stood.with_.sent d dialled x entry tx more is with
  | withheld why => exact why
  | framed wrote unit carries =>
    obtain ⟨⟨at_, frame⟩, went, rfl⟩ := List.mem_map.mp wrote
    have entry := Uniq.mem_subLog entry
    obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry is
    obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry is))
    exact (none_ at_ _ ⟨frame, went, carries.shows_syn unit encodes source destination isSyn, rfl⟩).elim

/-- **The SYN of every dial on bare IP went again in time, or there is a reason.** -/
theorem syn_again_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, SynAgain codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  intro d dialled bare quiet last went
  by_cases over : Over codeOffsets s r d.nm
  · exact .inr (no_syn_of_over stood rest dialled over)
  · exact (FinalOpen.again_due stood rest dialled bare quiet over went).imp_right .unsent

end StackAccept
