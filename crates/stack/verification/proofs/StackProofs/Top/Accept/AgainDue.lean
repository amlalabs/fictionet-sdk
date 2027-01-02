import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.AgainDuePutOff4
import StackProofs.Top.Accept.AgainDueSent
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.HeldBack
import StackProofs.Top.Accept.LostHop
import TcpLayer.Top.Calls.NothingLeftSyn

/-! # When the SYN of a bare IP dial must go again -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial}

theorem again_due (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (outside : Outside s r d) (runs : ¬ Over codeOffsets s r d.nm)
        {last : Int}
    (went : (synTimes s r g d).max? = some last) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes s r g d).length - 1) + 1) ∨
      BackedOff codeOffsets s r clock (max last 0) d ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.asked clock d := by
  obtain ⟨cs, c, log, named, reads, now, took, over | ⟨_, begun⟩⟩ := stood.with_.dial_now dialled
  · exact (runs ⟨cs, c, log, named, reads, now, took, over⟩).elim
  have current {P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (Ev fictionet_interface_datagrams.IcmpMessage) → Prop} (here : P c log) :
      ConnectionNow codeOffsets s r d.nm P := ⟨cs, c, log, named, reads, now, took, here⟩
  have live := Bool.eq_false_iff.mpr (fun over => runs (current over))
  cases last_ : (recordedSyns log).getLast? with
  | none =>
    have unsent : ourSyns (proj (entries log)) = [] := by
      have empty := List.getLast?_eq_none_iff.mp last_
      simpa [recordedSyns, ourSyns, List.filter_map] using congrArg (List.map Tx.seg) empty
    obtain ⟨_, wake, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
    obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
    exact .inr (.inr (put_off_again_bare stood rest dialled bare runs
      (TcpTop.nothing_left_syn stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 wake) later reads' named' now' live begun unsent)))
  | some x =>
    by_cases held : Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog
    · obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? last_)
      obtain ⟨_, refused⟩ := held_syn stood dialled syn (current ⟨live, sent, held⟩)
      obtain ⟨_, _, unanswered, _⟩ := lost_hop stood rest refused
      cases bare.symm.trans unanswered.1
    · rcases again_due_sent stood rest dialled quiet outside runs went (current ⟨x, last_, held⟩) with timer | reason | deferred
      · exact .inr (.inl timer)
      · exact .inr (.inr reason)
      · exact .inr (.inr (put_off_again_bare stood rest dialled bare runs deferred.1))

#print axioms again_due

end StackAccept.FinalOpen
