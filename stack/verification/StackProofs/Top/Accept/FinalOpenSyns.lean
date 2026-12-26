import StackProofs.Top.Accept.AgainDuePutOff4
import StackProofs.Top.Accept.AgainDueSent
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LostSynBare4
import TcpLayer.Top.Calls.NothingLeftSyn

/-! # OPEN: what the SYN of a dial rests on, in a stack at rest

NOT PROVED. `syn_gone_at_rest` and `syn_again_at_rest` read these lemmas; nothing else is in this file.

* `held_syn6`: why a SYN was held back over IPv6. `held_syn4` is the same over IPv4, and proved.
* `waiting_hop6_asked`: false of the code while Link lets a message wait for an IPv6 hop and asks nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial}

/-- Over IPv6, a dial of which TCP has a SYN as sent, and every SYN as held back, has a cause for it. -/
theorem held_syn6 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {a : Std.Array U8 16#usize} (six : d.remote.address = .V6 a) {tx : Tx} (syn : tx.seg.isSyn = true)
    (held : ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ tx ∈ txs (proj (entries log)) ∧
        ∀ tx ∈ txs (proj (entries log)), tx.seg.isSyn = true → Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem again_due (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (runs : ¬ Over codeOffsets s r d.nm) {last : Int}
    (went : (synTimes g s.medium d).getLast? = some last) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes g s.medium d).length - 1) + 1) ∨
      BackedOff codeOffsets s r clock (max last 0) d ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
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
      (TcpTop.nothing_left_syn stood.with_.reached.tcp.1 wake later reads' named' now' live begun unsent)))
  | some x =>
    by_cases held : Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog
    · cases family : d.remote.address with
      | V4 a => exact (lost_unsent_bare4 stood rest dialled bare ⟨a, family, x, current ⟨live, last_, held⟩⟩).elim
      | V6 =>
        exact (lost_unsent_bare6 stood dialled bare runs family (current ⟨live, last_, held⟩)).elim
    · rcases again_due_sent stood rest dialled quiet runs went (current ⟨x, last_, held⟩) with timer | reason | deferred
      · exact .inr (.inl timer)
      · exact .inr (.inr reason)
      · exact .inr (.inr (put_off_again_bare stood rest dialled bare runs deferred.1))

#print axioms again_due

theorem waiting_hop6_asked {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {hop : List UInt8}
    (waits : LinkWaits s r hop) (six : hop.length ≠ 4) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := sorry

end StackAccept.FinalOpen
