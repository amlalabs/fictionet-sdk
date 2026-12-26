import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LostSynBare4

/-! # OPEN: what the SYN of a dial rests on, in a stack at rest

NOT PROVED. `syn_gone_at_rest` and `syn_again_at_rest` read these lemmas; nothing else is in this file.

* `held_syn6`: why a SYN was held back over IPv6. `held_syn4` is the same over IPv4, and proved.
* `again_due_without_bare4_withheld`: the remaining retransmission cases after ruling out a withheld IPv4 SYN on bare IP.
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

private theorem again_due_without_bare4_withheld (stood : Stood codeOffsets s n state m g r)
    (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (runs : ¬ Over codeOffsets s r d.nm) {last : Int}
    (went : (synTimes g s.medium d).getLast? = some last)
    (notWithheld4 : ¬ LastIpv4SynWithheld s r d) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes g s.medium d).length - 1) + 1) ∨
      BackedOff codeOffsets s r clock (max last 0) d ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem again_due (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (runs : ¬ Over codeOffsets s r d.nm) {last : Int}
    (went : (synTimes g s.medium d).getLast? = some last) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes g s.medium d).length - 1) + 1) ∨
      BackedOff codeOffsets s r clock (max last 0) d ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  by_cases held : LastIpv4SynWithheld s r d
  · exact (lost_unsent_bare4 stood rest dialled bare held).elim
  · exact again_due_without_bare4_withheld stood rest dialled bare quiet runs went held

theorem waiting_hop6_asked {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {hop : List UInt8}
    (waits : LinkWaits s r hop) (six : hop.length ≠ 4) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := sorry

end StackAccept.FinalOpen
