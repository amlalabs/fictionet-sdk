import StackProofs.Top.Accept.HeldBack
import StackProofs.Top.Accept.LostHop
import StackProofs.Top.Accept.RecordedSyns

/-! # A withheld IPv4 SYN needs Ethernet -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The last SYN on a live IPv4 dial's record was held back. -/
def LastIpv4SynWithheld (s : Settings) (r : Records) (d : Dial) : Prop :=
  ∃ address : Std.Array U8 4#usize, d.remote.address = .V4 address ∧
    ∃ tx, ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ (recordedSyns log).getLast? = some tx ∧
        Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog

/-- A withheld IPv4 SYN requires a failed lookup on Ethernet. -/
theorem lost_unsent_bare4 {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State}
    {m : PublicModel p} {g : Program} {r : Records} {d : Dial} {clock : Int}
    (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (bare : s.medium = .Ip) (held : LastIpv4SynWithheld s r d) : False := by
  obtain ⟨_, four, _, cs, c, log, named, reads, now, took, live, last, withheld⟩ := held
  obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
  obtain ⟨_, lost⟩ := held_syn4 stood dialled four syn ⟨cs, c, log, named, reads, now, took, live, sent, withheld⟩
  obtain ⟨_, _, unanswered, _⟩ := lost_hop stood rest four lost
  cases bare.symm.trans unanswered.1

#print axioms lost_unsent_bare4

end StackAccept
