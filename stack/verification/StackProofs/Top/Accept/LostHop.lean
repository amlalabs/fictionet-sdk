import LinkLayer.Top.OpenLookup
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.InForceCalls
import StackProofs.Top.Accept.SegmentInFrame
import StackProofs.Top.Glue.HopWaits

/-! # At rest, the hop of a segment that was lost over IPv4 did not answer

A stack at rest has told IP of each failed lookup (`reports_at_rest`). So a segment of a dial over IPv4 that TCP has as
lost for a local network error was lost for a hop that the host asked for, on the device, and that did not answer
(`lost_hop`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open LinkLayerForm LinkLayerTop StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {d : Dial} {t : Nat}

/-- At rest, Link on an Ethernet has handed every report up. -/
private theorem reports_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) :
    LinkNow s r fun q => m.base.medium = .Ethernet → q.state.nd.owedUp = [] := by
  have reached := stood.with_.reached
  obtain ⟨link, _, wakes, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
  obtain ⟨-, empty, -⟩ :=
    link_quiet (past := 0) (by rw [stood.link.called.never_deferred]; exact nofun) wakes (by scalar_tac)
  refine reached.linkNow stood.with_.holds stood.starts stood.with_.records
    (P := fun q => m.base.medium = .Ethernet → q.nd.owedUp = []) ?_ fun _ _ => id
  obtain ⟨_, -, held⟩ := reached.link_log_held
  cases medium : m.base.medium with
  | Ip => exact (link_own6_from_rows held).imp fun _ => .imp_right fun _ => nofun
  | Ethernet =>
    by_cases six : 1280 ≤ m.base.mtu.val <;>
      simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at held <;>
      obtain ⟨cs, runs, reads⟩ := held.1.reads <;>
      first | exact ⟨cs, runs, fun _ => reads.reports empty⟩ | exact ⟨cs, runs, fun _ => reads.1.reports empty⟩

/-- **A segment lost over IPv4 was lost for a hop that did not answer.** -/
theorem lost_hop (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {a : Std.Array U8 4#usize}
    (four : d.remote.address = .V4 a) {tx : Tx} {more : SendMore}
    (lost : .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.refused .localNetwork) true ∈ project r.tcpLog) :
    ∃ hop, (∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) ∧ Unanswered s r 0 hop ∧ RefusedFor s r d hop tx := by
  obtain ⟨hop, ⟨e, there, asked, bytes, tos, above, -, source, destination, down, up⟩, failed⟩ :=
    stood.lost.away _ _ _ _ lost
  have failed := failed ⟨_, congrArg tcpToAddr four⟩
  have holds := stood.with_.holds
  have reached := stood.with_.reached
  obtain ⟨x, runs, none_⟩ := reports_at_rest stood rest
  obtain ⟨told, bare, wire, made, asks⟩ := failed x runs
  have ether : m.base.medium = .Ethernet := by
    have is := reached.bareIp
    rw [← holds.link, bare] at is
    cases medium : m.base.medium <;> simp [medium] at is ⊢
  refine ⟨hop, stood.with_.made.asks reached stood.with_.records holds bare made asks,
    ⟨holds.medium.trans ether, told.resolve_left (by rw [none_ ether]; exact List.not_mem_nil)⟩,
    ⟨e, there, _, bytes, tos, above, ?_, ?_, down, up⟩, _, more, lost⟩
  · exact congrArg RfcFormIpReading.ipAddrOf (tcpToAddr_inj source)
  · exact congrArg RfcFormIpReading.ipAddrOf (tcpToAddr_inj destination)

#print axioms lost_hop

end StackAccept
