import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollTcpHostRanRelated
import StackProofs.Top.Glue.PollTcpTableRanOpen
import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Calls.OpenRefused

/-! # `open_passive` refused on a CLOSED row while a name is left

`open_refused` takes the reports of the layer, and asks again where there was one. So no report is left to be the cause:
the row holds its reset (`TcpTop.ResetHeld`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpBound TcpError TcpHostAnswer TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

theorem tcp_open_passive_held {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {mtu : U32} {ts next : sockets.tcp.TcpSockets TM TE B G C O} {log : List TcpLayerTopJoin.TcpSettleEv}
    {events : List LayerEvSettle} {nm : TcpName} {port : U16} {bound : TcpBound} {e : TcpError}
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (closed : TcpTop.ClosedWithName tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.ResetHeld laws next.host nm := by
  have ignores now := tcp_host_call_ignores_mtu (mem := tcp.fictionet_layer_tcpmemoryMemoryInst) now
    (.OpenPassive nm.row port bound) nofun
  have refused {said : TcpHostAnswer} {now one two}
      (called : fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst one now
        (.OpenPassive nm.row port bound) = ok (said, two)) (unnamed : .Err e = StackEffect.openAnswer said) :
      said = .Refused e := by
    rcases TcpTop.host_call_open_passive_answer called with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases unnamed
    rfl
  obtain ⟨said, host, called, rest⟩ := StackEffect.tcpSockets_open_passive_ran run
  obtain ⟨_, rfl, rest⟩ := rest.resolve_right fun ⟨other, unnamed, _⟩ => other _ (refused called unnamed)
  have first := (ignores _).at called mtu
  obtain ⟨rfl, still⟩ := closed.of_refused rel first
  obtain ⟨_, mid, pulled, rest⟩ := ((StackEffect.tcpSockets_open_refused_ran rest).resolve_left fun is => is.1 rfl).2
  rcases rest with ⟨rfl, -, rfl⟩ | ⟨rfl, said, last, again, unnamed, rfl⟩
  · obtain ⟨-, one⟩ := (StackEffect.tcpSockets_pull_reports_iff.mp pulled).resolve_right fun is => nomatch is.1
    obtain ⟨up, _, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases up with (_ | _ | _) | _ | _ <;> obtain ⟨is, rfl⟩ := told <;> cases is
    exact TcpTop.open_passive_refused_nothing rel closed first ((tcp_pull_ignores_mtu _).at pull mtu)
  · obtain ⟨_, -, pulls⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) (opens := fun _ => True)
      (timed := true) pulled
    obtain ⟨_, rel'⟩ := ((TcpTableRanCalls.of_host_call (two := { ts with host }) ⟨nofun, nofun⟩ nofun
      (fun _ _ => trivial) called).trans pulls).1.related rel
    obtain ⟨_, _, -, -, quiet, -⟩ := tcp_pull_reports_rows laws.rows (Machines.Storage.RowsAgree.refl _ _) pulled
    have closed' := (StackEffect.reports_taken_keep (fun held => held.of_pull laws)
      (StackEffect.tcpSockets_pull_reports_taken pulled) still).1
    cases refused again unnamed
    exact TcpTop.open_passive_refused_quiet rel' closed' quiet ((ignores _).at again mtu)

#print axioms tcp_open_passive_held

end StackGlue.Poll
