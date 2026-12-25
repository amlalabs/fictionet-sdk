import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollTcpHostRanRelated
import StackProofs.Top.Glue.PollTcpTableRanOpen
import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Calls.OpenRefused

/-! # `open_passive` refused while a name is left

`open_refused` takes the reports of the layer, and asks again where there was one. The row keeps its state
(`tcp_open_passive_left`). On a CLOSED row no report is left to be the cause: it holds its reset
(`tcp_open_passive_held`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpBound TcpError TcpHostAnswer TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {mtu : U32} {ts next : sockets.tcp.TcpSockets TM TE B G C O} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName} {port : U16} {bound : TcpBound} {e : TcpError}

/-- An open answered with an error was refused with it. -/
private theorem refused_of_answer {one two : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {place : Usize}
    {said : TcpHostAnswer} (called : fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst one now
      (.OpenPassive place port bound) = ok (said, two)) (unnamed : .Err e = StackEffect.openAnswer said) :
    said = .Refused e := by
  rcases TcpTop.host_call_open_passive_answer called with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases unnamed
  rfl

/-- The host after an OPEN and the pulls that follow it is one TCP's theorem speaks of. -/
private theorem pulled_related {said : TcpHostAnswer} {host} {mid : sockets.tcp.TcpSockets TM TE B G C O} {more : Bool}
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (called : fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now
      (.OpenPassive nm.row port bound) = ok (said, host))
    (pulled : sockets.tcp.TcpSockets.pull_reports tcp { ts with host } ts.now = ok (more, mid)) :
    ∃ log' events', TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu mid.host mtu) log' events' := by
  obtain ⟨_, -, pulls⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) (opens := fun _ => True)
    (timed := true) pulled
  exact ⟨_, ((TcpTableRanCalls.of_host_call (two := { ts with host }) ⟨nofun, nofun⟩ nofun
    (fun _ _ => trivial) called).trans pulls).1.related rel⟩

theorem tcp_open_passive_left {state : fictionet_layer_tcp.conn.State}
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (left : TcpTop.NameLeft tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm state)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.NameLeft tcp.fictionet_layer_tcpmemoryMemoryInst next.host nm state := by
  have ignores now := tcp_host_call_ignores_mtu (mem := tcp.fictionet_layer_tcpmemoryMemoryInst) now
    (.OpenPassive nm.row port bound) nofun
  obtain ⟨_, _, called, rest⟩ := StackEffect.tcpSockets_open_passive_ran run
  obtain ⟨_, rfl, rest⟩ := rest.resolve_right fun ⟨other, unnamed, _⟩ => other _ (refused_of_answer called unnamed)
  have still := left.of_refused rel ((ignores _).at called mtu)
  rcases StackEffect.tcpSockets_open_refused_ran rest with ⟨-, -, rfl⟩ | ⟨-, _, mid, pulled, rest⟩
  · exact still
  have later := (StackEffect.reports_taken_keep (fun held => held.of_pull laws)
    (StackEffect.tcpSockets_pull_reports_taken pulled) still).1
  rcases rest with ⟨-, -, rfl⟩ | ⟨-, _, _, again, unnamed, rfl⟩
  · exact later
  · obtain ⟨_, _, rel'⟩ := pulled_related rel called pulled
    cases refused_of_answer again unnamed
    exact later.of_refused rel' ((ignores _).at again mtu)

theorem tcp_open_passive_held
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (closed : TcpTop.NameLeft tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm .Closed)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.ResetHeld laws next.host nm := by
  have ignores now := tcp_host_call_ignores_mtu (mem := tcp.fictionet_layer_tcpmemoryMemoryInst) now
    (.OpenPassive nm.row port bound) nofun
  obtain ⟨_, _, called, rest⟩ := StackEffect.tcpSockets_open_passive_ran run
  obtain ⟨_, rfl, rest⟩ := rest.resolve_right fun ⟨other, unnamed, _⟩ => other _ (refused_of_answer called unnamed)
  have first := (ignores _).at called mtu
  obtain rfl := TcpTop.open_passive_refused_why rel closed first
  obtain ⟨_, mid, pulled, rest⟩ := ((StackEffect.tcpSockets_open_refused_ran rest).resolve_left fun is => is.1 rfl).2
  rcases rest with ⟨rfl, -, rfl⟩ | ⟨-, _, _, again, unnamed, rfl⟩
  · obtain ⟨-, one⟩ := (StackEffect.tcpSockets_pull_reports_iff.mp pulled).resolve_right fun is => nomatch is.1
    obtain ⟨up, _, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases up with (_ | _ | _) | _ | _ <;> obtain ⟨is, rfl⟩ := told <;> cases is
    exact TcpTop.open_passive_refused_nothing rel closed first ((tcp_pull_ignores_mtu _).at pull mtu)
  · obtain ⟨_, _, rel'⟩ := pulled_related rel called pulled
    obtain ⟨_, _, -, -, quiet, -⟩ := tcp_pull_reports_rows laws.rows (Machines.Storage.RowsAgree.refl _ _) pulled
    have closed' := (StackEffect.reports_taken_keep (fun held => held.of_pull laws)
      (StackEffect.tcpSockets_pull_reports_taken pulled) (closed.of_refused rel first)).1
    cases refused_of_answer again unnamed
    exact TcpTop.open_passive_refused_quiet rel' closed' quiet ((ignores _).at again mtu)

#print axioms tcp_open_passive_left
#print axioms tcp_open_passive_held

end StackGlue.Poll
