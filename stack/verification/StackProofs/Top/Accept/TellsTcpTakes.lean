import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup

/-! # The whole-stack statement, `Tells`: the error and the count a TCP socket is asked for

Two arms of `TellsTcp`, each with its refusal: `tcpError` (`take_icmp_error`) and `tcpAbandoned`
(`take_abandoned`). The answer is what the ledger has, and the ledger after is the one the text
names. Stated for a call in which TCP's record gained no user call (`calls = []`): that the record
gains none in these calls is the law of the call that names what it saw, and is NOT proved here.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem tellsTcp_error_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {told : Option fictionet_interface_datagrams.IcmpMessage} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (.Ok told, next))
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g { g with icmp := put g.icmp handle none } (.tcpError handle (.Ok told)) := by
  obtain ⟨answer, after, ran', read⟩ :=
    tcpSockets_take_icmp_error_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases read with
  | empty selected held _ =>
    have named := tcpNamed_of_selected minted selected
    exact ⟨rfl, (program.tcps handle).mpr ⟨_, named⟩, held.symm.trans (program.tcp handle _ named).icmp, rfl⟩
  | report selected held _ =>
    have named := tcpNamed_of_selected minted selected
    exact ⟨rfl, (program.tcps handle).mpr ⟨_, named⟩, held.symm.trans (program.tcp handle _ named).icmp, rfl⟩

theorem tellsTcp_error_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpError handle (.Err e)) := by
  obtain ⟨answer, after, ran', read⟩ :=
    tcpSockets_take_icmp_error_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases read with
  | invalid refused => exact ⟨rfl, fun held => program.tcp_not_refused held refused, rfl⟩

theorem tellsTcp_abandoned_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {count : U64} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (.Ok count, next))
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g { g with abandoned := put g.abandoned handle 0 } (.tcpAbandoned handle (.Ok count)) := by
  obtain ⟨answer, after, ran', read⟩ :=
    tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases read with
  | zero selected held _ =>
    have named := tcpNamed_of_selected minted selected
    refine ⟨rfl, (program.tcps handle).mpr ⟨_, named⟩, ?_, rfl⟩
    rw [← held]; exact (program.tcp handle _ named).abandoned
  | count selected held _ _ =>
    have named := tcpNamed_of_selected minted selected
    refine ⟨rfl, (program.tcps handle).mpr ⟨_, named⟩, ?_, rfl⟩
    rw [← held]; exact (program.tcp handle _ named).abandoned

theorem tellsTcp_abandoned_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle} {next : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpAbandoned handle (.Err e)) := by
  obtain ⟨answer, after, ran', read⟩ :=
    tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp handle
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans ran))
  cases read with
  | invalid refused => exact ⟨rfl, fun held => program.tcp_not_refused held refused, rfl⟩

#print axioms tellsTcp_error_ok
#print axioms tellsTcp_error_refused
#print axioms tellsTcp_abandoned_ok
#print axioms tellsTcp_abandoned_refused

end StackAccept
