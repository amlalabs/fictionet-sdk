import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollTcpHostRanRelated
import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.SocketTcpReport
import TcpLayer.Lemmas.Close.ReportDrain

/-! # The host calls of the TCP table return

`TcpTableLive` says that the table's host is one TCP's own theorem speaks of, read at the
interface's device MTU. Every host call then returns, and the table after a call of the table is
live again, so a call that makes several of them can be followed from one to the next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The table's host, at the interface's device MTU, stands in TCP's relation to some history. -/
def TcpTableLive (p : PublicProfile) (m : PublicModel p) (table : p.TcpTable) : Prop :=
  ∃ log events, TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst
    p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu table.host m.base.mtu) log events

theorem PublicReached.tcpLive {before : p.State} {m : PublicModel p} (reached : PublicReached p before m) :
    TcpTableLive p m before.sockets.tcp := ⟨_, _, reached.tcp⟩

variable {m : PublicModel p} {one two : p.TcpTable}

theorem TcpTableLive.ran (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu one two) : TcpTableLive p m two := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  obtain ⟨_, after⟩ := calls.related rel
  exact ⟨_, _, after⟩

/-- The same table, or one that differs beside the host. -/
theorem TcpTableLive.of_host (live : TcpTableLive p m one) (same : two.host = one.host) : TcpTableLive p m two := by
  unfold TcpTableLive
  rw [same]
  exact live

private theorem returns_at_own_mtu {TM B G C O α : Type} {run : Tcp TM B G C O → Result (α × Tcp TM B G C O)}
    (ignores : IgnoresMtu run) {host : Tcp TM B G C O} {mtu : U32}
    (returns : ∃ r, run (tcpAtMtu host mtu) = ok r) : ∃ answer next, run host = ok (answer, next) := by
  obtain ⟨_, ran⟩ := returns
  rw [show tcpAtMtu host mtu = { host with device_mtu := mtu } from rfl, ignores host mtu] at ran
  obtain ⟨⟨answer, next⟩, own, _⟩ := Library.bind_ok_inv ran
  exact ⟨answer, next, own⟩

/-- What the layer's theorem gives: an admitted call returns. -/
private theorem api_returns (live : TcpTableLive p m one) (now : U64) (question : TcpLayerTopJoin.TcpSettleCall)
    (admitted : (TcpLayerTopJoin.tcpHostApiWithSettleOn p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.mtu).admits
      (tcpAtMtu one.host m.base.mtu) question) :
    ∃ r, (TcpLayerTopJoin.tcpHostApiWithSettleOn p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.mtu).call
      (tcpAtMtu one.host m.base.mtu) now question = ok r := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, _, _, ran, _⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.call now question admitted rel
  exact ⟨_, ran⟩

private theorem host_of_api {TM B G C O : Type} {mem : memory.Memory TM B G C O} {mtu : U32} {host : Tcp TM B G C O}
    {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall} {octets : Slice U8}
    (written : ∀ nm n u, call ≠ .SendWritten nm n u)
    (returns : ∃ r, (TcpLayerTopJoin.tcpHostApiWithSettleOn mem mtu).call host now (.inl (call, octets)) = ok r) :
    ∃ r, Tcp.host_call mem host now call = ok r := by
  obtain ⟨_, ran⟩ := returns
  dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall] at ran
  obtain ⟨_, inner, _⟩ := Library.bind_ok_inv ran
  cases call with
  | SendWritten nm n u => exact absurd rfl (written nm n u)
  | ReceiveRead nm n =>
    obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
    obtain ⟨_, own, _⟩ := Library.bind_ok_inv inner
    exact ⟨_, own⟩
  | OpenActive _ _ _ _ _ | OpenPassive _ _ _ | Close _ | Release _ | Abort _ | Status _ | Set _ _ =>
    obtain ⟨_, own, _⟩ := Library.bind_ok_inv inner
    exact ⟨_, own⟩

/-- Every host call but an active open and the SEND of written octets. -/
theorem TcpTableLive.host_call (live : TcpTableLive p m one) (now : U64)
    (call : fictionet_interface_streams.tcp.TcpHostCall) (written : ∀ nm n u, call ≠ .SendWritten nm n u)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote) :
    ∃ answer next, Tcp.host_call p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now call = ok (answer, next) := by
  refine returns_at_own_mtu (tcp_host_call_ignores_mtu now call passive) (host_of_api written
    (api_returns live now (.inl (call, tcpNoOctets)) ?_))
  cases call with
  | OpenActive row here port there remote => exact absurd rfl (passive row here port there remote)
  | _ => trivial

/-- An active open, once the host has the interface's MTU. -/
theorem TcpTableLive.open_active (live : TcpTableLive p m one) (set : one.host.device_mtu = m.base.mtu) (now : U64)
    (row : Usize) (here there : addresses.Address) (port remote : U16)
    (v6 : ∀ a, there = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu) :
    ∃ answer next, Tcp.host_call p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now
      (.OpenActive row here port there remote) = ok (answer, next) := by
  have own : tcpAtMtu one.host m.base.mtu = one.host := by rw [← set]
  obtain ⟨⟨answer, next⟩, ran⟩ := host_of_api (by exact nofun)
    (api_returns live now (.inl (.OpenActive row here port there remote, tcpNoOctets)) (by
      show TcpProtoSpec.HostCalls.tcpAdmits m.base.mtu (.OpenActive row here port there remote, tcpNoOctets)
      unfold TcpProtoSpec.HostCalls.tcpAdmits
      cases here <;> cases there <;> first | trivial | exact v6 _ rfl))
  rw [own] at ran
  exact ⟨answer, next, ran⟩

/-- A closed row settles, or is refused to. -/
theorem TcpTableLive.settle (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ settled next, Tcp.settle p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (settled, next) := by
  refine returns_at_own_mtu (mtu := m.base.mtu) (tcp_settle_ignores_mtu at_) ?_
  obtain ⟨_, ran⟩ := api_returns live 0#u64 (.inr (.inl at_)) trivial
  obtain ⟨_, own, _⟩ := Library.bind_ok_inv ran
  exact ⟨_, own⟩

/-- The table has a number of rows. -/
theorem TcpTableLive.count (live : TcpTableLive p m one) : ∃ n, layer.Rows.count
    p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows = ok n := by
  obtain ⟨_, _, _, _, top, _⟩ := live
  obtain ⟨_, _, rows, _, _⟩ := top.witness
  obtain ⟨n, count, _⟩ := rows.1.count_ok
  exact ⟨n, count⟩

/-- The reports are taken one by one until none is left. -/
theorem TcpTableLive.pull_reports (live : TcpTableLive p m one) (now : U64) :
    ∃ pulled after, sockets.tcp.TcpSockets.pull_reports p.tcp one now = ok (pulled, after) ∧ TcpTableLive p m after := by
  obtain ⟨n, count⟩ := live.count
  have step : ∀ rank (table : p.TcpTable),
      TcpLayerTopClosePull.pendingReportCount p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows = rank →
      layer.Rows.count p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        table.host.rows = ok n →
      (∃ last, sockets.tcp.TcpSockets.keep_reports_loop p.tcp table now = ok last) ∧
        ∃ r, sockets.tcp.TcpSockets.pull_reports p.tcp table now = ok r := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | _ rank ih =>
      intro table same counted
      obtain ⟨report, next, read, counted', ⟨rfl, _⟩ | ⟨notice, rfl, fewer⟩⟩ :=
        TcpLayerTopClosePull.takes_pull_report_progress p.tcp.fictionet_layer_tcpmemoryMemoryInst
          p.storage.tcpLayer.rows table.host now counted
      · have nothing : sockets.tcp.TcpSockets.pull_one p.tcp table now = ok (false, { table with host := next }) := by
          unfold sockets.tcp.TcpSockets.pull_one
          simp only [read, Std.bind_ok, uncurry_apply_pair]
        refine ⟨⟨{ table with host := next }, ?_⟩, ?_⟩
        · rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
          simp only [nothing, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
        · unfold sockets.tcp.TcpSockets.pull_reports
          simp only [nothing, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
          exact ⟨_, rfl⟩
      · obtain ⟨taken, one_, host⟩ : ∃ taken, sockets.tcp.TcpSockets.pull_one p.tcp table now = ok (true, taken) ∧
            taken.host = next := by
          unfold sockets.tcp.TcpSockets.pull_one
          simp only [read, Std.bind_ok, uncurry_apply_pair]
          cases notice with
          | Readable | Refused => exact ⟨{ table with host := next }, rfl, rfl⟩
          | Report report =>
            obtain ⟨entries, kept⟩ := socket_tcp_keep_report_returns p.tcp p.storage.tcpEntries
              { table with host := next } report.name report.report
            exact ⟨{ table with host := next, entries }, by simp only [kept, Std.bind_ok], rfl⟩
        obtain ⟨⟨last, loop⟩, _⟩ := ih _ (by rw [← same]; exact host ▸ fewer) taken rfl (host ▸ counted')
        refine ⟨⟨last, ?_⟩, ?_⟩
        · rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
          simp only [one_, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
          exact loop
        · unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.keep_reports
          simp only [one_, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, loop]
          exact ⟨_, rfl⟩
  obtain ⟨_, ⟨pulled, after⟩, ran⟩ := step _ one rfl count
  exact ⟨pulled, after, ran, live.ran (tcp_pull_reports_ran p.storage.tcpLayer.rows ran)⟩

#print axioms TcpTableLive.host_call
#print axioms TcpTableLive.open_active
#print axioms TcpTableLive.settle
#print axioms TcpTableLive.pull_reports

end StackGlue.Poll
