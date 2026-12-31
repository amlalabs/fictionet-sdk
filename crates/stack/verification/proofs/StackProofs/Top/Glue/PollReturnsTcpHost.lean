import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollTcpHostRanRelated
import StackProofs.Top.Glue.PollTcpTableRanPull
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
    TcpTableLive p m before.sockets.tcp := ⟨_, _, reached.tcp.1⟩

variable {m : PublicModel p} {one two : p.TcpTable}

theorem TcpTableLive.hostRan (live : TcpTableLive p m one) {opens : Usize → Prop} {now : U64}
    (ran : ∃ calls, TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.mtu opens now
      (tcpAtMtu one.host m.base.mtu) calls (tcpAtMtu two.host m.base.mtu)) : TcpTableLive p m two := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, calls⟩ := ran
  obtain ⟨_, after⟩ := calls.related rel
  exact ⟨_, _, after⟩

theorem TcpTableLive.ran (live : TcpTableLive p m one) {opens : Usize → Prop}
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens one two) : TcpTableLive p m two :=
  live.hostRan ran.1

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
private theorem api_returns (memoryOf) (live : TcpTableLive p m one) (now : U64) (question : TcpLayerTopJoin.TcpSettleCall)
    (admitted : (TcpLayerTopJoin.tcpHostApiWithSettleOn p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf m.base.mtu).admits
      (tcpAtMtu one.host m.base.mtu) question) :
    ∃ r, (TcpLayerTopJoin.tcpHostApiWithSettleOn p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf m.base.mtu).call
      (tcpAtMtu one.host m.base.mtu) now question = ok r := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, _, _, ran, _⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.call now question admitted rel
  exact ⟨_, ran⟩

private theorem host_of_api {TM B G C O : Type} {mem : memory.Memory TM B G C O} {mtu : U32} {host : Tcp TM B G C O}
    {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall} {octets : Slice U8}
    (written : ∀ nm n u, call ≠ .SendWritten nm n u)
    (returns : ∃ r, (TcpLayerTopJoin.tcpHostApiWithSettleOn mem (fun _ => none) mtu).call host now (.inl (call, octets)) = ok r) :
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
    (api_returns _ live now (.inl (call, tcpNoOctets)) ?_))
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
    (api_returns _ live now (.inl (.OpenActive row here port there remote, tcpNoOctets)) (by
      show TcpProtoSpec.HostCalls.tcpAdmits m.base.mtu (.OpenActive row here port there remote, tcpNoOctets)
      unfold TcpProtoSpec.HostCalls.tcpAdmits
      cases here <;> cases there <;> first | trivial | exact v6 _ rfl))
  rw [own] at ran
  exact ⟨answer, next, ran⟩

/-- A row settles, or is refused to. -/
theorem TcpTableLive.settle (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ settled next, StackEffect.TcpSettled p.tcp one.host at_ settled next := by
  obtain ⟨_, memoryOf, _, sized, is⟩ := StackEffect.tcpSettled_iff p.storage.tcpMemory one.host
  simp only [is]
  refine returns_at_own_mtu (mtu := m.base.mtu) (tcp_settleWith_ignores_mtu at_ _) ?_
  obtain ⟨_, ran⟩ := api_returns memoryOf live 0#u64 (.inr (.inl (at_, _))) sized
  obtain ⟨_, own, _⟩ := Library.bind_ok_inv ran
  exact ⟨_, own⟩

/-- TCP answers whether a row takes memory that has the places it is said to have. -/
theorem TcpTableLive.refit (live : TcpTableLive p m one) (at_ : Usize) {given : memory.RowMemory p.B p.G}
    {places : TcpProtoSpec.HostCalls.RowPlaces}
    (has : TcpProtoSpec.HostCalls.MemoryHas p.tcp.fictionet_layer_tcpmemoryMemoryInst given.receive given.send given.early
      given.scoreboard places) :
    ∃ did next, Tcp.refit p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ given = ok (did, next) := by
  refine returns_at_own_mtu (mtu := m.base.mtu)
    (tcp_settleWith_ignores_mtu (memoryOf := fun _ => some given) at_ (some places)) ?_
  obtain ⟨_, ran⟩ := api_returns (fun _ => some given) live 0#u64 (.inr (.inl (at_, some places))) ⟨given, rfl, has⟩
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
      ∃ last, StackEffect.ReportsTaken p.tcp now table last := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | _ rank ih =>
      intro table same counted
      obtain ⟨report, next, read, counted', ⟨rfl, _⟩ | ⟨notice, rfl, fewer⟩⟩ :=
        TcpLayerTopClosePull.takes_pull_report_progress p.tcp.fictionet_layer_tcpmemoryMemoryInst
          p.storage.tcpLayer.rows table.host now counted
      · exact ⟨_, .last (StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, read, rfl, rfl⟩)⟩
      · obtain ⟨taken, one_, host⟩ : ∃ taken, sockets.tcp.TcpSockets.pull_one p.tcp table now = ok (true, taken) ∧
            taken.host = next := by
          cases notice with
          | Readable | Refused => exact ⟨_, StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, read, rfl, rfl⟩, rfl⟩
          | Report report =>
            obtain ⟨es, back, _, lent, _⟩ := p.storage.tcpEntries table.entries
            exact ⟨_, StackEffect.tcpSockets_pull_one_iff.mpr
              ⟨_, _, read, rfl, StackEffect.tcpSockets_keep_report_iff.mpr ⟨es, back, lent, rfl⟩⟩, rfl⟩
        obtain ⟨last, rest⟩ := ih _ (by rw [← same]; exact host ▸ fewer) taken rfl (host ▸ counted')
        exact ⟨last, .more one_ rest⟩
  obtain ⟨after, taken⟩ := step _ one rfl count
  obtain ⟨pulled, ran⟩ : ∃ pulled, sockets.tcp.TcpSockets.pull_reports p.tcp one now = ok (pulled, after) := by
    cases taken with
    | last none_ => exact ⟨_, StackEffect.tcpSockets_pull_reports_iff.mpr (.inl ⟨rfl, none_⟩)⟩
    | more one_ rest => exact ⟨_, StackEffect.tcpSockets_pull_reports_iff.mpr (.inr ⟨rfl, _, one_, rest⟩)⟩
  exact ⟨pulled, after, ran, live.hostRan (opens := fun _ => True) (tcp_pull_reports_host_ran ran)⟩

#print axioms TcpTableLive.host_call
#print axioms TcpTableLive.open_active
#print axioms TcpTableLive.settle
#print axioms TcpTableLive.pull_reports

end StackGlue.Poll
