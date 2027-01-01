import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollTcpHostRanRelated
import StackProofs.Top.Glue.PollTcpTableRanGiveBack
import StackProofs.Top.Glue.PollTcpTableRanPull
import TcpLayer.Top.Calls.PullsEnd
import TcpLayer.Top.Calls.RowMemory
import TcpLayer.Top.Wake.TextTimed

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

/-- What returns at the interface's device MTU returns at the host's own, where the run does not read it. -/
theorem returns_at_own_mtu {TM B G C O α : Type} {run : Tcp TM B G C O → Result (α × Tcp TM B G C O)}
    {mem : memory.Memory TM B G C O} (any : TcpTop.AnyMtu mem run) {host : Tcp TM B G C O} {mtu : U32}
    (returns : ∃ r, run (tcpAtMtu host mtu) = ok r) : ∃ answer next, run host = ok (answer, next) := by
  obtain ⟨_, ran⟩ := returns
  rw [any_mtu_same any] at ran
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
  refine returns_at_own_mtu (TcpTop.host_call_any_mtu now call passive) (host_of_api written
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

/-- TCP answers whether a row takes memory that has the places it is said to have. -/
theorem TcpTableLive.refit (live : TcpTableLive p m one) (at_ : Usize) {given : memory.RowMemory p.B p.G}
    {places : TcpProtoSpec.HostCalls.RowPlaces}
    (has : TcpProtoSpec.HostCalls.MemoryHas p.tcp.fictionet_layer_tcpmemoryMemoryInst given.receive given.send given.early
      given.scoreboard places) :
    ∃ did next, Tcp.refit p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ given = ok (did, next) := by
  refine returns_at_own_mtu (mtu := m.base.mtu)
    (TcpTop.settleWith_any_mtu (memoryOf := fun _ => some given) at_ (some places)) ?_
  obtain ⟨_, ran⟩ := api_returns (fun _ => some given) live 0#u64 (.inr (.inl (at_, some places))) ⟨given, rfl, has⟩
  obtain ⟨_, own, _⟩ := Library.bind_ok_inv ran
  exact ⟨_, own⟩

/-- A row gives back what it needs no more. -/
theorem TcpTableLive.give_back (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ next, StackEffect.TcpGaveBack p.tcp one.host at_ next := by
  obtain ⟨atOpen, whether⟩ := p.storage.tcpMemory.atOpen
  cases atOpen with
  | false => exact ⟨_, .keeps whether⟩
  | true =>
    obtain ⟨has, asked, -⟩ := TcpTop.has_memory_answers p.storage.tcpLayer one.host at_
    cases has with
    | false => exact ⟨_, .bare whether asked⟩
    | true =>
      obtain ⟨_, _, given, -, sized, always⟩ := p.storage.tcpMemory.rowMemory one.host.rows .NONE
      obtain ⟨some_, rfl⟩ := always whether rfl
      obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp some_
      obtain ⟨_, _, refit⟩ := live.refit at_ (sized _ rfl)
      exact ⟨_, .offers whether asked (.fits given refit)⟩

/-- A row settles, or is refused to. -/
theorem TcpTableLive.settle (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ settled next, StackEffect.TcpSettled p.tcp one.host at_ settled next := by
  obtain ⟨mid, back⟩ := live.give_back at_
  obtain ⟨_, -, calls⟩ := back.calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) (opens := fun _ => True)
    p.storage.tcpMemory trivial
  obtain ⟨_, _, run⟩ := returns_at_own_mtu (mtu := m.base.mtu)
    (TcpTop.settleWith_any_mtu (memoryOf := fun _ => none) at_ none) (by
      obtain ⟨_, ran⟩ := api_returns (fun _ => none) (live.ran calls.ran) 0#u64 (.inr (.inl (at_, none))) trivial
      obtain ⟨_, own, _⟩ := Library.bind_ok_inv ran
      exact ⟨_, own⟩)
  exact ⟨_, _, back, run⟩

/-- The table has a number of rows. -/
theorem TcpTableLive.count (live : TcpTableLive p m one) : ∃ n, layer.Rows.count
    p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows = ok n :=
  let ⟨_, _, rel⟩ := live
  TcpTop.rows_counted (s := tcpAtMtu one.host m.base.mtu) rel

/-- The reports are taken one by one until none is left. -/
theorem TcpTableLive.pull_reports (live : TcpTableLive p m one) (now : U64) :
    ∃ pulled after, sockets.tcp.TcpSockets.pull_reports p.tcp one now = ok (pulled, after) ∧ TcpTableLive p m after := by
  obtain ⟨_, _, rel⟩ := id live
  have step : ∀ host, TcpTop.PullsEnd p.tcp.fictionet_layer_tcpmemoryMemoryInst now host → ∀ table : p.TcpTable,
      tcpAtMtu table.host m.base.mtu = host → ∃ last, StackEffect.ReportsTaken p.tcp now table last := by
    intro _ ends
    induction ends with
    | last read =>
      rintro table rfl
      obtain ⟨⟨_, _⟩, own, same⟩ := Library.bind_ok_inv ((any_mtu_same (TcpTop.pull_any_mtu now) _ _).symm.trans read)
      cases Library.ok_inj same
      exact ⟨_, .last (StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, own, rfl, rfl⟩)⟩
    | @more _ _ notice read _ ih =>
      rintro table rfl
      obtain ⟨⟨_, next⟩, own, same⟩ := Library.bind_ok_inv ((any_mtu_same (TcpTop.pull_any_mtu now) _ _).symm.trans read)
      cases Library.ok_inj same
      obtain ⟨taken, one_, host⟩ : ∃ taken, sockets.tcp.TcpSockets.pull_one p.tcp table now = ok (true, taken) ∧
          taken.host = next := by
        cases notice with
        | Readable | Refused => exact ⟨_, StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, own, rfl, rfl⟩, rfl⟩
        | Report report =>
          obtain ⟨es, back, _, lent, _⟩ := p.storage.tcpEntries table.entries
          exact ⟨_, StackEffect.tcpSockets_pull_one_iff.mpr
            ⟨_, _, own, rfl, StackEffect.tcpSockets_keep_report_iff.mpr ⟨es, back, lent, rfl⟩⟩, rfl⟩
      obtain ⟨last, rest⟩ := ih taken (by rw [host])
      exact ⟨last, .more one_ rest⟩
  obtain ⟨after, taken⟩ := step _ (TcpTop.pulls_end rel now) one rfl
  obtain ⟨pulled, ran⟩ : ∃ pulled, sockets.tcp.TcpSockets.pull_reports p.tcp one now = ok (pulled, after) := by
    cases taken with
    | last none_ => exact ⟨_, StackEffect.tcpSockets_pull_reports_iff.mpr (.inl ⟨rfl, none_⟩)⟩
    | more one_ rest => exact ⟨_, StackEffect.tcpSockets_pull_reports_iff.mpr (.inr ⟨rfl, _, one_, rest⟩)⟩
  exact ⟨pulled, after, ran, live.hostRan (opens := fun _ => True) (tcp_pull_reports_host_ran ran)⟩

end StackGlue.Poll
