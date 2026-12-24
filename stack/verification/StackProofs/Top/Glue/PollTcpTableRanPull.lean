import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Effect.Sockets.TcpPullReports

/-! # `pull_reports` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable (tcp) in
/-- The host calls of `pull_reports`, read off the loop's own end test: one "take a report" for each
`pull_one` the loop ran, each with what the host gave; the last is the one that gave nothing. -/
def tcpPullCalls (now : U64) (ts : TcpSocks) : Result (List (TcpSettleCall × TcpSettleAnswer)) := do
  let pulled ←
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      TcpMem ts.host now
  let one ← sockets.tcp.TcpSockets.pull_one tcp ts now
  if one.1 then do
    let rest ← tcpPullCalls now one.2
    ok ((.inr (.inr ()), .inr (.inr pulled.1)) :: rest)
  else ok [(.inr (.inr ()), .inr (.inr pulled.1))]
partial_fixpoint

/-- The loop makes the host calls `tcpPullCalls` names. -/
theorem tcp_reports_taken_calls {now : U64} {ts ts' : TcpSocks} (taken : StackEffect.ReportsTaken tcp now ts ts') :
    ∃ calls, tcpPullCalls tcp now ts = ok calls ∧
      TcpHostRan TcpMem laws mtu opens timed now (tcpAtMtu ts.host mtu) calls (tcpAtMtu ts'.host mtu) ∧
      ts'.host.device_mtu = ts.host.device_mtu := by
  have ignores := tcp_pull_ignores_mtu (mem := TcpMem) now
  induction taken with
  | @last s b none_ =>
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp none_
    cases pulled with
    | Taken => obtain ⟨no, _⟩ := shape; cases no
    | Up notice => cases notice <;> (obtain ⟨no, _⟩ := shape; cases no)
    | Nothing =>
      obtain ⟨_, rfl⟩ := shape
      refine ⟨[(.inr (.inr ()), .inr (.inr .Nothing))], ?_,
        .call (question := .inr (.inr ())) (answer := .inr (.inr .Nothing)) trivial trivial ?_ (.nil _),
        ignores.keeps pull⟩
      · unfold tcpPullCalls
        simp only [pull, none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
        rw [ignores.at pull mtu, Std.bind_ok, Std.uncurry_apply_pair]
  | @more s mid b one rest ih =>
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    have left : mid.host = host := by
      cases pulled with
      | Nothing => obtain ⟨no, _⟩ := shape; cases no
      | Taken => obtain ⟨_, rfl⟩ := shape; rfl
      | Up notice =>
        cases notice with
        | Readable _ => obtain ⟨_, rfl⟩ := shape; rfl
        | Refused _ => obtain ⟨_, rfl⟩ := shape; rfl
        | Report told =>
          obtain ⟨_, kept⟩ := shape
          obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp kept
          rfl
    obtain ⟨calls, named, ran, kept⟩ := ih
    rw [left] at ran kept
    refine ⟨(.inr (.inr ()), .inr (.inr pulled)) :: calls, ?_,
      .call (question := .inr (.inr ())) (answer := .inr (.inr pulled)) trivial trivial ?_ ran,
      kept.trans (ignores.keeps pull)⟩
    · unfold tcpPullCalls
      simp only [pull, one, Std.bind_ok, ↓reduceIte, named]
    · dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
      rw [ignores.at pull mtu, Std.bind_ok, Std.uncurry_apply_pair]

/-- `pull_reports` makes the host calls `tcpPullCalls` names. -/
theorem tcp_pull_reports_calls {ts ts' : TcpSocks} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts ts.now = ok (pulled, ts')) :
    ∃ calls, tcpPullCalls tcp ts.now ts = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' :=
  let ⟨calls, named, ran, kept⟩ :=
    tcp_reports_taken_calls (laws := laws) (mtu := mtu) (StackEffect.tcpSockets_pull_reports_taken run)
  ⟨calls, named, ran, .inl kept, ((StackEffect.Kept.pull_reports_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock⟩

#print axioms tcp_pull_reports_calls

/-- The same at any time `now`, not only the clock of the table: the calls alone. -/
theorem tcp_pull_reports_host_ran {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ∃ calls, TcpHostRan TcpMem laws mtu opens timed now (tcpAtMtu ts.host mtu) calls (tcpAtMtu ts'.host mtu) :=
  let ⟨calls, _, ran, _⟩ := tcp_reports_taken_calls (StackEffect.tcpSockets_pull_reports_taken run)
  ⟨calls, ran⟩

private theorem TcpPullSteps.keeps_mtu {now : U64} {host last : Tcp TM B G C O} {reports}
    (steps : TcpPullSteps TcpMem now host reports last) : last.device_mtu = host.device_mtu := by
  induction steps with
  | nil _ => rfl
  | cons pull _ ih => exact ih.trans ((tcp_pull_ignores_mtu (mem := TcpMem) now).keeps pull)

theorem tcp_pull_reports_keeps_mtu (law : RowsLawful TcpRows)
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu := by
  obtain ⟨_, _, steps, _⟩ := tcp_pull_reports_rows law (Machines.Storage.RowsAgree.refl _ ts.host.rows) run
  exact steps.keeps_mtu

end StackGlue.Poll
