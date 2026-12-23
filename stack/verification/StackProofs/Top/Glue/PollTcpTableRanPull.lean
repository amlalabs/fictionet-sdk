import StackProofs.Top.Glue.PollTcpTableRan

/-! # `pull_reports` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem pull_steps_ran {now : U64} {host last : Tcp TM B G C O} {reports}
    (steps : TcpPullSteps TcpMem now host reports last) :
    ∃ calls, TcpHostRan TcpMem laws mtu opens (tcpAtMtu host mtu) calls (tcpAtMtu last mtu) := by
  induction steps with
  | nil host => exact ⟨[], .nil _⟩
  | @cons _ _ _ report _ pull _ ih =>
    obtain ⟨calls, ran⟩ := ih
    have ignores := tcp_pull_ignores_mtu (mem := TcpMem) now
    refine ⟨_, .call (now := now) (question := .inr (.inr ())) (answer := .inr (.inr report)) trivial trivial ?_ ran⟩
    dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
    have again := ignores.at pull mtu
    rw [again, Std.bind_ok, Std.uncurry_apply_pair]

private theorem TcpPullSteps.keeps_mtu {now : U64} {host last : Tcp TM B G C O} {reports}
    (steps : TcpPullSteps TcpMem now host reports last) : last.device_mtu = host.device_mtu := by
  induction steps with
  | nil _ => rfl
  | cons pull _ ih => exact ih.trans ((tcp_pull_ignores_mtu (mem := TcpMem) now).keeps pull)

/-- `pull_reports` takes the reports one by one. -/
theorem tcp_pull_reports_ran (law : RowsLawful TcpRows)
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) : TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨rows, reports, steps, agree, _⟩ := tcp_pull_reports_rows law (Machines.Storage.RowsAgree.refl _ ts.host.rows) run
  obtain ⟨calls, ran⟩ := pull_steps_ran (laws := laws) (mtu := mtu) (opens := opens) steps
  exact ⟨⟨calls ++ [], ran.trans (.rows (rows := ts'.host.rows) agree (.nil _))⟩, .inl steps.keeps_mtu⟩

theorem tcp_pull_reports_keeps_mtu (law : RowsLawful TcpRows)
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu := by
  obtain ⟨_, _, steps, _⟩ := tcp_pull_reports_rows law (Machines.Storage.RowsAgree.refl _ ts.host.rows) run
  exact steps.keeps_mtu

end StackGlue.Poll
