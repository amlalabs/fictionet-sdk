import StackProofs.Top.Glue.PollSettleReach
import TcpLayer.Top.Join.ReportPullReadback
import LayerJoin.ChainIdle

/-! Closing the native TCP sweep through the joined API. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpLayerTopJoin

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The interface chain addresses the closing operations to the TCP half of
the transport pair. -/
abbrev pollTcpCallsApi
    (tcp : sockets.TcpMemory TM TE B G C O) (deviceMtu : U32)
    {QU AU : Type} (udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU) :
    Api Layers (layer.Either TcpSettleCall QU) (layer.Either TcpSettleAnswer AU) :=
  pollSettleApi tcp deviceMtu udpApi

/-- Closing operations retain the same transport addresses when the
scheduler has recorded an idle lower prepare. -/
abbrev pollTcpCallsWithIdle
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32)
    {QU AU : Type} (udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU) :
    Api Layers (Sum (layer.Either TcpSettleCall QU) ChainScheduleCall)
      (Sum (layer.Either TcpSettleAnswer AU) Bool) :=
  chainScheduleApi (StackDriven.Prepare.networkTakes R MB)
    (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (pollTcpCallsApi tcp deviceMtu udpApi)

/-- A native report pull changes exactly the TCP state in the join. -/
theorem tcp_report_pull_reaches_joined
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {joined : Layers} {now : U64}
    {next : fictionet_layer_tcp.Tcp TM B G C O} {report : _}
    (read : (tcpTakesOf Tcp).pull joined.upper.first now = ok (report, next)) :
    PollReach tcp udp (pollTcpCallsApi tcp deviceMtu udpApi) joined
      { joined with upper := { joined.upper with first := next } } := by
  refine Reach.call (now := now) (q := .First (.inr (.inr ()))) (x := .First (.inr (.inr report)))
    Reach.start trivial ?_
  dsimp only [tcpTakesOf] at read
  simp [pollTcpCallsApi, pollSettleApi, chainApi, pairApi, read]

/-- A finite native report drain replays all TCP writes, including the
last empty pull that clears the owed-report flag. -/
theorem tcp_report_pulls_reach_joined
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {joined : Layers} {now : U64}
    {next : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps Tcp now joined.upper.first reports next) :
    PollReach tcp udp (pollTcpCallsApi tcp deviceMtu udpApi) joined
      { joined with upper := { joined.upper with first := next } } := by
  generalize origin : joined.upper.first = start at steps
  induction steps generalizing joined with
  | nil _ => cases origin; exact Reach.start
  | @cons _ mid _ _ _ read _ ih =>
    cases origin
    let middle : Layers := { joined with upper := { joined.upper with first := mid } }
    exact PollReach.append (tcp_report_pull_reaches_joined read) (ih (joined := middle) rfl)

/-- The native closing sweep replays both the report drain and the slot
settlements through their addressed TCP calls. -/
theorem finish_egress_poll_reaches_with_tcp_calls
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {mid out : State}
    {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp (pollTcpCallsApi tcp deviceMtu udpApi) initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ final,
      PollReach tcp udp (pollTcpCallsApi tcp deviceMtu udpApi) initial final ∧
      PollReach tcp udp (pollTcpCallsApi tcp deviceMtu udpApi) joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
  refine finish_egress_poll_reaches_of_tcp_calls rowsLaw run related sweep ifaceEq ?_ ?_
  · intro _ _ _ _ steps _
    exact tcp_report_pulls_reach_joined steps
  · exact tcp_settle_reaches_joined

/-- The actual closing report pulls and settlement replay in an API that embeds the scheduler. -/
theorem finish_egress_poll_reaches_with_lifted_calls
    {QU AU Q A : Type} {api : Api Layers Q A} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {mid out : State}
    {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (embed : ∀ {before after}, PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi)
      before after → PollReach tcp udp api before after)
    (run : PollReach tcp udp api initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ final,
      PollReach tcp udp api initial final ∧
      PollReach tcp udp api joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets := by
  obtain ⟨final, _, closing, kept, book⟩ :=
    finish_egress_poll_reaches_with_tcp_calls (deviceMtu := deviceMtu) (udpApi := udpApi)
      rowsLaw (initial := joined) Reach.start related sweep ifaceEq
  have steps : PollReach tcp udp api joined final :=
    embed closing.withScheduleCalls
  exact ⟨final, run.append steps, steps, kept, book⟩

theorem finish_egress_poll_reaches_with_idle_lower
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {mid out : State}
    {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState) :
    ∃ final,
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) initial final ∧
      PollReach tcp udp (pollTcpCallsWithIdle tcp udp deviceMtu udpApi) joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets :=
  finish_egress_poll_reaches_with_lifted_calls rowsLaw (fun trace => trace) run related sweep ifaceEq

#print axioms tcp_report_pull_reaches_joined
#print axioms tcp_report_pulls_reach_joined
#print axioms finish_egress_poll_reaches_with_tcp_calls
#print axioms finish_egress_poll_reaches_with_lifted_calls
#print axioms finish_egress_poll_reaches_with_idle_lower

end StackGlue.Poll
