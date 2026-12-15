import StackProofs.Top.Glue.PollClosingSweep
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! Discharge the closing-sweep `Tcp.settle` hook (`PollClosingSweep.tcp_settle_steps_reaches`,
`PollClosingSweep.finish_egress_poll_reaches`, and
`PollHistoryComposition.public_poll_history_of_live_receipts`) unconditionally
against the joined chain API using `TcpLayerTopJoin.tcpHostApiWithSettleOn`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev udpTakesOf (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    udpMem

/-- The joined chain API with TCP's settle-extended host API (`tcpHostApiWithSettleOn`)
paired with any UDP API `udpApi`. -/
abbrev pollSettleApi
    (tcp : sockets.TcpMemory TM TE B G C O) (deviceMtu : U32)
    {QU AU : Type} (udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU) :
    Api Layers (layer.Either TcpLayerTopJoin.TcpSettleCall QU)
      (layer.Either TcpLayerTopJoin.TcpSettleAnswer AU) :=
  chainApi (pairApi (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu) udpApi)

/-- Any active `Tcp.settle` step lifts directly to a single `Reach.call` step in
`PollReach` over `pollSettleApi`. Matches the exact `settleCall` premise of
`tcp_settle_steps_reaches`, `finish_egress_poll_reaches`, and
`public_poll_history_of_live_receipts`. -/
theorem tcp_settle_reaches_joined
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial : Layers}
    (j : Layers) (at_ : Usize) (nextHost : fictionet_layer_tcp.Tcp TM B G C O)
    (_prior : PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) initial j)
    (step : fictionet_layer_tcp.Tcp.settle Tcp j.upper.first at_ = ok (true, nextHost)) :
    PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) j
      { j with upper := { j.upper with first := nextHost } } := by
  refine Reach.call (now := 0#u64) (q := .First (.inr (.inl at_))) (x := .First (.inr (.inl true)))
    Reach.start trivial ?_
  simp [pollSettleApi, chainApi, pairApi, step]

/-- Lift a finite `TcpSettleSteps` sequence directly into `PollReach` over
`pollSettleApi` with zero remaining settle hooks. -/
theorem tcp_settle_steps_reaches_settle
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {settled : List Usize}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (prior : PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) initial joined)
    (steps : TcpSettleSteps Tcp joined.upper.first settled nextTcp) :
    PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) joined
      { joined with upper := { joined.upper with first := nextTcp } } :=
  tcp_settle_steps_reaches prior steps tcp_settle_reaches_joined

/-- General closing sweep receipt for `sockets.upper.SocketSet.finish_egress_poll`
over `pollSettleApi`: discharges `settleCall` unconditionally via
`tcp_settle_reaches_joined`, leaving only the network-idle and UDP-pull hooks
when closing reports are owed. -/
theorem finish_egress_poll_reaches_settle
    {QU AU : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) QU AU}
    {deviceMtu : U32} {initial joined : Layers} {mid out : State}
    {control : Control} {swept : Bool}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) initial joined)
    (related : RelatedByRows rowOps mid.ifaceState mid.sockets control joined)
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets))
    (ifaceEq : mid.ifaceState = out.ifaceState)
    (networkIdle : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      (networkTakes R MB).pull joined.lower mid.sockets.tcp.now = ok (.Nothing, joined.lower))
    (udpNoop : mid.sockets.tcp.touched = true → mid.sockets.tcp.pending = true →
      mid.sockets.tcp.host.reports_owed = true →
      ∃ p, (udpTakesOf Udp).pull joined.upper.second mid.sockets.tcp.now = ok (p, joined.upper.second)) :
    ∃ final,
      PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) initial final ∧
      PollReach tcp udp (pollSettleApi tcp deviceMtu udpApi) joined final ∧
      RelatedByRows rowOps out.ifaceState out.sockets control final ∧
      ClosingSweepBookkeeping tcp mid.sockets swept out.sockets :=
  finish_egress_poll_reaches rowsLaw run related sweep ifaceEq networkIdle udpNoop
    tcp_settle_reaches_joined

#print axioms tcp_settle_reaches_joined
#print axioms tcp_settle_steps_reaches_settle
#print axioms finish_egress_poll_reaches_settle

end StackGlue.Poll
