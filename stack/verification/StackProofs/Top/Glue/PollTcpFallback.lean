import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! # Idle TCP fallback on UDP's turn

When TCP, UDP, and the lower chain are quiet, the fallback completes a joined prepare with the
exact writebacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ifacePrepare)
open StackGlue (tcpLayer udpLayer)
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Idle TCP fallback (`Went.Nothing`): both transports and the lower chain
are quiet, completing a single full joined quiet prepare (`nothingJoined`) with
exact lower, idle-UDP, and idle-TCP writebacks and `PollReach` advancement. -/
theorem tcp_nothing_fallback (isIp : Bool)
    {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (rowsLaw : RowsLawful rowOps)
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (tcpIdle : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (none, nextTcp))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    let control' : Control :=
      { before.control with networkPending := networkPending, transportPending := .Nothing }
    ∃ joined,
      went = .Nothing ∧
      ifacePrepare Tcp Udp R MB before.joined before.concrete.ifaceState.stack.last_now =
        ok (none, joined) ∧
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went []
        out.ifaceState out.dev out.sockets control' joined := by
  intro control'
  have ran := tcp_step_nothing_eq driver tcp udp isIp nativeStart.ifaceState nativeStart.sockets
    now nativeStart.dev nextTcp tcpIdle
  rcases out with ⟨sOut, devOut, setOut⟩
  have eq := Library.ok_inj (ran.symm.trans returned)
  simp only [EgressState.toTuple, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have lowerIdle : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩) := by
    have hLower : before.joined.lower =
        (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower := by
      rw [prep.beforeRelated.2]; rfl
    rw [hLower, ← prep.clockEq]
    exact prep.quiet
  have tcpIdleBefore : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, nextTcp) := by
    simpa only [prep.tcpSame, prep.clockEq] using tcpIdle
  have udpIdleBefore : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, idleUdp) := by
    simpa only [prep.clockEq] using prep.udpIdle
  let afterPt : Point :=
    ⟨⟨nativeStart.ifaceState, nativeStart.dev,
      { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := nextTcp } }⟩,
     control', before.joined⟩
  obtain ⟨joined, hPrep, hPostRel⟩ := egress_complete_idle_pair (after := afterPt) rowsLaw
    prep.beforeRelated lowerIdle prep.turnEq tcpIdleBefore
    (by change (udpLayer Udp).prepare before.concrete.sockets.udp.udp
          before.concrete.ifaceState.stack.last_now = ok (none, nativeStart.sockets.udp.udp)
        rw [prep.udpWrite]; exact udpIdleBefore)
  refine ⟨joined, rfl, hPrep, ?_⟩
  rw [prep.deviceEq]
  exact .nothingJoined prep.beforeRelated hPrep hPostRel rfl

end StackGlue.Poll
