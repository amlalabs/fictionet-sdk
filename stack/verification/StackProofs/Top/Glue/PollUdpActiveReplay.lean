import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollUdpTcpFrame

/-! Match a UDP send or retry when the native scheduler skips TCP but the
joined pair first reads a quiet TCP row table. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Use the quiet TCP table to match the UDP operation, then restore the
actual skipped TCP table in the native observation. Both versions have
the same UDP and device calls. -/
theorem udp_active_step_with_skipped_tcp
    {isIp : Bool} {before : Point} {ready out : State} {went : iface.Went} {written : C}
    (active : went ≠ .Nothing)
    (rows : RowsAgree TcpRows ready.sockets.tcp.host.rows written)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets =
      ok (went, out.toTuple))
    (matched : ∀ {replayed : State},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev
        { ready.sockets with tcp := { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } } } =
        ok (went, replayed.toTuple) →
      ∃ control joined frames,
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined went frames
          replayed.ifaceState replayed.dev replayed.sockets control joined) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  have stepEq := step
  dsimp only [EgressState.toTuple] at stepEq
  have tcpEq := udp_step_tcp_eq isIp stepEq
  let replayed : State := { out with sockets := { out.sockets with
    tcp := { out.sockets.tcp with host := { out.sockets.tcp.host with rows := written } } } }
  have replayedStep : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev
        { ready.sockets with tcp := { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } } } =
        ok (went, replayed.toTuple) := by
    simpa only [replayed, EgressState.toTuple, tcpEq] using
      udp_step_with_tcp isIp stepEq
        { ready.sockets.tcp with host := { ready.sockets.tcp.host with rows := written } }
  obtain ⟨control, joined, frames, replay⟩ := matched replayedStep
  have writtenBack : RowsAgree TcpRows replayed.sockets.tcp.host.rows out.sockets.tcp.host.rows := by
    simpa only [replayed, tcpEq] using rows.symm
  exact ⟨control, joined, frames, replay.withNativeTcpRows active (RowsAgree.refl _ _) writtenBack⟩

#print axioms udp_active_step_with_skipped_tcp

end StackGlue.Poll
