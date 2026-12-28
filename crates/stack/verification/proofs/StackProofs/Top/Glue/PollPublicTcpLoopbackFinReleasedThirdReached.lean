import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedAck
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdReleasedPoll
import StackProofs.Lemmas.StandardMessages

/-! # The actual third close poll on the same released table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The native client ACK and released table determine the entire third
public poll and its reverse FIN sent row. -/
theorem LoopbackReleasedFirstAck.thirdPoll
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server} {spareEntry : Option sockets.TcpEntry}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released spareEntry) :
    let serverRow := loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)
    let clientRow : LoopbackTcpRow := { ack.after with owes := false }
    ∃ result : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
        serverRow clientRow extra,
      LoopbackFinSentReadback serverRow result.sent := by
  let closed := released.release.released
  let serverRow := loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)
  let clientOwes : LoopbackTcpRow := { ack.after with owes := true }
  let clientRow : LoopbackTcpRow := { ack.after with owes := false }
  let receivedHost : AppVecTcpHost := { closed.tcp.host with
    rows := loopbackTcpRowsOf serverRow clientOwes extra
    reports_owed := closed.tcp.host.reports_owed || clientOwes.reports.pending
    flows := ack.flows }
  let planningHost : AppVecTcpHost := { receivedHost with rows := loopbackTcpRowsOf serverRow clientRow extra }
  have clock : receivedHost.clock = 0#u64 := by
    change closed.tcp.host.clock = _
    rw [released.release.host]
    exact two.second.clock
  have micros : receivedHost.micros = 0#u64 := by
    change closed.tcp.host.micros = _
    rw [released.release.host]
    exact two.second.hostMicros
  have turn : receivedHost.turn = 1#usize := by
    change closed.tcp.host.turn = _
    rw [released.release.host]
    exact two.second.hostTurn
  have owed : receivedHost.owed_len = 0#usize := by
    change closed.tcp.host.owed_len = _
    rw [released.release.host]
    exact two.second.owed
  have deferred : receivedHost.deferred_mask = 0#u8 := by
    change closed.tcp.host.deferred_mask = _
    rw [released.release.host]
    exact two.second.deferred
  have reports : receivedHost.reports_owed = false := by
    change (closed.tcp.host.reports_owed || ack.after.reports.pending) = false
    rw [released.release.host]
    change (two.second.socketsAfter.tcp.host.reports_owed || ack.after.reports.pending) = false
    rw [two.second.reports, ack.readback.noReports]
    rfl
  have quiet := ack.readback.quiet
  have owedQuiet : LoopbackFinWaitTwoQuietFields clientOwes :=
    ⟨quiet.state, quiet.sent, quiet.empty, quiet.drained, quiet.past, quiet.ack,
      quiet.resend, quiet.keepAlive, quiet.noPathRetry, quiet.warm, quiet.reset, quiet.wake, quiet.now⟩
  have normalize := loopback_fin_ack_prepare_normalize receivedHost serverRow clientOwes extra rfl
    clock rfl owed deferred turn owedQuiet
  have udp : closed.udp = echo.fifth.socketsAfter.udp :=
    released.release.udp.trans (two.second.udp.trans two.first.udp)
  exact bare_ip_loopback_tcp_third_released_poll_with_readback two.second released.release
    fixture.plan.entries fixture.plan.spareShape (by rw [fixture.plan.clientNamed]; intro impossible; cases impossible)
    fixture.plan.spareLive fixture.plan.ready receivedHost clientRow ack.ingress
    planningHost normalize rfl clock turn owed deferred reports reports rfl micros rfl
    ack.readback.quiet.wake rfl echo.spareQuiet fixture.plan.retransmit fixture.plan.timeWait
    fixture.plan.idle fixture.plan.rto
    ((congrArg (fun u => u.udp.send_error) udp).trans echo.finalUdpErr)
    ((congrArg (fun u => u.count) udp).trans echo.finalUdpCount)

#print axioms LoopbackReleasedFirstAck.thirdPoll

end StackGlue.Poll
