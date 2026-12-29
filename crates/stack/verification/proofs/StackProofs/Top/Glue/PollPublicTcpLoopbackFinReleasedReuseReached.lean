import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedFourthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedTerminal
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedLastAckPull
import StackProofs.Lemmas.StandardMessages

/-! Bind the final close poll and native slot reuse to the reached socket table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The original server release and fourth poll determine the terminal
Leaving slot, its generation and the unchanged client and spare entries. -/
theorem LoopbackReleasedFirstAck.finishClose
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent (spare.map Prod.fst) client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released (spare.map Prod.snd))
    (third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { ack.after with owes := false }
      (spare.map Prod.fst))
    {receiver : LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll third.ifcAfter third.socketsAfter third.frame third.sent receiver (spare.map Prod.fst))
    (last : LoopbackReleasedLastAckPull fourth)
    (serverTagLive : server.tag ≠ 0#u64)
    (spareReports : ∀ row, spare.map Prod.fst = some row → row.reports.pending = false) :
    let clientRow := loopbackPureAckSentRow receiver
    let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf last.closed clientRow (spare.map Prod.fst), reports_owed := true, flows := last.flows }
    let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
    let pulled := loopbackNormalReportPulledSockets received last.closed clientRow (spare.map Prod.fst)
    ∃ start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput pulled) server client spare,
      Nonempty (LoopbackTcpFifthCloseReuse fourth.ifcAfter fourth.socketsAfter pulled
        fourth.frame server client spare start) := by
  have entries := (congrArg (·.val) (fourth.entries.trans third.entries)).trans fixture.plan.entries
  have count : fourth.socketsAfter.tcp.count.val = 1 + spare.toList.length := by
    rw [fourth.count, third.count, fixture.count]
    cases spare <;> rfl
  have tagSource : fourth.socketsAfter.tcp.set = echo.fifth.socketsAfter.tcp.set :=
    fourth.tcpSet.trans (third.tcpSet.trans (released.release.tcpSet.trans
      (two.second.tcpSet.trans two.first.tcpSet)))
  have oldTag : sockets.tag_of fourth.socketsAfter.tcp.set released.entry.generation = ok server.tag := by
    rw [tagSource]
    exact fixture.tagOf
  exact bare_ip_loopback_tcp_released_final_pull_poll_and_reuse fourth last.closed last.flows server client
    released.entry fixture.plan.clientEntry entries count (fourth.pending.trans third.pending)
    fourth.room serverTagLive fixture.serverSlot fixture.generationFits oldTag
    fixture.plan.clientNamed fixture.clientSlot fixture.plan.clientTag fixture.plan.spareLive
    fourth.hostClock fourth.owed fourth.deferred fourth.prepared fourth.now fourth.changed fourth.config
    last.report last.state last.reset last.wake last.noOwes last.clientQuiet
    (fun row equal => ⟨spareReports row equal, echo.spareQuiet row equal⟩)
    last.udpErr last.udpCount last.receive

#print axioms LoopbackReleasedFirstAck.finishClose

end StackGlue.Poll
