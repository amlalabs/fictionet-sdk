import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedReuseReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinConcreteBounds
import StackProofs.Lemmas.StandardMessages

/-! The complete native close and slot reuse after the actual accepted release. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The five native public close calls share the original server/client,
released table and optional listener. The fifth call settles the original
slot and native allocation reuses that same slot. -/
structure LoopbackTcpReleasedCloseRun
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent (spare.map Prod.fst) client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    (released : LoopbackTcpEchoAcceptedRelease two server) where
  firstAck : LoopbackReleasedFirstAck released
  third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
    (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { firstAck.after with owes := false }
    (spare.map Prod.fst)
  thirdSend : LoopbackFinSentReadback (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) third.sent
  receiver : LoopbackTcpRow
  reverse : LoopbackReverseFinReceived { firstAck.after with owes := false } receiver
  timeWait : LoopbackReverseFinTimers { firstAck.after with owes := false } receiver
  fourth : LoopbackTcpFourthClosePoll third.ifcAfter third.socketsAfter third.frame third.sent receiver (spare.map Prod.fst)
  lastAck : LoopbackReleasedLastAckPull fourth
  terminal :
    let row := loopbackPureAckSentRow receiver
    let host := loopbackLastAckReceivedHost fourth.socketsAfter.tcp.host lastAck.closed receiver
      (spare.map Prod.fst) lastAck.flows
    let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
    let pulled := loopbackNormalReportPulledSockets received lastAck.closed row (spare.map Prod.fst)
    ∃ start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput pulled) server client spare,
      Nonempty (LoopbackTcpFifthCloseReuse fourth.ifcAfter fourth.socketsAfter pulled fourth.frame server client spare start)

/-- Follow the same native packets all the way from the accepted release
to the final quiet poll and successful allocator reuse. -/
theorem LoopbackTcpEchoAcceptedRelease.complete
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent (spare.map Prod.fst) client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {serverPort clientPort : U16} {serverSeq clientNext : U64}
    (released : LoopbackTcpEchoAcceptedRelease two server)
    (fixture : LoopbackTcpReleasedFixturePlan released (spare.map Prod.snd))
    (original : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext)
    (distinct : serverPort ≠ clientPort) (serverTagLive : server.tag ≠ 0#u64)
    (bound : serverEnd.val + 1 < seq.LIMIT.val)
    (listener : ∀ row, spare.map Prod.fst = some row → row.incarnation.state = .Listen)
    (spareReports : ∀ row, spare.map Prod.fst = some row → row.reports.pending = false) :
    Nonempty (LoopbackTcpReleasedCloseRun (spare := spare) released) := by
  have portsNe := echo.receiver_ports_ne original distinct
  obtain ⟨ack⟩ := released.takeFirstAck fixture portsNe listener
  obtain ⟨third, send⟩ := ack.thirdPoll fixture
  obtain ⟨receiver, received, timers, ends, fields, ingress⟩ :=
    ack.takeReverseFinWithAckFields fixture third send portsNe bound
  obtain ⟨fourth⟩ := ack.fourthPoll fixture third receiver received fields ingress
  obtain ⟨last⟩ :=
    ack.takeLastAckAndPull fixture original third send received timers ends fourth portsNe listener spareReports
  have terminal := ack.finishClose fixture third fourth last serverTagLive spareReports
  exact ⟨⟨ack, third, send, receiver, received, timers, fourth, last, terminal⟩⟩

#print axioms LoopbackTcpEchoAcceptedRelease.complete

end StackGlue.Poll
