import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmed
import StackProofs.Lemmas.StandardMessages

/-! Concrete sequence and socket port bounds for native loopback close. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private theorem LoopbackTcpEchoThirdPoll.fin_end_below_limit
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientSeq iss : U64} {wireIss : U32}
    (third : LoopbackTcpEchoThirdPoll ifc ss packet host server client extra
      serverPort clientPort serverSeq clientSeq)
    (issued : iss.val = seq.CYCLE.val + wireIss.val)
    (next : serverSeq.val = iss.val + 1) :
    third.endSeq.val + 1 < seq.LIMIT.val := by
  rw [third.endPosition, next, issued, seq.CYCLE_val, seq.LIMIT_val]
  have wireBound : wireIss.val < 4294967296 := wireIss.hBounds
  omega

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- The concrete two-slot server can send one FIN after the six reply bytes. -/
theorem bare_ip_loopback_two_third_fin_bound
    {f : BareIpLoopbackTcpPairFixture arenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {first : BareIpLoopbackPoll1SynOutcome opened} {distinct : serverPort ≠ clientPort}
    (second : BareIpLoopbackPoll2SynAckOutcome distinct first)
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {server client : LoopbackTcpRow} {clientSeq : U64}
    (third : LoopbackTcpEchoThirdPoll ifc ss packet host server client none
      serverPort clientPort second.synAckTx.srvNext64 clientSeq) :
    third.endSeq.val + 1 < seq.LIMIT.val :=
  third.fin_end_below_limit second.synAckTx.srvIssVal second.synAckTx.srvNextVal

/-- The same checked FIN bound on the three-slot server, including after rearm. -/
theorem bare_ip_loopback_three_third_fin_bound
    (handshake : BareIpLoopbackThreeHandshake arenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {server client spare : LoopbackTcpRow} {clientSeq : U64}
    (third : LoopbackTcpEchoThirdPoll ifc ss packet host server client (some spare)
      serverPort clientPort handshake.second.synAckTx.srvNext64 clientSeq) :
    third.endSeq.val + 1 < seq.LIMIT.val :=
  third.fin_end_below_limit handshake.second.synAckTx.srvIssVal handshake.second.synAckTx.srvNextVal

/-- Read the two ports from the same native client row that received the
reply. The fifth poll keeps the reached server's original transport ends. -/
theorem LoopbackTcpEchoFourthFifth.receiver_ports
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverSeq serverEnd clientNext : U64}
    (echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd)
    (server : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext) :
    echo.receiver.incarnation.ends.local_port = clientPort ∧
      echo.receiver.incarnation.ends.remote_port = serverPort := by
  have ends := echo.serverPeer.symm.trans (echo.serverReadback.ends.trans server.ends)
  exact ⟨congrArg conn.Ends.remote_port ends, congrArg conn.Ends.local_port ends⟩

/-- The distinct ports of the actual handshake supply the released ACK
check on the reached echo receiver. -/
theorem LoopbackTcpEchoFourthFifth.receiver_ports_ne
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverSeq serverEnd clientNext : U64}
    (echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd)
    (server : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext)
    (distinct : serverPort ≠ clientPort) :
    echo.receiver.incarnation.ends.remote_port ≠ echo.receiver.incarnation.ends.local_port := by
  obtain ⟨localPort, remotePort⟩ := echo.receiver_ports server
  rwa [remotePort, localPort]

end StackGlue.Poll
