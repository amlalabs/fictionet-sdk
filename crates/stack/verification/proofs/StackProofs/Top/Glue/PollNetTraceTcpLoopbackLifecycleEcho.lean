import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycle
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerApplication
import StackProofs.Lemmas.StandardMessages

/-! # Six octets there and back, as one trace

The options of both sockets, the send and the first two polls, the server's four calls, the third
and fourth poll, the client's read and the fifth poll. Every state is the one the call before it
left. The same for a table of two rows and of three. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll.TcpLoopback

/-- A poll that starts from the same sockets. -/
theorem Polled.from {i i' : Net.Iface} {frames frames' : List (Slice U8)} {a b next : Net.Sockets} (same_ : a = b)
    (run : Polled i frames a i' frames' next) : Polled i frames b i' frames' next := same_ ▸ run

theorem data_octets {frame : Slice U8} {datagram : FictionetSpec.Ip.Ipv4Datagram} {data : Slice U8}
    {outgoing : fictionet_proto_tcp.segment.Outgoing} {net : TcpProtoSpec.Network}
    (length : frame.length = 40 + data.length)
    (encoded : FictionetSpec.Ip.Ipv4Encodes datagram (List.map (fun x : U8 => UInt8.ofBitVec (UScalar.bv x)) frame.val))
    (ihl : datagram.header.ihl.toNat = 5) (plain : TcpSegmentRfc.optsOf outgoing.options = [])
    (payload : datagram.payload =
      TcpProtoSpec.WireRoundTrip.encode net (TcpSegmentRfc.segOf outgoing [] data.val)) : Carries frame data := by
  refine ⟨length, ?_⟩
  have whole := ipv4_encodes_drop20_eq_payload frame datagram encoded ihl
  rw [payload] at whole
  have encodedData : List.drop 20 (TcpProtoSpec.WireRoundTrip.encode net (TcpSegmentRfc.segOf outgoing [] data.val)) =
      TcpSegmentRfc.tb data.val := by
    unfold TcpProtoSpec.WireRoundTrip.encode TcpSegmentRfc.segOf
    rw [plain]
    simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes, List.drop_append]
  have octets : TcpSegmentRfc.tb (List.drop 40 frame.val) = TcpSegmentRfc.tb data.val := by
    rw [← encodedData, ← whole]
    simp [TcpSegmentRfc.tb]
  refine List.map_injective_iff.mpr ?_ octets
  intro x y same_
  apply UScalar.eq_of_val_eq
  have nats := congrArg UInt8.toNat same_
  rwa [UInt8.toNat_ofNat_of_lt' x.hBounds, UInt8.toNat_ofNat_of_lt' y.hBounds] at nats

section

variable {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {setServer setClient : Net.TcpTable}
  {server client : sockets.TcpHandle} {extra : Option LoopbackTcpRow}
  {serverRow clientRow ackRow ackPeer appRow appPeer replyRow replyPeer : LoopbackTcpRow}
  {clientPort serverPort : U16} {clientSeq serverSeq replySeq replyAck serverEnd : U64} {scratch out : Slice U8}

/-- The calls of one echo, from the structures that reached it. -/
def echoOf (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (serverOptions : sockets.tcp.TcpSockets.set_options Net.tcp ss.tcp server loopbackEchoTcpOptions = ok (.Ok (), setServer))
    (clientOptions : sockets.tcp.TcpSockets.set_options Net.tcp setServer client loopbackEchoTcpOptions = ok (.Ok (), setClient))
    (first : LoopbackTcpEchoFirstPoll ifc { ss with tcp := setClient } client serverRow clientRow extra clientPort serverPort
      clientSeq serverSeq)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false ackRow ackPeer extra)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter server appRow appPeer extra scratch)
    {hostRx : AppVecTcpHost}
    (third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx replyRow replyPeer extra serverPort clientPort
      replySeq replyAck)
    (last : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame third.sent extra client out serverEnd) :
    Echo server client ackAtOnce hello scratch out ifc ss where
  mintedServer := mintedServer
  mintedClient := mintedClient
  iface1 := first.ifcAfter
  iface2 := second.ifcAfter
  iface3 := third.ifcAfter
  iface4 := last.fourth.ifcAfter
  iface5 := last.fourth.ifcAfter
  s₁ := first.socketsAfter
  s₂ := second.socketsAfter
  s₃ := third.socketsAfter
  s₄ := last.fourth.socketsAfter
  s₅ := last.fifth.socketsAfter
  setServer := setServer
  setClient := setClient
  queued := first.queued.tcp
  shown := app.shown.tcp
  replied := app.sent.tcp
  consumed := app.consumed.tcp
  taken := last.app.read.tcp
  sent := first.frame
  seen := second.frame
  back := third.frame
  got := last.fourth.frame
  peeked := app.peeked
  filled := last.app.bytes
  count := 6#usize
  past := 7#usize
  serverOptions := serverOptions
  clientOptions := clientOptions
  send := first.sendSlice
  poll₁ := Polled.from first.queuedSockets first.poll
  poll₂ := second.poll
  peek := app.peek
  pastEnd := app.refused
  reply := app.send
  consume := app.consume
  poll₃ := Polled.from (by rw [app.consumedState]; rfl) third.poll
  poll₄ := last.fourth.poll
  read := last.app.recv
  poll₅ := Polled.from last.app.otherSockets last.fifth.poll

theorem echoOf_facts (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (serverOptions : sockets.tcp.TcpSockets.set_options Net.tcp ss.tcp server loopbackEchoTcpOptions = ok (.Ok (), setServer))
    (clientOptions : sockets.tcp.TcpSockets.set_options Net.tcp setServer client loopbackEchoTcpOptions = ok (.Ok (), setClient))
    (first : LoopbackTcpEchoFirstPoll ifc { ss with tcp := setClient } client serverRow clientRow extra clientPort serverPort
      clientSeq serverSeq)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false ackRow ackPeer extra)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter server appRow appPeer extra scratch)
    {hostRx : AppVecTcpHost}
    (third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx replyRow replyPeer extra serverPort clientPort
      replySeq replyAck)
    (last : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame third.sent extra client out serverEnd) :
    (echoOf mintedServer mintedClient serverOptions clientOptions first second app third last).Facts where
  count := loopbackEchoPayload_len.symm
  past := congrArg (· + 1) loopbackEchoPayload_len.symm
  sent := data_octets (data := hello) (first.frameLength.trans (congrArg (40 + ·) loopbackEchoPayload_len.symm))
    first.ipv4 first.ihl rfl first.payload
  back := data_octets (data := hello) (third.dataFrame.length.trans (congrArg (40 + ·) loopbackEchoPayload_len.symm))
    third.dataFrame.encoding third.dataFrame.ihl rfl third.payload
  peeked := app.peekBytes.trans (by rw [← loopbackEchoPayload_len]; rfl)
  filled := last.app.exactBytes.trans (by rw [← loopbackEchoPayload_len]; rfl)

end

#print axioms echoOf
#print axioms echoOf_facts

end StackGlue.Poll.TcpLoopback
