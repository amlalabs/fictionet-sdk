import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceEstablishedAcknowledged
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleStart

/-! # The handshake's last poll leaves the SYN of an established place acknowledged

The calls of a run that began, with its four polls, are a sequence of public calls from the constructors. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {rows : Usize} {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32} {tcpKey : Std.Array U8 32#usize}
  {serverPort clientPort : U16} {server client : sockets.TcpHandle}
  {iface1 iface2 iface3 iface4 iface5 : Net.Iface} {connected s₁ s₂ s₃ s₄ : Net.Sockets} {syn synAck ack : Slice U8}

/-- The calls up to the connect, as public calls. -/
def Began.dial (began : Began rows sources ports ipv4Ids id tcpKey serverPort clientPort server client iface1 connected)
    (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64) {final : Net.State}
    (more : PublicTrace Net (rest iface1 { began.added₂ with tcp := began.connecting }) final) :
    PublicTrace Net (rest began.iface0 began.ss) final :=
  .cons (.setIpAddrs bareIpLoopbackCidrs true iface1 began.told began.setIpAddrs) <|
  .cons (.addTcp loopbackTcpBuffers (.Ok server) began.added₁ began.addServer) <|
  .cons (.addTcp loopbackTcpBuffers (.Ok client) began.added₂ began.addClient) <|
  .cons (.listen server mintedServer ⟨none, serverPort⟩ (.Ok ()) began.listening
    (StackEffect.tcp_view_listen _ ▸ began.listen)) <|
  .cons (.connect client mintedClient (ended serverPort) ⟨some (.V4 home), clientPort⟩ (.Ok ())
    began.connecting iface1 (StackEffect.tcp_view_connect _ ▸ began.connect)) more

/-- The same and the four polls of the handshake. -/
def Began.handshake (began : Began rows sources ports ipv4Ids id tcpKey serverPort clientPort server client iface1 connected)
    (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (poll₁ : Polled iface1 [] connected iface2 [syn] s₁) (poll₂ : Polled iface2 [syn] s₁ iface3 [synAck] s₂)
    (poll₃ : Polled iface3 [synAck] s₂ iface4 [ack] s₃) (poll₄ : Polled iface4 [ack] s₃ iface5 [] s₄)
    {final : Net.State} (more : PublicTrace Net (rest iface5 s₄) final) :
    PublicTrace Net (rest began.iface0 began.ss) final :=
  began.dial mintedServer mintedClient <|
  .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨iface2, ⟨[syn], none⟩, s₁⟩ (began.first.symm.trans poll₁)) <|
  .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨iface3, ⟨[synAck], none⟩, s₂⟩ poll₂) <|
  .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨iface4, ⟨[ack], none⟩, s₃⟩ poll₃) <|
  .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨iface5, ⟨[], none⟩, s₄⟩ poll₄) more

theorem Began.established_acknowledged
    (began : Began rows sources ports ipv4Ids id tcpKey serverPort clientPort server client iface1 connected)
    (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64)
    (poll₁ : Polled iface1 [] connected iface2 [syn] s₁) (poll₂ : Polled iface2 [syn] s₁ iface3 [synAck] s₂)
    (poll₃ : Polled iface3 [synAck] s₂ iface4 [ack] s₃) (poll₄ : Polled iface4 [ack] s₃ iface5 [] s₄)
    {slot : Usize}
    (state : stream.Tcp.row_state Net.tcp.fictionet_layer_tcpmemoryMemoryInst s₄.tcp.host slot =
      ok (some .Established)) :
    stream.Tcp.row_syn_acknowledged Net.tcp.fictionet_layer_tcpmemoryMemoryInst s₄.tcp.host slot = ok true :=
  PublicTrace.established_acknowledged began.start
    (began.handshake mintedServer mintedClient poll₁ poll₂ poll₃ poll₄ (.nil _)) state

end StackGlue.Poll.TcpLoopback

#print axioms StackGlue.Poll.TcpLoopback.Began.established_acknowledged
