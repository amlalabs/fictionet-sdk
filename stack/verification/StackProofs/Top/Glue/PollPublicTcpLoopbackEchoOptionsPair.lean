import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptions
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
variable {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
variable {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
variable {p1 : BareIpLoopbackPoll1SynOutcome opened}
variable {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}

abbrev LoopbackEchoTcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec Owed)

def loopbackEchoOptionsWriteback
    (before : LoopbackEchoTcpSockets) (slot : Usize) (entry : sockets.TcpEntry)
    (server client : LoopbackTcpRow) : LoopbackEchoTcpSockets :=
  { before with
    host := { before.host with rows := loopbackTwoTcpRows server client }
    entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot
      (some { entry with settings := sockets.tcp.Settings.OPENED }))
    due_at := 0#u64, input := true, touched := true }

/-- Apply the two native options calls to the exact established sockets
returned by the fourth poll, preserving both named slots. -/
theorem bare_ip_loopback_tcp_echo_options_pair
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ serverEntry clientEntry : sockets.TcpEntry,
      let before := p4.polled.ss4.tcp
      let server := { p4.server with settings.ack_delay_ms := 0#u64 }
      let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWriteback before 0#usize serverEntry server p3.ackTx.clientQuiet
      let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
      before.entries.slice.val = [serverEntry, clientEntry] ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before f.server loopbackEchoTcpOptions =
        ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client loopbackEchoTcpOptions =
        ok (.Ok (), bothSet) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory bothSet f.client = ok (.Ok 1#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory bothSet f.server = ok (.Ok 0#usize) := by
  obtain ⟨serverEntry, clientEntry, entries, serverTag, _, _⟩ := opened.tcpEntries
  obtain ⟨serverOpened, clientOpened, serverSettings, clientSettings, clientTag⟩ :=
    opened.tcpEntrySettings serverEntry clientEntry entries
  let before := p4.polled.ss4.tcp
  let server := { p4.server with settings.ack_delay_ms := 0#u64 }
  let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
  let serverEntry' := { serverEntry with settings := sockets.tcp.Settings.OPENED }
  let clientEntry' := { clientEntry with settings := sockets.tcp.Settings.OPENED }
  let serverSet := loopbackEchoOptionsWriteback before 0#usize serverEntry server p3.ackTx.clientQuiet
  let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
  have table : before.entries.slice.val = [serverEntry, clientEntry] := by
    change p4.polled.ss4.tcp.entries.slice.val = _
    rwa [p4.polled.tcpEntries, p3.ss3TcpEntries]
  have readServer : before.entries.slice.val[0]? = some serverEntry := by rw [table]; rfl
  have castServer : UScalar.cast .Usize f.server.row = 0#usize := by
    rw [f.serverEq]
    change UScalar.cast .Usize 0#u32 = 0#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have castClient : UScalar.cast .Usize f.client.row = 1#usize := by
    rw [f.clientEq]
    change UScalar.cast .Usize 1#u32 = 1#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have handleServer : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before f.server =
      ok (.Ok 0#usize) :=
    row_of_named_entry before f.server 0#usize serverEntry castServer readServer
      (by rw [serverTag, f.serverEq])
  obtain ⟨putServer, rowServer, writeServer⟩ :=
    loopbackTcpRowsOf_row_mut0 p4.server p3.ackTx.clientQuiet none
  have clock : before.host.clock = 0#u64 := by
    change p4.polled.ss4.tcp.host.clock = _
    rw [p4.polled.tcpHost]
    exact p4.hostClock
  have runServer := loopback_echo_set_options_no_ack_delay before f.server 0#usize serverEntry
    p4.server putServer handleServer readServer
    (serverOpened.trans (congrArg some p4.serverQuiet.generation.symm)) serverSettings
    (by rw [p4.rows]; exact rowServer)
    (by rw [p4.serverState]; intro closed; cases closed) p4.serverQuiet.owned p4.polled.tcpNow clock p4.serverQuiet.now
  have serverRun : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before f.server
      loopbackEchoTcpOptions = ok (.Ok (), serverSet) := by
    dsimp only at runServer
    rw [writeServer server] at runServer
    exact runServer
  have newTable : serverSet.entries.slice.val = [serverEntry', clientEntry] := by
    change (before.entries.slice.set_opt 0#usize (some serverEntry')).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, table]
    rfl
  have readClient : serverSet.entries.slice.val[1]? = some clientEntry := by rw [newTable]; rfl
  have handleClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory serverSet f.client =
      ok (.Ok 1#usize) :=
    row_of_named_entry serverSet f.client 1#usize clientEntry castClient readClient
      (by rw [clientTag, f.clientEq])
  obtain ⟨putClient, rowClient, writeClient⟩ :=
    loopbackTcpRowsOf_row_mut1 server p3.ackTx.clientQuiet none
  have runClient := loopback_echo_set_options_no_ack_delay serverSet f.client 1#usize clientEntry
    p3.ackTx.clientQuiet putClient handleClient readClient
    (clientOpened.trans (congrArg some p3.ackTx.clientFields.generation.symm))
    clientSettings rowClient (by rw [p3.ackTx.clientFields.state]; intro closed; cases closed)
    p3.ackTx.clientFields.owned p4.polled.tcpNow clock p3.ackTx.clientFields.now
  have clientRun : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client
      loopbackEchoTcpOptions = ok (.Ok (), bothSet) := by
    dsimp only at runClient
    rw [writeClient client] at runClient
    exact runClient
  have finalTable : bothSet.entries.slice.val = [serverEntry', clientEntry'] := by
    change (serverSet.entries.slice.set_opt 1#usize (some clientEntry')).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, newTable]
    rfl
  have finalClient : bothSet.entries.slice.val[1]? = some clientEntry' := by rw [finalTable]; rfl
  have finalServer : bothSet.entries.slice.val[0]? = some serverEntry' := by rw [finalTable]; rfl
  exact ⟨serverEntry, clientEntry, table, serverRun, clientRun,
    row_of_named_entry bothSet f.client 1#usize clientEntry' castClient finalClient
      (by change clientEntry.tag = f.client.tag; rw [clientTag, f.clientEq]),
    row_of_named_entry bothSet f.server 0#usize serverEntry' castServer finalServer
      (by change serverEntry.tag = f.server.tag; rw [serverTag, f.serverEq])⟩

#print axioms bare_ip_loopback_tcp_echo_options_pair

end StackGlue.Poll
