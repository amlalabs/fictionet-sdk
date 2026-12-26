import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptions
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
variable {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
variable {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
variable {p1 : BareIpLoopbackPoll1SynOutcome opened}
variable {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}

abbrev LoopbackEchoTcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec Owed)

def loopbackEchoOptionsWritebackOf
    (before : LoopbackEchoTcpSockets) (slot : Usize) (entry : sockets.TcpEntry)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) : LoopbackEchoTcpSockets :=
  { before with
    host := { before.host with rows := loopbackTcpRowsOf server client extra }
    entries := alloc.vec.Vec.mk (before.entries.slice.set_opt slot
      (some { entry with settings := sockets.tcp.Settings.OPENED }))
    due_at := 0#u64, input := true, touched := true }

def loopbackEchoOptionsWriteback
    (before : LoopbackEchoTcpSockets) (slot : Usize) (entry : sockets.TcpEntry)
    (server client : LoopbackTcpRow) : LoopbackEchoTcpSockets :=
  loopbackEchoOptionsWritebackOf before slot entry server client none

/-- The server handle and receive name in the reached entry table, where no octet is shown and not taken. -/
structure LoopbackEchoServerName (ts : LoopbackEchoTcpSockets) (handle : sockets.TcpHandle)
    (generation : U64) : Prop where
  row : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts handle = ok (.Ok 0#usize)
  recvName : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts 0#usize =
    ok (.Ok { row := 0#usize, generation })
  noneShown : LoopbackNoneShown ts

private theorem recv_name_entry (ts : LoopbackEchoTcpSockets) (entry : sockets.TcpEntry)
    (generation : U64) (found : ts.entries.slice.val[0]? = some entry)
    (opened : entry.opened = some generation) :
    sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts 0#usize =
      ok (.Ok { row := 0#usize, generation }) := by
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at
  have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice := rfl
  rw [read, Std.bind_ok]
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice 0#usize = ok (some entry) := by
    change ok ts.entries.slice.val[0]? = _
    rw [found]
  simp only [get, Std.bind_ok, opened]

/-- Execute both native setting changes, preserving any third listener row
and the tail of the native handle table. -/
theorem loopback_echo_set_options_pair_of_rows_with_server_name
    (before : LoopbackEchoTcpSockets) (serverHandle clientHandle : sockets.TcpHandle)
    (s c : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (serverEntry clientEntry : sockets.TcpEntry) (otherEntries : List sockets.TcpEntry)
    (table : before.entries.slice.val = [serverEntry, clientEntry] ++ otherEntries)
    (fresh : LoopbackNoneShown before)
    (rows : before.host.rows = loopbackTcpRowsOf s c extra)
    (castServer : UScalar.cast .Usize serverHandle.row = 0#usize)
    (castClient : UScalar.cast .Usize clientHandle.row = 1#usize)
    (serverTag : serverEntry.tag = serverHandle.tag) (clientTag : clientEntry.tag = clientHandle.tag)
    (serverOpened : serverEntry.opened = some s.generation)
    (clientOpened : clientEntry.opened = some c.generation)
    (serverSettings : serverEntry.settings = sockets.tcp.Settings.NEW)
    (clientSettings : clientEntry.settings = sockets.tcp.Settings.NEW)
    (serverLive : s.incarnation.state ≠ .Closed) (clientLive : c.incarnation.state ≠ .Closed)
    (serverOwned : s.orphaned = false) (clientOwned : c.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64)
    (serverNow : s.now = 0#u64) (clientNow : c.now = 0#u64) :
    let server := { s with settings.ack_delay_ms := 0#u64 }
    let client := { c with settings.ack_delay_ms := 0#u64 }
    let serverSet := loopbackEchoOptionsWritebackOf before 0#usize serverEntry server c extra
    let bothSet := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client extra
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before serverHandle loopbackEchoTcpOptions =
      ok (.Ok (), serverSet) ∧
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet clientHandle loopbackEchoTcpOptions =
      ok (.Ok (), bothSet) ∧
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory bothSet clientHandle = ok (.Ok 1#usize) ∧
    LoopbackEchoServerName bothSet serverHandle server.generation := by
  let server := { s with settings.ack_delay_ms := 0#u64 }
  let client := { c with settings.ack_delay_ms := 0#u64 }
  let serverEntry' := { serverEntry with settings := sockets.tcp.Settings.OPENED }
  let clientEntry' := { clientEntry with settings := sockets.tcp.Settings.OPENED }
  let serverSet := loopbackEchoOptionsWritebackOf before 0#usize serverEntry server c extra
  let bothSet := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client extra
  have readServer : before.entries.slice.val[0]? = some serverEntry := by rw [table]; rfl
  have handleServer : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory before serverHandle =
      ok (.Ok 0#usize) :=
    row_of_named_entry before serverHandle 0#usize serverEntry castServer readServer
      serverTag
  obtain ⟨putServer, rowServer, writeServer⟩ :=
    loopbackTcpRowsOf_row_mut0 s c extra
  have runServer := loopback_echo_set_options_no_ack_delay before serverHandle 0#usize serverEntry
    s putServer handleServer readServer
    serverOpened serverSettings
    (by rw [rows]; exact rowServer)
    serverLive serverOwned now clock serverNow
  have serverRun : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before serverHandle
      loopbackEchoTcpOptions = ok (.Ok (), serverSet) := by
    dsimp only at runServer
    rw [writeServer server] at runServer
    exact runServer
  have newTable : serverSet.entries.slice.val = [serverEntry', clientEntry] ++ otherEntries := by
    change (before.entries.slice.set_opt 0#usize (some serverEntry')).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, table]
    rfl
  have readClient : serverSet.entries.slice.val[1]? = some clientEntry := by rw [newTable]; rfl
  have handleClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory serverSet clientHandle =
      ok (.Ok 1#usize) :=
    row_of_named_entry serverSet clientHandle 1#usize clientEntry castClient readClient
      clientTag
  obtain ⟨putClient, rowClient, writeClient⟩ :=
    loopbackTcpRowsOf_row_mut1 server c extra
  have runClient := loopback_echo_set_options_no_ack_delay serverSet clientHandle 1#usize clientEntry
    c putClient handleClient readClient
    clientOpened
    clientSettings rowClient clientLive
    clientOwned now clock clientNow
  have clientRun : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet clientHandle
      loopbackEchoTcpOptions = ok (.Ok (), bothSet) := by
    dsimp only at runClient
    rw [writeClient client] at runClient
    exact runClient
  have finalTable : bothSet.entries.slice.val = [serverEntry', clientEntry'] ++ otherEntries := by
    change (serverSet.entries.slice.set_opt 1#usize (some clientEntry')).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, newTable]
    rfl
  have finalClient : bothSet.entries.slice.val[1]? = some clientEntry' := by rw [finalTable]; rfl
  have finalServer : bothSet.entries.slice.val[0]? = some serverEntry' := by rw [finalTable]; rfl
  exact ⟨serverRun, clientRun,
    row_of_named_entry bothSet clientHandle 1#usize clientEntry' castClient finalClient clientTag,
    row_of_named_entry bothSet serverHandle 0#usize serverEntry' castServer finalServer serverTag,
    recv_name_entry bothSet serverEntry' s.generation finalServer serverOpened, by
      intro entry inside
      rw [show bothSet.entries.val = _ from finalTable] at inside
      rw [LoopbackNoneShown, show before.entries.val = _ from table] at fresh
      simp only [List.cons_append, List.nil_append, List.mem_cons] at inside fresh
      rcases inside with rfl | rfl | inside
      · exact fresh serverEntry (.inl rfl)
      · exact fresh clientEntry (.inr (.inl rfl))
      · exact fresh entry (.inr (.inr inside))⟩

theorem loopback_echo_set_options_pair_of_rows
    (before : LoopbackEchoTcpSockets) (serverHandle clientHandle : sockets.TcpHandle)
    (s c : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (serverEntry clientEntry : sockets.TcpEntry) (otherEntries : List sockets.TcpEntry)
    (table : before.entries.slice.val = [serverEntry, clientEntry] ++ otherEntries)
    (fresh : LoopbackNoneShown before)
    (rows : before.host.rows = loopbackTcpRowsOf s c extra)
    (castServer : UScalar.cast .Usize serverHandle.row = 0#usize)
    (castClient : UScalar.cast .Usize clientHandle.row = 1#usize)
    (serverTag : serverEntry.tag = serverHandle.tag) (clientTag : clientEntry.tag = clientHandle.tag)
    (serverOpened : serverEntry.opened = some s.generation)
    (clientOpened : clientEntry.opened = some c.generation)
    (serverSettings : serverEntry.settings = sockets.tcp.Settings.NEW)
    (clientSettings : clientEntry.settings = sockets.tcp.Settings.NEW)
    (serverLive : s.incarnation.state ≠ .Closed) (clientLive : c.incarnation.state ≠ .Closed)
    (serverOwned : s.orphaned = false) (clientOwned : c.orphaned = false)
    (now : before.now = 0#u64) (clock : before.host.clock = 0#u64)
    (serverNow : s.now = 0#u64) (clientNow : c.now = 0#u64) :
    let server := { s with settings.ack_delay_ms := 0#u64 }
    let client := { c with settings.ack_delay_ms := 0#u64 }
    let serverSet := loopbackEchoOptionsWritebackOf before 0#usize serverEntry server c extra
    let bothSet := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client extra
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before serverHandle loopbackEchoTcpOptions =
      ok (.Ok (), serverSet) ∧
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet clientHandle loopbackEchoTcpOptions =
      ok (.Ok (), bothSet) ∧
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory bothSet clientHandle = ok (.Ok 1#usize) ∧
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory bothSet serverHandle = ok (.Ok 0#usize) := by
  obtain ⟨setServer, setClient, client, server⟩ :=
    loopback_echo_set_options_pair_of_rows_with_server_name before serverHandle clientHandle s c extra
      serverEntry clientEntry otherEntries table fresh rows castServer castClient serverTag clientTag
      serverOpened clientOpened serverSettings clientSettings serverLive clientLive serverOwned
      clientOwned now clock serverNow clientNow
  exact ⟨setServer, setClient, client, server.row⟩

/-- Apply the two native options calls to the exact established sockets
returned by the fourth poll, preserving both named slots. -/
theorem bare_ip_loopback_tcp_echo_options_pair_with_server_name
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
      LoopbackEchoServerName bothSet f.server server.generation := by
  obtain ⟨serverEntry, clientEntry, entries, serverTag, _, _⟩ := opened.tcpEntries
  obtain ⟨serverOpened, clientOpened, serverSettings, clientSettings, clientTag⟩ :=
    opened.tcpEntrySettings serverEntry clientEntry entries
  let before := p4.polled.ss4.tcp
  have table : before.entries.slice.val = [serverEntry, clientEntry] := by
    change p4.polled.ss4.tcp.entries.slice.val = _
    rwa [p4.polled.tcpEntries, p3.ss3TcpEntries]
  have castServer : UScalar.cast .Usize f.server.row = 0#usize := by
    rw [f.serverEq]
    change UScalar.cast .Usize 0#u32 = 0#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have castClient : UScalar.cast .Usize f.client.row = 1#usize := by
    rw [f.clientEq]
    change UScalar.cast .Usize 1#u32 = 1#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have clock : before.host.clock = 0#u64 := by
    change p4.polled.ss4.tcp.host.clock = _
    rw [p4.polled.tcpHost]
    exact p4.hostClock
  exact ⟨serverEntry, clientEntry, table,
    loopback_echo_set_options_pair_of_rows_with_server_name before f.server f.client p4.server p3.ackTx.clientQuiet
      none serverEntry clientEntry [] (by simpa using table)
      (opened.noneShown.of_same (p4.polled.tcpEntries.trans p3.ss3TcpEntries)) p4.rows castServer castClient
      (by rw [serverTag, f.serverEq]) (by rw [clientTag, f.clientEq])
      (serverOpened.trans (congrArg some p4.serverQuiet.generation.symm))
      (clientOpened.trans (congrArg some p3.ackTx.clientFields.generation.symm))
      serverSettings clientSettings (by rw [p4.serverState]; intro closed; cases closed)
      (by rw [p3.ackTx.clientFields.state]; intro closed; cases closed)
      p4.serverQuiet.owned p3.ackTx.clientFields.owned p4.polled.tcpNow clock
      p4.serverQuiet.now p3.ackTx.clientFields.now⟩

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
  obtain ⟨a, b, entries, serverCall, clientCall, client, server⟩ :=
    bare_ip_loopback_tcp_echo_options_pair_with_server_name p3 p4
  exact ⟨a, b, entries, serverCall, clientCall, client, server.row⟩

#print axioms loopback_echo_set_options_pair_of_rows
#print axioms bare_ip_loopback_tcp_echo_options_pair

end StackGlue.Poll
