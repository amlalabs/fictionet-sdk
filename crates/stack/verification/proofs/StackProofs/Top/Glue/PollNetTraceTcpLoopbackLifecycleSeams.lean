import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleParts
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSchedule
import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Top.Glue.PollBareIpLoopbackConfiguredQuiet
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # The states between the parts of the end with octets unread

`AfterSend` is the state once the server has acknowledged the second `hello`, `AfterFin` once it has
acknowledged the client's FIN, and `AfterClose` once its own row is CLOSED. In all three the six
octets lie unread in the server's row and no frame is on the loopback. `spare` is the third row and
its entry, if there is one. Each part runs from one of these states to the next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- The six octets of `hello`, unread at the start of the receive buffer. -/
structure Holds (row : LoopbackTcpRow) : Prop where
  start : row.recv_buffer.start = 0#usize
  length : row.recv_buffer.len = 6#usize
  ring : RingWf (bufLaw vecTcpStorageLaws) row.recv_buffer
  octets : ringBytes (bufLaw vecTcpStorageLaws) row.recv_buffer = hello.val

/-- What both rows keep from one state to the next, while neither is CLOSED. Everything sent is
acknowledged up to `una`, nothing is owed, and no timer but TIME-WAIT's is set. -/
structure RowBetween (row : LoopbackTcpRow) (state : conn.State) (localPort remotePort : U16) (una recvNext : U64)
    (window room : Nat) : Prop where
  state : row.incarnation.state = state
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address, local_port := localPort, remote_port := remotePort }
  checksum : TxChecksumAndMtuOk row
  owned : row.orphaned = false
  now : row.now = 0#u64
  owes : row.owes = false
  ackOwed : row.incarnation.ack_owed = false
  idle : row.incarnation.idle = .Off
  resend : row.incarnation.resend = .No
  keepAlive : row.incarnation.keep_alive_owed = .No
  lastKeepAlive : row.incarnation.last_keep_alive = seq.FAR
  noFar : row.incarnation.tw_at_far = false
  reset : row.reset = .None
  reports : row.reports.pending = false
  ackDelay : row.settings.ack_delay_ms = 0#u64
  -- sending
  issCycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  pastIss : row.incarnation.send.iss < row.incarnation.send.una
  sendUna : row.incarnation.send.una = una
  sendNext : row.incarnation.send.next = una
  sendMax : row.incarnation.send.max = una
  sendWindow : row.incarnation.send.window.val = window ∧ LoopbackSendOpen row.incarnation.send
  sendEmpty : row.send_buffer.len = 0#usize
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  retry : row.flight.retry_end = 0#u64
  flight : RowFlightWf (runsLaw vecTcpStorageLaws) row
  sackedEmpty : row.sacked.len = 0#usize
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded
  rto : 0#u64 < TcpEffect.rtoMs row
  timerHold : row.incarnation.ecn.timer_hold = false
  -- receiving
  received : row.incarnation.recv.next = recvNext
  recvEdge : row.incarnation.recv.edge.val = recvNext.val + room
  recvCapacity : LoopbackRing row.recv_buffer
  early : row.early.len = 0#usize
  -- what the two ends agreed on
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  stamps : row.incarnation.agreed.stamps = .Off
  ecn : row.incarnation.agreed.ecn = .Off
  -- timers and the mask of rare features
  retransmitTimer : row.incarnation.timers.retransmit = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  ackTimer : row.incarnation.timers.ack = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  cold : ColdMaskSound row
  warm : coldTx row = false
  limited : row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0

/-- The interface and the socket set around the two rows. `turn` is the row that sends first in the
next poll. -/
structure TableBetween (server client : sockets.TcpHandle) (spare : Option (LoopbackTcpRow × sockets.TcpEntry))
    (i : Net.Iface) (ss : Net.Sockets) (serverRow clientRow : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry)
    (turn : Usize) : Prop where
  quiet : BareIpLoopbackStackQuiet i.stack
  ifaceNow : i.now = loopbackZeroInstant
  unchanged : i.changed = false
  config : ss.config_gen = i.stack.config_gen
  udpError : ss.udp.udp.send_error = none
  noUdp : NoUdpSocket ss.udp
  rows : ss.tcp.host.rows = loopbackTcpRowsOf serverRow clientRow (spare.map Prod.fst)
  entries : ss.tcp.entries.val = loopbackEntriesList serverEntry clientEntry (spare.map Prod.snd)
  count : ss.tcp.count.val = 2 + spare.toList.length
  clock : ss.tcp.host.clock = 0#u64
  micros : ss.tcp.host.micros = 0#u64
  turn : ss.tcp.host.turn = turn
  mtu : ss.tcp.host.device_mtu = 1500#u32
  owed : ss.tcp.host.owed_len = 0#usize
  deferred : ss.tcp.host.deferred_mask = 0#u8
  prepared : ss.tcp.host.prepared = .Nothing
  reportsOwed : ss.tcp.host.reports_owed = false
  cookie : ss.tcp.host.cookie_sent_at = none
  tableNow : ss.tcp.now = 0#u64
  input : ss.tcp.input = false
  touched : ss.tcp.touched = false
  called : ss.tcp.called = false
  reported : ss.tcp.reported = false
  pending : ss.tcp.pending = false
  room : ss.tcp.room_given = false
  -- the two handles, and the mint of the server's
  serverSlot : server.row = 0#u32
  serverMinted : server.tag ≠ 0#u64
  serverNamed : serverEntry.state = .Named
  serverTag : serverEntry.tag = server.tag
  serverOpened : serverEntry.opened = some serverRow.generation
  serverGeneration : serverEntry.generation < core.num.U32.MAX
  serverMint : sockets.tag_of ss.tcp.set serverEntry.generation = ok server.tag
  clientSlot : client.row = 1#u32
  clientMinted : client.tag ≠ 0#u64
  clientNamed : clientEntry.state = .Named
  clientTag : clientEntry.tag = client.tag
  clientOpened : clientEntry.opened = some clientRow.generation
  -- the third row, if there is one, only listens
  spareQuiet : ∀ row entry, spare = some (row, entry) → row.incarnation.state = .Listen ∧ row.owes = false ∧
    0#u64 < row.incarnation.timers.wake ∧ row.reports.pending = false ∧ entry.state = .Named

/-- The server has acknowledged the second `hello` and the client has that ACK. -/
structure AfterSend (server client : sockets.TcpHandle) (serverPort clientPort : U16)
    (spare : Option (LoopbackTcpRow × sockets.TcpEntry)) (i : Net.Iface) (ss : Net.Sockets) where
  (serverRow clientRow : LoopbackTcpRow)
  (serverEntry clientEntry : sockets.TcpEntry)
  (serverSeq clientSeq : U64)
  table : TableBetween server client spare i ss serverRow clientRow serverEntry clientEntry 1#usize
  serverBound : serverSeq.val < 2 ^ 34
  clientBound : clientSeq.val < 2 ^ 34
  server : RowBetween serverRow .Established serverPort clientPort serverSeq clientSeq 8186 8180
  serverFin : serverRow.incarnation.send.fin = .None ∧ serverRow.incarnation.recv.fin = false
  serverReports : serverRow.reports = conn.Reports.EMPTY
  serverWaits : serverRow.incarnation.timers.time_wait = seq.FAR
  serverSends : LoopbackRing serverRow.send_buffer
  serverRuns : LoopbackRuns serverRow.early
  holds : Holds serverRow
  client : RowBetween clientRow .Established clientPort serverPort clientSeq serverSeq 8180 8186
  clientFin : clientRow.incarnation.send.fin = .None ∧ clientRow.incarnation.recv.fin = false
  clientWaits : clientRow.incarnation.timers.time_wait = seq.FAR
  clientEmpty : clientRow.recv_buffer.len = 0#usize
  clientHot : clientRow.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0
  clientCalm : clientRow.incarnation.congestion.recovery = .None

/-- The server has the client's FIN behind the unread octets, and the client has the ACK of it. -/
structure AfterFin (server client : sockets.TcpHandle) (serverPort clientPort : U16)
    (spare : Option (LoopbackTcpRow × sockets.TcpEntry)) (i : Net.Iface) (ss : Net.Sockets) where
  (serverRow clientRow : LoopbackTcpRow)
  (serverEntry clientEntry : sockets.TcpEntry)
  (serverSeq clientSeq clientFinAt : U64)
  table : TableBetween server client spare i ss serverRow clientRow serverEntry clientEntry 1#usize
  serverBound : serverSeq.val < 2 ^ 34
  clientBound : clientSeq.val < 2 ^ 34 + 1
  finAt : clientSeq.val = clientFinAt.val + 1
  server : RowBetween serverRow .CloseWait serverPort clientPort serverSeq clientSeq 8186 8179
  serverFin : serverRow.incarnation.send.fin = .None ∧ serverRow.incarnation.recv.fin = true
  serverReports : serverRow.reports = conn.Reports.EMPTY
  serverWaits : serverRow.incarnation.timers.time_wait = seq.FAR
  serverHot : serverRow.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  serverSends : LoopbackRing serverRow.send_buffer
  serverRuns : LoopbackRuns serverRow.early
  holds : Holds serverRow
  client : RowBetween clientRow .FinWait2 clientPort serverPort clientSeq serverSeq 8179 8186
  clientFin : clientRow.incarnation.send.fin = .Sent clientFinAt ∧ clientRow.incarnation.recv.fin = false
  clientWaits : clientRow.incarnation.timers.time_wait = seq.FAR
  clientEmpty : clientRow.recv_buffer.len = 0#usize

/-- The server's row is CLOSED. Its handle still names it and its octets are still there. -/
structure AfterClose (server client : sockets.TcpHandle) (spare : Option (LoopbackTcpRow × sockets.TcpEntry))
    (i : Net.Iface) (ss : Net.Sockets) where
  (serverRow clientRow : LoopbackTcpRow)
  (serverEntry clientEntry : sockets.TcpEntry)
  table : TableBetween server client spare i ss serverRow clientRow serverEntry clientEntry
    (loopbackEchoClientTurn (spare.map Prod.fst))
  closed : serverRow.incarnation.state = .Closed
  owned : serverRow.orphaned = false
  finished : serverRow.incarnation.recv.fin = true
  serverSends : LoopbackRing serverRow.send_buffer
  serverRuns : LoopbackRuns serverRow.early
  holds : Holds serverRow
  recvCapacity : LoopbackRing serverRow.recv_buffer
  serverNow : serverRow.now = 0#u64
  serverOwes : serverRow.owes = false
  serverReset : serverRow.reset = .None
  serverReports : serverRow.reports.pending = false
  serverSent : serverRow.incarnation.send.fin = .None
  sendEmpty : serverRow.send_buffer.len = 0#usize
  sendRing : RingWf (bufLaw vecTcpStorageLaws) serverRow.send_buffer
  clientWaits : clientRow.incarnation.state = .TimeWait
  clientRing : RingWf (bufLaw vecTcpStorageLaws) clientRow.send_buffer

/-- The third row is the listener's fresh one, under the handle the accept got. -/
def SpareListens (spare : Option (LoopbackTcpRow × sockets.TcpEntry)) (listener : Option sockets.TcpHandle) (port : U16) :
    Prop :=
  ∀ handle, listener = some handle → handle.row = 2#u32 ∧
    ∃ row, spare = some (row, loopbackRearmedListenerEntry handle.tag port) ∧ row.incarnation.state = .Listen ∧
      RingWf (bufLaw vecTcpStorageLaws) row.send_buffer

/-! ## The parts -/

/-- Part 2: the client's FIN behind six unread octets. -/
def PeerFinRuns : Prop :=
  ∀ {server client : sockets.TcpHandle} {serverPort clientPort : U16} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {i : Net.Iface} {ss : Net.Sockets}, serverPort ≠ clientPort →
    AfterSend server client serverPort clientPort spare i ss →
      ∃ i' ss', Nonempty (PeerFin client i ss i' ss') ∧
        Nonempty (AfterFin server client serverPort clientPort spare i' ss')

/-- Part 3: from the server's close to CLOSED, on a row that keeps its handle. -/
def RowClosesRuns : Prop :=
  ∀ {server client : sockets.TcpHandle} {serverPort clientPort : U16} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {i : Net.Iface} {ss : Net.Sockets}, serverPort ≠ clientPort →
    AfterFin server client serverPort clientPort spare i ss →
      ∃ i' ss', Nonempty (RowCloses server i ss i' ss') ∧ Nonempty (AfterClose server client spare i' ss')

/-- Part 4: the read of the CLOSED row, the end after it, the release, and the row's next socket. -/
def ClosedReadRuns : Prop :=
  ∀ {server client : sockets.TcpHandle} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} {i : Net.Iface}
    {ss : Net.Sockets} (port : U16) (listener : Option sockets.TcpHandle) (out : Slice U8), 6 ≤ out.length →
    SpareListens spare listener port → AfterClose server client spare i ss →
      ∃ r : ClosedRead server client out ss, r.Facts ∧ StillListens listener r.reuse.reused

/-- The end with octets unread, from the state after the second send. -/
theorem unread_end_of_parts (fin : PeerFinRuns) (closes : RowClosesRuns) (read : ClosedReadRuns)
    {server client : sockets.TcpHandle} {serverPort clientPort : U16} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {iface0 i : Net.Iface} {ss s₃ : Net.Sockets} (distinct : serverPort ≠ clientPort) (listener : Option sockets.TcpHandle)
    (out : Slice U8) (fits : 6 ≤ out.length) (listens : SpareListens spare listener serverPort)
    (send : SecondSend client iface0 ss i s₃) (after : AfterSend server client serverPort clientPort spare i s₃) :
    ∃ last : UnreadEnd server client hello out iface0 ss, last.Facts ∧ StillListens listener last.reuse.reused := by
  obtain ⟨i₆, s₆, ⟨fin⟩, ⟨afterFin⟩⟩ := fin distinct after
  obtain ⟨i₉, s₉, ⟨closes⟩, ⟨afterClose⟩⟩ := closes distinct afterFin
  obtain ⟨read, facts, still⟩ := read serverPort listener out fits listens afterClose
  exact ⟨unreadOf after.table.serverMinted after.table.clientMinted send fin closes read
      (UScalar.eq_of_val_eq (facts.count.trans send.all.symm)),
    unreadOf_facts _ _ send fin closes read facts _, still⟩

#print axioms unread_end_of_parts

end StackGlue.Poll.TcpLoopback
