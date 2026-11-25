import TcpLayerTopFrameRow
import TcpLayerTopDataRfc

/-! # What each field of `RowMatchesInc` reads of the logs (`TcpLayerTopFrameObs`)

A step appends events `sfx` to the own events of a record's last log `inc`
(`Inc.appendOwn`) and events to the call log (`l` to `l'`). The fields of
`RowMatchesInc` read the logs only through a few observers. `Obs` groups
them; `Obs.Kept o nm l inc l' sfx` says the step keeps group `o`:

* `names`: every record name stays named; `awaits`: record `nm`'s awaited
  bound is unchanged.
* `live`: the log stays live (not ended, not awaiting the RST close, no
  pending abort, no ABORT call, the connection live).
* `owed`, `obl`: the owed replies are unchanged; no pending endpoint
  obligation stays so.
* `bytesSent`, `phase`, `calls` (the user-call observers: LISTEN state,
  CLOSE, the per-connection settings), `syns` (the SYN observers and
  ESTABLISHED), `stateFlags` (TIME-WAIT, CLOSING, LAST-ACK, our FIN acked),
  `snd` (send state, our FIN, the octets sent, the octets acknowledged),
  `streams` (the send and receive streams, urgent end), `rcv` (receive
  state and the octets received), `rxProc` (processed arrivals),
  `alive` (keep-alive), `rto` (RTO and last send), `ackAllowance`: the
  observers are unchanged.
* `sentAcks`, `stall`: kept with the condition each field uses (the
  receive state's RCV.NXT; an outstanding position); `ts`: the timestamp
  state stays present and keeps TS.Recent, Last.ACK.sent, its record time and
  its validity (a sent segment moves only its last-segment time).
* `pfx`: the endpoint log only grows at its end.
* `pathRoom`, `listenLog`, `listenCarried`: the path MTU floor and the
  LISTEN log facts are kept.
* `congF`, `ecnF`, `karnF`: the congestion, ECN and Karn fields, whose
  statements quantify over log indices, are kept for every row.

Each group's `Kept` composes (`Obs.Kept.trans`), so the events of a step can
be taken one at a time. `Fld.logReads f`: the groups field `f` reads.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The log `inc` with `sfx` appended to its own events. -/
def Inc.appendOwn (inc : Inc Msg) (sfx : List (Ev Msg)) : Inc Msg :=
  { inc with own := inc.own ++ sfx }

@[simp] theorem appendOwn_agreed (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).agreed = inc.agreed := rfl

@[simp] theorem appendOwn_start (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).start = inc.start := rfl

@[simp] theorem appendOwn_pair (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).pair = inc.pair := rfl

@[simp] theorem appendOwn_carried (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).carried = inc.carried := rfl

theorem appendOwn_log (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).log = inc.log ++ sfx := by
  show inc.carried ++ (inc.own ++ sfx) = (inc.carried ++ inc.own) ++ sfx
  rw [List.append_assoc]

theorem appendOwn_entries (inc : Inc Msg) (sfx : List (Ev Msg)) :
    entries (Inc.appendOwn inc sfx).log = entries inc.log ++ entries sfx := by
  rw [appendOwn_log, TcpLayerTopDataRfc.entries_append]

theorem appendOwn_proto (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).proto = inc.proto ++ proj (entries sfx) := by
  show proj (entries (Inc.appendOwn inc sfx).log) = proj (entries inc.log) ++ proj (entries sfx)
  rw [appendOwn_entries, TcpLayerTopDataRfc.proj_append]

theorem appendOwn_nil (inc : Inc Msg) : Inc.appendOwn inc [] = inc := by
  cases inc; simp [Inc.appendOwn]

theorem appendOwn_appendOwn (inc : Inc Msg) (s1 s2 : List (Ev Msg)) :
    Inc.appendOwn (Inc.appendOwn inc s1) s2 = Inc.appendOwn inc (s1 ++ s2) := by
  simp [Inc.appendOwn, List.append_assoc]

/-- The receive-window facts `rcv_sync` states of the ACKs sent, against
RCV.NXT `n` and the right edge `e`. -/
def SentAcksOk (a : Agreed) (p : List Event) (n e : Nat) : Prop :=
  (∀ w ∈ sentAcks a p, ∀ y,
    le32 (UInt32.ofNat n) y = true →
    inRange32 w.1 w.2 y = true →
    inRange32 (UInt32.ofNat n) (e - n) y = true) ∧
  (∀ sa ∈ TcpProtoSpec.sentAcks a p, ∀ w,
    TcpProtoSpec.remainingWindow (UInt32.ofNat n) sa = some w →
    w.1 = UInt32.ofNat n ∧ w.2 ≤ e - n)

/-- The LISTEN facts `listen_sync` states of the logs, for the bound `b` and
the local port `port`. -/
def ListenLog (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg)
    (b : Option AddressesRoutes.Address) (port : UInt16) : Prop :=
  listens inc.log = true ∧
  listening (entries inc.log) = true ∧
  inc.proto = [] ∧
  awaitsAt nm (toHostLog l) = some ⟨b, port, none⟩ ∧
  (∀ e ∈ entries inc.log,
    match e with
    | .user _ (.openPassive la) => la = b
    | .user _ .status => True
    | .user _ (.receive []) => True
    | .user _ (.setNagle _) | .user _ (.setCubic _) | .user _ (.setR2 _)
    | .user _ (.setUserTimeout _) | .user _ (.setKeepAlive _ _)
    | .user _ (.setReports _) | .user _ (.setDiffserv _) | .user _ (.setTtl _) => True
    | .refused _ (.openActive ..) _ => False
    | .refused _ _ _ => True
    | _ => False) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

/-- A group of log observers read by fields of `RowMatchesInc`. -/
inductive Obs where
  | names | awaits | live | owed | obl | bytesSent | phase | calls | syns | stateFlags
  | snd | streams | rcv | sentAcks | ts | rxProc | alive | rto | stall | pfx
  | congF | ecnF | karnF | pathRoom | ackAllowance | listenLog | listenCarried
  deriving DecidableEq, Repr

/-- Field `f` holds after the step for every row it holds for before. -/
def FieldKept (f : Fld) (nm : Nat) (l l' : List (CallsEv Msg)) (inc inc' : Inc Msg) : Prop :=
  ∀ (Bf Rn : Type) (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn),
    f.holds lwB lwE l nm row inc → f.holds lwB lwE l' nm row inc'

/-- The step from `l` and `inc` to `l'` and `inc.appendOwn sfx` keeps group `o` (by cases; `Obs.Kept`). -/
def keptOf (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (sfx : List (Ev Msg)) : Obs → Prop
  | .names => ∀ n, n ∈ names (toHostLog l) → n ∈ names (toHostLog l')
  | .awaits => awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l)
  | .live =>
    (ended inc.proto = false → ended (Inc.appendOwn inc sfx).proto = false) ∧
    (awaitingRstClose inc.proto = false → awaitingRstClose (Inc.appendOwn inc sfx).proto = false) ∧
    (pendingAbort inc.agreed inc.proto = false → pendingAbort inc.agreed (Inc.appendOwn inc sfx).proto = false) ∧
    ((entries inc.log).any TcpProtoSpec.Entry.abortCall = false → (entries (Inc.appendOwn inc sfx).log).any TcpProtoSpec.Entry.abortCall = false) ∧
    (connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true →
      connectionLive inc.agreed (entries (Inc.appendOwn inc sfx).log) inc.start.isReopened = true)
  | .owed => owedReplies inc.agreed (Inc.appendOwn inc sfx).proto = owedReplies inc.agreed inc.proto
  | .obl =>
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened →
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries (Inc.appendOwn inc sfx).log) inc.start.isReopened
  | .bytesSent => ∀ t, bytesSent (Inc.appendOwn inc sfx).proto t = bytesSent inc.proto t
  | .phase => phase inc.agreed (Inc.appendOwn inc sfx).proto = phase inc.agreed inc.proto
  | .calls =>
    listening (entries (Inc.appendOwn inc sfx).log) = listening (entries inc.log) ∧
    listens (Inc.appendOwn inc sfx).log = listens inc.log ∧
    (entries (Inc.appendOwn inc sfx).log).any TcpProtoSpec.Entry.closeCall = (entries inc.log).any TcpProtoSpec.Entry.closeCall ∧
    nagleOn tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = nagleOn tcpEndpointConfig (entries inc.log) ∧
    cubicOn (entries (Inc.appendOwn inc sfx).log) = cubicOn (entries inc.log) ∧
    r2Now tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = r2Now tcpEndpointConfig (entries inc.log) ∧
    userTimeoutNow (entries (Inc.appendOwn inc sfx).log) = userTimeoutNow (entries inc.log) ∧
    keepAliveNow tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = keepAliveNow tcpEndpointConfig (entries inc.log) ∧
    reportsOn tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = reportsOn tcpEndpointConfig (entries inc.log) ∧
    diffservNow tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = diffservNow tcpEndpointConfig (entries inc.log) ∧
    ttlNow tcpEndpointConfig (entries (Inc.appendOwn inc sfx).log) = ttlNow tcpEndpointConfig (entries inc.log) ∧
    openedPassively (entries (Inc.appendOwn inc sfx).log) = openedPassively (entries inc.log)
  | .syns =>
    ourSyns (Inc.appendOwn inc sfx).proto = ourSyns inc.proto ∧
    peerSyns (Inc.appendOwn inc sfx).proto = peerSyns inc.proto ∧
    peerSyn (Inc.appendOwn inc sfx).proto = peerSyn inc.proto ∧
    passiveOpen (Inc.appendOwn inc sfx).proto = passiveOpen inc.proto ∧
    crossingSyns (Inc.appendOwn inc sfx).proto = crossingSyns inc.proto ∧
    crossingOptionsSettled (Inc.appendOwn inc sfx).proto = crossingOptionsSettled inc.proto ∧
    established inc.agreed (Inc.appendOwn inc sfx).proto = established inc.agreed inc.proto
  | .stateFlags =>
    timeWait inc.agreed (Inc.appendOwn inc sfx).proto = timeWait inc.agreed inc.proto ∧
    closing inc.agreed (Inc.appendOwn inc sfx).proto = closing inc.agreed inc.proto ∧
    lastAck inc.agreed (Inc.appendOwn inc sfx).proto = lastAck inc.agreed inc.proto ∧
    ourFinAcked inc.agreed (Inc.appendOwn inc sfx).proto = ourFinAcked inc.agreed inc.proto
  | .snd =>
    sndState inc.agreed (Inc.appendOwn inc sfx).proto = sndState inc.agreed inc.proto ∧
    ourFinSeq (Inc.appendOwn inc sfx).proto = ourFinSeq inc.proto ∧
    (∀ y, sentBefore inc.agreed (Inc.appendOwn inc sfx).proto y = sentBefore inc.agreed inc.proto y) ∧
    ackedStreamOffset inc.agreed (Inc.appendOwn inc sfx).proto = ackedStreamOffset inc.agreed inc.proto
  | .streams =>
    sendStream (entries (Inc.appendOwn inc sfx).log) = sendStream (entries inc.log) ∧
    written (entries (Inc.appendOwn inc sfx).log) = written (entries inc.log) ∧
    sentNew inc.agreed (entries (Inc.appendOwn inc sfx).log) = sentNew inc.agreed (entries inc.log) ∧
    receivedStream (entries (Inc.appendOwn inc sfx).log) = receivedStream (entries inc.log) ∧
    urgentEndOffset (entries (Inc.appendOwn inc sfx).log) = urgentEndOffset (entries inc.log)
  | .rcv =>
    receiveState inc.agreed (Inc.appendOwn inc sfx).proto = receiveState inc.agreed inc.proto ∧
    peerFinSeq inc.agreed (Inc.appendOwn inc sfx).proto = peerFinSeq inc.agreed inc.proto ∧
    rcvUpOffset inc.agreed (Inc.appendOwn inc sfx).proto = rcvUpOffset inc.agreed inc.proto ∧
    rcvdData inc.agreed (Inc.appendOwn inc sfx).proto = rcvdData inc.agreed inc.proto ∧
    peerOctets inc.agreed (Inc.appendOwn inc sfx).proto = peerOctets inc.agreed inc.proto ∧
    acceptedBytes inc.agreed (Inc.appendOwn inc sfx).proto = acceptedBytes inc.agreed inc.proto ∧
    recvOctets inc.agreed (Inc.appendOwn inc sfx).proto = recvOctets inc.agreed inc.proto
  | .sentAcks =>
    receiveState inc.agreed (Inc.appendOwn inc sfx).proto = receiveState inc.agreed inc.proto ∧
    ∀ n e, (∀ rs, receiveState inc.agreed inc.proto = some rs → rs.next = UInt32.ofNat n) →
      SentAcksOk inc.agreed inc.proto n e → SentAcksOk inc.agreed (Inc.appendOwn inc sfx).proto n e
  | .ts =>
    ((tsState inc.agreed inc.proto).isSome = true →
      (tsState inc.agreed (Inc.appendOwn inc sfx).proto).isSome = true) ∧
    ∀ tc', tsState inc.agreed (Inc.appendOwn inc sfx).proto = some tc' →
      ∃ tc, tsState inc.agreed inc.proto = some tc ∧ tc'.st.tsRecent = tc.st.tsRecent ∧
        tc'.st.lastAckSent = tc.st.lastAckSent ∧ tc'.lastRecordMs = tc.lastRecordMs ∧
        tc'.st.tsRecentValid = tc.st.tsRecentValid
  | .rxProc =>
    (rxs (Inc.appendOwn inc sfx).proto).filter (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) ∧
    (rxs (Inc.appendOwn inc sfx).proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      (rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)
  | .alive =>
    keepAlivesUnanswered inc.agreed (Inc.appendOwn inc sfx).proto = keepAlivesUnanswered inc.agreed inc.proto ∧
    lastKeepAliveTime inc.agreed (Inc.appendOwn inc sfx).proto = lastKeepAliveTime inc.agreed inc.proto ∧
    probesAnswered inc.agreed (Inc.appendOwn inc sfx).proto = probesAnswered inc.agreed inc.proto
  | .rto =>
    rtoAfter tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc sfx).log) = rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
    ∀ y, lastSend tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc sfx).log) y = lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y
  | .stall =>
    sndState inc.agreed (proj (entries (Inc.appendOwn inc sfx).log)) = sndState inc.agreed (proj (entries inc.log)) ∧
    ∀ y, outstanding (sndState inc.agreed (proj (entries inc.log))) y = true →
      stalledSince inc.agreed (entries (Inc.appendOwn inc sfx).log) y = stalledSince inc.agreed (entries inc.log) y ∧
      probeTransmissions inc.agreed (entries (Inc.appendOwn inc sfx).log) y = probeTransmissions inc.agreed (entries inc.log) y ∧
      ∀ k, sameStall inc.agreed (entries inc.log) y k (entries inc.log).length → sameStall inc.agreed (entries (Inc.appendOwn inc sfx).log) y k (entries (Inc.appendOwn inc sfx).log).length
  | .pfx => ∃ s, (entries (Inc.appendOwn inc sfx).log) = (entries inc.log) ++ s
  | .congF => FieldKept .cong_sync nm l l' inc (Inc.appendOwn inc sfx)
  | .ecnF => FieldKept .ecn_sync nm l l' inc (Inc.appendOwn inc sfx)
  | .karnF => FieldKept .karn_sync nm l l' inc (Inc.appendOwn inc sfx)
  | .pathRoom =>
    (∀ e ∈ inc.proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) →
    (∀ e ∈ (Inc.appendOwn inc sfx).proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
  | .ackAllowance => ackAllowance inc.agreed (Inc.appendOwn inc sfx).proto = ackAllowance inc.agreed inc.proto
  | .listenLog => ∀ b port, ListenLog l nm inc b port → ListenLog l' nm (Inc.appendOwn inc sfx) b port
  | .listenCarried => listenCarried inc.agreed (Inc.appendOwn inc sfx).log = listenCarried inc.agreed inc.log

/-- The step from `l` and `inc` to `l'` and `inc.appendOwn sfx` keeps group `o`. -/
def Obs.Kept (o : Obs) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (sfx : List (Ev Msg)) : Prop :=
  keptOf nm l inc l' sfx o

/-- The groups of log observers field `f` reads. -/
def Fld.logReads : Fld → List Obs
  | .in_names => [.names]
  | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call => [.live]
  | .no_owed_rst | .owed_sync => [.owed]
  | .no_pending_obl => [.obl]
  | .sent_le_now => [.bytesSent]
  | .pair_eq | .syn_recv_reopened | .syn_recv_not_resumed | .fin_in_closing | .receive_mss_ok
  | .syn_unacked_no_text | .early_above_next => []
  | .phase_eq => [.phase]
  | .listening_eq | .fin_called_iff | .settings_sync => [.calls]
  | .listen_sync => [.listenLog]
  | .syn_sent_syns | .syn_recv_passive | .agreed_scaling_sync | .unsent_syn_no_syns
  | .agreed_sync | .our_syns_ws | .syn_ack_peer_sync | .ecn_setup_syn_ack => [.syns]
  | .syn_recv_listen_carried => [.listenCarried, .awaits]
  | .live_sync => [.live, .calls]
  | .state_sync => [.stateFlags]
  | .fin_sent_iff | .snd_sync | .sent_before => [.snd]
  | .rcv_sync => [.rcv, .sentAcks]
  | .rx_ack_window_sync => [.rxProc]
  | .rx_urgent_sync | .recv_buf_bytes | .rx_urgent_floor => [.rcv, .streams]
  | .ts_sync => [.ts, .bytesSent]
  | .cong_sync => [.congF]
  | .ecn_sync => [.ecnF]
  | .path_room => [.pathRoom]
  | .urgent_sync => [.streams, .snd]
  | .alive_sync => [.alive, .rxProc]
  | .ack_allowance_sync => [.ackAllowance, .owed]
  | .retrans_sync => [.stall, .pfx, .calls]
  | .rto_sync | .retrans_timer_ge_lastSend => [.rto]
  | .karn_sync => [.karnF]
  | .written_eq | .send_buf_bytes => [.streams]
  | .recv_early_bytes => [.rcv]

end TcpLayerTopFrame
