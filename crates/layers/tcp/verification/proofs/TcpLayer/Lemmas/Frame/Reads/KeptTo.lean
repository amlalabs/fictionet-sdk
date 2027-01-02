import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-! # What each field of `RowMatchesInc` reads (`TcpLayerTopFrameReads`)

## The row

`Part`: the parts of a `conn.Conn` row that some field of `RowMatchesInc`
reads. Most are one row field; a part groups fields that the same
`RowMatchesInc` fields read together (`sendWl` is SND.WL1 and SND.WL2,
`ecnState` the ECN flags other than `enabled`, `sendColdLoss` the loss
episode bookkeeping). `Part.Same p row row'` says `row'` keeps part `p` of
`row`: equal, except `now`, which only has to grow (every field reads the
row's clock only through upward-closed facts: `sent_le_now` and `ts_sync`).

`Fld.rowReads f`: the parts field `f` reads. `Fld.row_frame`: a field holds
for `row'` against the same log when it holds for `row` and `row'` keeps every
part it reads. Lean checks each `rowReads` list: a part left out of it makes
`row_frame` fail for that field.
-/

/-- A part of a row read by a refinement or slot invariant. -/
inductive Part where
  | state | orphaned | ended | ends | bound | now | opened | reopenFromTw | agreed | offerTs
  | ecnEnabled | ecnState
  | sendIss | sendUna | sendNext | sendMax | sendWindow | sendTaken | sendEdge | sendWl | sendMaxWindow | sendFin
  | sendBuffer
  | recvNext | recvEdge | recvIrs | recvFin | recvBuffer | recvEarly | recvUrgent | recvUnack
  | recvColdUrgent | recvColdTs | recvColdFin
  | sendColdTs | sendColdLoss | sendColdUrgent
  | rxAckWindow | tsRecent | lastAckSent | ackOwed
  | nagle | ccAlgorithm | retransLimits | retransState | userTimeoutMs | keepAliveMs
  | reportsEnabled | tos | hopLimit
  | congestion | cubic | repair | timersAck | timersRetransmit
  | probesUnanswered | idle | lastHeard | keepAliveFrom | keepAliveOwed | probeAnswered | retrySince
  | rtt | karn | settingsRead | crossing
  | probes | resend | recvColdLast | recvColdInvalidAck | listenerPort
  deriving DecidableEq, Repr

/-- The parts of the row field `f` reads. -/
def Fld.rowReads : Fld → List Part
  | .in_names | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call
  | .no_owed_rst | .no_pending_obl | .our_syns_ws | .path_room | .stream_closed => []
  | .sent_le_now => [.now]
  | .pair_eq => [.state, .ends]
  | .phase_eq => [.state, .sendIss, .sendMax]
  | .listening_eq | .syn_recv_not_resumed | .live_sync | .state_sync => [.state]
  | .listen_sync => [.state, .bound, .ends]
  | .syn_sent_syns => [.state, .agreed, .offerTs, .ecnEnabled, .recvBuffer]
  | .syn_recv_crossing_offer => [.state, .offerTs, .crossing]
  | .syn_recv_passive => [.state, .opened, .reopenFromTw]
  | .syn_recv_reopened | .syn_recv_reopen_log => [.state, .reopenFromTw]
  | .syn_recv_listen_carried => [.state, .opened, .bound, .ends]
  | .agreed_scaling_sync | .agreed_sack_sync | .crossing_offers =>
    [.state, .agreed]
  | .repair_sack_sync => [.state, .agreed, .repair]
  | .fin_called_iff | .fin_in_closing | .fin_sent_iff => [.state, .sendFin]
  | .snd_sync =>
    [.state, .sendIss, .sendMax, .sendUna, .sendMaxWindow, .sendWl, .sendWindow, .recvIrs]
  | .edge_sync =>
    [.state, .sendIss, .sendUna, .sendWl, .sendWindow, .sendTaken, .sendEdge]
  | .unsent_syn_no_syns => [.state, .sendMax, .sendIss, .sendMaxWindow, .sendWl, .recvIrs]
  | .rcv_sync => [.state, .recvNext, .recvFin, .recvEdge, .recvEarly, .recvColdFin]
  | .window_offered => [.state, .recvNext, .recvEdge]
  | .rx_ack_window_sync => [.state, .rxAckWindow]
  | .invalid_ack_sync => [.state, .recvColdInvalidAck]
  | .passive_binding_sync => [.listenerPort, .bound]
  | .release_orphaned => [.orphaned, .ended]
  | .rx_urgent_sync | .rx_urgent_floor =>
    [.state, .recvFin, .recvColdUrgent, .recvUrgent, .recvIrs]
  | .agreed_sync | .receive_mss_ok | .device_mss_sync => [.state, .agreed, .ends]
  | .smss_le_send_mss => [.state, .agreed, .congestion]
  | .v6_device => [.state, .ends]
  | .ts_sync =>
    [.state, .agreed, .sendColdTs, .now, .tsRecent, .lastAckSent, .recvColdTs, .recvNext,
      .recvEdge]
  | .settings_sync =>
    [.nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .keepAliveMs, .reportsEnabled,
      .tos, .hopLimit, .opened]
  | .cong_sync =>
    [.state, .congestion, .agreed, .ends, .sendUna, .sendMax, .sendColdLoss, .rxAckWindow]
  | .cubic_sync => [.state, .cubic, .ccAlgorithm, .congestion, .sendIss, .sendUna]
  | .ecn_sync =>
    [.state, .agreed, .ecnState, .sendUna, .sendIss, .sendMax, .sendFin, .timersRetransmit]
  | .owed_sync =>
    [.state, .ackOwed, .recvNext, .recvEdge, .sendNext, .sendIss, .sendUna, .sendMax, .resend]
  | .syn_unacked_no_text => [.state, .sendUna, .sendIss, .sendBuffer]
  | .syn_unacked_fin_sent => [.state, .sendUna, .sendIss, .sendFin]
  | .early_fin_below_edge => [.state, .recvFin, .recvEdge, .recvColdFin]
  | .syn_unacked_syn_acks => [.state, .agreed, .sendUna, .sendIss]
  | .syn_ack_ts_stamps => [.state, .agreed]
  | .syn_sent_edge => [.state, .recvNext, .recvEdge]
  | .syn_ack_ts_offer => [.state, .agreed, .sendUna, .sendIss]
  | .unacked_rx_le => [.state, .recvNext, .recvEdge]
  | .syn_ack_peer_sync => [.state, .sendUna, .sendIss, .recvNext]
  | .ecn_setup_syn_ack => [.state, .agreed, .sendUna, .sendIss]
  | .urgent_sync => [.state, .sendColdUrgent, .sendIss]
  | .alive_sync =>
    [.state, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .sendWindow, .probeAnswered,
      .sendUna, .sendMax]
  | .ack_allowance_sync =>
    [.state, .recvUnack, .ackOwed, .recvBuffer, .recvEdge, .recvNext, .agreed]
  | .ack_owed_read => [.state, .ackOwed]
  | .ack_timer_unacked => [.state, .timersAck, .recvUnack]
  | .syn_probe_unanswered => [.state, .sendUna, .sendIss, .probeAnswered]
  | .tw_una_max => [.state, .sendUna, .sendMax, .keepAliveOwed]
  | .tw_retransmit_clear => [.state, .timersRetransmit]
  | .settings_reads => [.settingsRead]
  | .retrans_sync =>
    [.state, .sendUna, .sendMax, .retransState, .sendWindow]
  | .window_probe_sync =>
    [.state, .probes, .sendWindow, .sendMax, .sendUna, .sendIss, .sendNext, .sendFin, .sendBuffer]
  | .rto_sync => [.state, .rtt]
  | .retrans_timer_ge_lastSend => [.state, .timersRetransmit, .sendUna, .sendMax]
  | .last_send_rto => [.state]
  | .karn_sync => [.state, .karn, .sendUna, .sendMax, .agreed]
  | .sent_before | .written_eq => [.state, .sendUna, .sendIss, .sendBuffer, .sendMax]
  | .send_buf_bytes => [.state, .sendFin, .sendUna, .sendIss, .sendBuffer]
  | .recv_buf_bytes => [.state, .orphaned, .recvBuffer, .recvNext, .recvFin, .recvIrs, .recvColdUrgent]
  | .recv_early_bytes => [.state, .recvEarly, .recvBuffer, .recvNext, .recvIrs]
  | .early_above_next => [.state, .recvEarly, .recvNext]
  | .kept_fin_backed => [.state, .recvEarly, .recvNext, .recvFin, .recvEdge, .recvColdFin]
  | .early_last_newest => [.state, .recvNext, .recvEarly, .recvColdLast]
  | .orphan_release => [.state, .sendFin, .orphaned, .settingsRead]
  | .ka_owed_rxs_due =>
    [.state, .keepAliveOwed, .sendMax, .sendUna, .probesUnanswered, .keepAliveMs, .now]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- Keeping the CUBIC row fields preserves the epoch bound against the same log. -/
theorem cubicSync_of_same {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : HasFourTuple row'.state = HasFourTuple row.state)
    (timeWait : (row'.state = .TimeWait) = (row.state = .TimeWait))
    (cubic : row'.cc.cubic = row.cc.cubic)
    (algorithm : row'.settings.algorithm = row.settings.algorithm)
    (congestion : row'.congestion = row.congestion)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (sync : rowCubicSync row inc) : rowCubicSync row' inc := by
  simpa only [rowCubicSync, ne_eq, state, timeWait, cubic, algorithm, congestion, iss, una] using sync

/-- The fields `Fld.row_frame` proves case by case; the rest go through their statement. -/
def Fld.rowFrameExplicit : Fld → Bool
  | .snd_sync | .edge_sync | .unsent_syn_no_syns | .repair_sack_sync | .sent_le_now | .syn_ack_ts_offer
  | .unacked_rx_le | .ts_sync | .ecn_sync | .window_probe_sync | .cubic_sync
  | .ack_allowance_sync | .ack_owed_read | .owed_sync | .early_last_newest | .orphan_release | .ka_owed_rxs_due => true
  | _ => false

end

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-! ## What each field of `RowMatchesInc` reads of the logs

A step appends events `sfx` to the own events of a record's last log `inc`
(`Inc.appendOwn`) and events to the call log (`l` to `l'`). The fields of
`RowMatchesInc` read the logs only through a few observers. `Obs` groups
them; `Obs.Kept o nm l inc l' sfx` says the step keeps group `o`. A step
that also swaps the Agreed goes to a log `inc'` of its own;
`Obs.KeptTo o nm l inc l' inc'` says it keeps group `o`, each observer read
under `inc'`'s Agreed after the step and `inc`'s before:

* `names`: every record name stays named; `awaits`: record `nm`'s awaited
  bound is unchanged.
* `live`: the log stays live (not ended, not awaiting the RST close, no
  pending abort, no ABORT call, the connection live).
* `owed`, `obl`: the owed replies are unchanged; no pending endpoint
  obligation stays so.
* `bytesSent`, `phase`, `calls` (the user-call observers: LISTEN state,
  CLOSE, the per-connection settings), `syns` (the SYN observers and
  ESTABLISHED), `stateFlags` (TIME-WAIT, CLOSING, LAST-ACK, our FIN acked),
  `snd` (send state, our FIN, the octets sent, the octets acknowledged, the highest edge offered),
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
* `settingsRead`: the future Timestamps offer and the challenge ACK limit
  and interval are unchanged.
* `congF`, `ecnF`, `karnF`: the congestion, ECN and Karn fields, whose
  statements quantify over log indices, are kept for every row.
* `windowProbes`: the closed window's probe field (`window_probe_sync`) is kept for every row.

Each group's `Kept` composes (`Obs.Kept.trans`), so the events of a step can
be taken one at a time. `Fld.logReads f`: the groups field `f` reads.
-/

/-- The log `inc` with `sfx` appended to its own events. -/
def Inc.appendOwn (inc : Inc Msg) (sfx : List (Ev Msg)) : Inc Msg :=
  { inc with own := inc.own ++ sfx }

@[simp] theorem appendOwn_agreed (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).agreed = inc.agreed := rfl

@[simp] theorem appendOwn_start (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).start = inc.start := rfl

@[simp] theorem appendOwn_pair (inc : Inc Msg) (sfx : List (Ev Msg)) :
    (Inc.appendOwn inc sfx).pair = inc.pair := rfl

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
    | .user _ c => c.isSetting = true
    | .refused _ (.openActive ..) _ => False
    | .refused _ _ _ => True
    | _ => False) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

/-- A group of log observers read by fields of `RowMatchesInc`. -/
inductive Obs where
  | names | awaits | live | owed | obl | bytesSent | phase | calls | syns | stateFlags
  | snd | streams | rcv | sentAcks | ts | rxProc | alive | rto | stall | pfx
  | congF | cubicCa | ecnF | karnF | pathRoom | ackAllowance | listenLog | listenCarried | settingsRead
  | closures
  | ackSince
  | windowProbes
  | newest
  | invalidAckAt
  /-- Whether the log released its name (RELEASE). -/
  | released
  deriving DecidableEq, Repr

/-- Field `f` holds after the step for every row it holds for before. -/
def FieldKept (deviceMtu : Aeneas.Std.U32) (f : Fld) (nm : Nat) (l l' : List (CallsEv Msg)) (inc inc' : Inc Msg) : Prop :=
  ∀ (Bf Rn : Type) (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn),
    f.holds deviceMtu lwB lwE l nm row inc → f.holds deviceMtu lwB lwE l' nm row inc'

/-- The step from `l` and `inc` to `l'` and `inc'` keeps group `o` (by cases), with `a'`
the new log's Agreed and `r'` whether it is reopened (`Obs.Kept`, `Obs.KeptTo`). -/
def keptOf (deviceMtu : Aeneas.Std.U32) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (a' : Agreed) (r' : Bool) (inc' : Inc Msg) : Obs → Prop
  | .names => ∀ n, n ∈ names (toHostLog l) → n ∈ names (toHostLog l')
  | .awaits => awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l)
  | .live =>
    (ended inc.proto = false → ended inc'.proto = false) ∧
    (awaitingRstClose inc.proto = false → awaitingRstClose inc'.proto = false) ∧
    (pendingAbort inc.agreed inc.proto = false → pendingAbort a' inc'.proto = false) ∧
    ((entries inc.log).any TcpProtoSpec.Entry.abortCall = false → (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false) ∧
    (connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true →
      connectionLive a' (entries inc'.log) r' = true)
  | .owed => owedReplies a' inc'.proto = owedReplies inc.agreed inc.proto
  | .obl =>
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
        (inc.own.any Ev.isRebuilt) →
      NoPendingEndpointObligations tcpEndpointConfig a' (entries inc'.log) r' (inc'.own.any Ev.isRebuilt)
  | .bytesSent => ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t
  | .phase => phase a' inc'.proto = phase inc.agreed inc.proto
  | .calls =>
    listening (entries inc'.log) = listening (entries inc.log) ∧
    listens inc'.log = listens inc.log ∧
    (entries inc'.log).any TcpProtoSpec.Entry.closeCall = (entries inc.log).any TcpProtoSpec.Entry.closeCall ∧
    nagleOn tcpEndpointConfig (entries inc'.log) = nagleOn tcpEndpointConfig (entries inc.log) ∧
    cubicOn (entries inc'.log) = cubicOn (entries inc.log) ∧
    r2Now tcpEndpointConfig (entries inc'.log) = r2Now tcpEndpointConfig (entries inc.log) ∧
    userTimeoutNow (entries inc'.log) = userTimeoutNow (entries inc.log) ∧
    keepAliveNow tcpEndpointConfig (entries inc'.log) = keepAliveNow tcpEndpointConfig (entries inc.log) ∧
    reportsOn tcpEndpointConfig (entries inc'.log) = reportsOn tcpEndpointConfig (entries inc.log) ∧
    diffservNow tcpEndpointConfig (entries inc'.log) = diffservNow tcpEndpointConfig (entries inc.log) ∧
    ttlNow tcpEndpointConfig (entries inc'.log) = ttlNow tcpEndpointConfig (entries inc.log) ∧
    openedPassively (entries inc'.log) = openedPassively (entries inc.log)
  | .released => releasedIn inc'.log = releasedIn inc.log
  | .syns =>
    ourSyns inc'.proto = ourSyns inc.proto ∧
    peerSyns inc'.proto = peerSyns inc.proto ∧
    peerSyn inc'.proto = peerSyn inc.proto ∧
    passiveOpen inc'.proto = passiveOpen inc.proto ∧
    crossingSyns inc'.proto = crossingSyns inc.proto ∧
    crossingOptionsSettled inc'.proto = crossingOptionsSettled inc.proto ∧
    established a' inc'.proto = established inc.agreed inc.proto
  | .stateFlags =>
    timeWait a' inc'.proto = timeWait inc.agreed inc.proto ∧
    closing a' inc'.proto = closing inc.agreed inc.proto ∧
    lastAck a' inc'.proto = lastAck inc.agreed inc.proto ∧
    ourFinAcked a' inc'.proto = ourFinAcked inc.agreed inc.proto
  | .snd =>
    sndState a' inc'.proto = sndState inc.agreed inc.proto ∧
    ourFinSeq inc'.proto = ourFinSeq inc.proto ∧
    (∀ y, sentBefore a' inc'.proto y = sentBefore inc.agreed inc.proto y) ∧
    ackedStreamOffset a' inc'.proto = ackedStreamOffset inc.agreed inc.proto ∧
    maxOfferedEdge a' inc'.proto = maxOfferedEdge inc.agreed inc.proto
  | .streams =>
    sendStream (entries inc'.log) = sendStream (entries inc.log) ∧
    written (entries inc'.log) = written (entries inc.log) ∧
    sentNew a' (entries inc'.log) = sentNew inc.agreed (entries inc.log) ∧
    receivedStream (entries inc'.log) = receivedStream (entries inc.log) ∧
    urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log)
  | .rcv =>
    receiveState a' inc'.proto = receiveState inc.agreed inc.proto ∧
    peerFinSeq a' inc'.proto = peerFinSeq inc.agreed inc.proto ∧
    rcvUpOffset a' inc'.proto = rcvUpOffset inc.agreed inc.proto ∧
    rcvdData a' inc'.proto = rcvdData inc.agreed inc.proto ∧
    peerOctets a' inc'.proto = peerOctets inc.agreed inc.proto ∧
    acceptedBytes a' inc'.proto = acceptedBytes inc.agreed inc.proto ∧
    recvOctets a' inc'.proto = recvOctets inc.agreed inc.proto
  | .sentAcks =>
    receiveState a' inc'.proto = receiveState inc.agreed inc.proto ∧
    (∀ n e, (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ rs.next = UInt32.ofNat n) →
      SentAcksOk inc.agreed inc.proto n e → SentAcksOk a' inc'.proto n e) ∧
    ∀ window, WindowOffered inc.agreed inc.proto window → WindowOffered a' inc'.proto window
  | .ts =>
    ((tsState inc.agreed inc.proto).isSome = true →
      (tsState a' inc'.proto).isSome = true) ∧
    ∀ tc', tsState a' inc'.proto = some tc' →
      ∃ tc, tsState inc.agreed inc.proto = some tc ∧ tc'.st.tsRecent = tc.st.tsRecent ∧
        tc'.st.lastAckSent = tc.st.lastAckSent ∧ tc'.lastRecordMs = tc.lastRecordMs ∧
        tc'.st.tsRecentValid = tc.st.tsRecentValid
  | .rxProc =>
    (rxs inc'.proto).filter (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) ∧
    (rxs inc'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      (rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)
  | .alive =>
    keepAlivesUnanswered a' (entries inc'.log) = keepAlivesUnanswered inc.agreed (entries inc.log) ∧
    lastKeepAliveTime a' (entries inc'.log) = lastKeepAliveTime inc.agreed (entries inc.log) ∧
    probesAnswered a' inc'.proto = probesAnswered inc.agreed inc.proto
  | .rto =>
    rtoAfter tcpEndpointConfig.rto a' (entries inc'.log) = rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
    TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto a' (entries inc'.log) =
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
    ∀ y, lastSend tcpEndpointConfig.rto a' (entries inc'.log) y = lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y
  | .stall =>
    sndState a' (proj (entries inc'.log)) = sndState inc.agreed (proj (entries inc.log)) ∧
    ∀ y, outstanding (sndState inc.agreed (proj (entries inc.log))) y = true →
      stalledSince a' (entries inc'.log) y = stalledSince inc.agreed (entries inc.log) y ∧
      rtoProbeSince a' (entries inc'.log) y = rtoProbeSince inc.agreed (entries inc.log) y ∧
      ∀ k, sameR1Stall inc.agreed (entries inc.log) y k (entries inc.log).length → sameR1Stall a' (entries inc'.log) y k (entries inc'.log).length
  | .pfx => ∃ s, (entries inc'.log) = (entries inc.log) ++ s
  | .congF => FieldKept deviceMtu .cong_sync nm l l' inc inc'
  | .cubicCa =>
    (cubicCaBounds inc.agreed (entries inc.log)).2 ≤ (cubicCaBounds a' (entries inc'.log)).2
  | .ecnF => FieldKept deviceMtu .ecn_sync nm l l' inc inc'
  | .closures => StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log) →
    StreamClosed deviceMtu (network inc'.pair) a' (entries inc'.log)
  | .windowProbes => FieldKept deviceMtu .window_probe_sync nm l l' inc inc'
  | .newest => ∀ y, newestOctet a' inc'.proto y = true → newestOctet inc.agreed inc.proto y = true
  | .invalidAckAt =>
    ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) a' inc'.proto =
        TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
  | .karnF => FieldKept deviceMtu .karn_sync nm l l' inc inc'
  | .pathRoom =>
    (∀ e ∈ inc.proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) →
    (∀ e ∈ inc'.proto, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
  | .ackAllowance => ackAllowance a' inc'.proto = ackAllowance inc.agreed inc.proto
  | .ackSince => ReadSinceAck (entries inc.log) → ReadSinceAck (entries inc'.log)
  | .listenLog => ∀ b port, ListenLog l nm inc b port → ListenLog l' nm inc' b port
  | .listenCarried => listenCarried a' inc'.log = listenCarried inc.agreed inc.log
  | .settingsRead =>
    tsOfferSetting a' (entries inc'.log) r' =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    challengeLimitNow tcpEndpointConfig (entries inc'.log) =
      challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    challengeIntervalNow tcpEndpointConfig (entries inc'.log) =
      challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    (settingsNow tcpEndpointConfig (entries inc'.log)).finTimeoutMs =
      (settingsNow tcpEndpointConfig (entries inc.log)).finTimeoutMs ∧
    listenerDiffserv (entries inc'.log) = listenerDiffserv (entries inc.log)

/-- The step from `l` and `inc` to `l'` and `inc.appendOwn sfx` keeps group `o`. -/
def Obs.Kept (deviceMtu : Aeneas.Std.U32) (o : Obs) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (sfx : List (Ev Msg)) : Prop :=
  keptOf deviceMtu nm l inc l' inc.agreed inc.start.isReopened (Inc.appendOwn inc sfx) o

/-- The step from `l` and `inc` to `l'` and any log `inc'` keeps group `o`, read under
`inc'`'s own Agreed: a step that swaps the Agreed (a SYN-SENT SYN,ACK) keeps the
groups whose observers agree under the old and the new one. -/
def Obs.KeptTo (deviceMtu : Aeneas.Std.U32) (o : Obs) (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (l' : List (CallsEv Msg)) (inc' : Inc Msg) : Prop :=
  keptOf deviceMtu nm l inc l' inc'.agreed inc'.start.isReopened inc' o

/-- The groups of log observers field `f` reads. -/
def Fld.logReads : Fld → List Obs
  | .in_names => [.names]
  | .not_ended | .not_awaiting_rst | .not_pending_abort | .no_abort_call => [.live]
  | .no_owed_rst | .owed_sync => [.owed]
  | .no_pending_obl => [.obl]
  | .stream_closed => [.closures]
  | .sent_le_now => [.bytesSent]
  | .pair_eq | .syn_recv_reopened | .syn_recv_not_resumed | .fin_in_closing | .receive_mss_ok | .device_mss_sync | .v6_device | .smss_le_send_mss
  | .repair_sack_sync
  | .syn_unacked_no_text | .syn_unacked_fin_sent | .early_fin_below_edge | .syn_sent_edge | .early_above_next | .kept_fin_backed | .ack_timer_unacked | .syn_probe_unanswered
  | .tw_una_max | .tw_retransmit_clear => []
  | .settings_reads => [.settingsRead]
  | .phase_eq => [.phase]
  | .listening_eq | .fin_called_iff | .settings_sync => [.calls]
  | .listen_sync => [.listenLog]
  | .syn_sent_syns | .syn_recv_passive | .syn_recv_reopen_log | .agreed_scaling_sync | .agreed_sack_sync
  | .unsent_syn_no_syns
  | .agreed_sync | .our_syns_ws | .syn_ack_peer_sync | .ecn_setup_syn_ack
  | .crossing_offers | .syn_recv_crossing_offer | .syn_unacked_syn_acks | .syn_ack_ts_stamps
  | .syn_ack_ts_offer => [.syns]
  | .syn_recv_listen_carried => [.listenCarried, .awaits]
  | .live_sync => [.live, .calls]
  | .state_sync => [.stateFlags]
  | .fin_sent_iff | .sent_before | .edge_sync => [.snd]
  | .snd_sync => [.snd, .syns]
  | .rcv_sync => [.rcv, .sentAcks]
  | .window_offered => [.sentAcks]
  | .rx_ack_window_sync | .unacked_rx_le => [.rxProc]
  | .rx_urgent_sync | .recv_buf_bytes | .rx_urgent_floor => [.rcv, .streams]
  | .ts_sync => [.ts, .bytesSent]
  | .cong_sync => [.congF]
  | .cubic_sync => [.syns, .cubicCa]
  | .ecn_sync => [.ecnF]
  | .path_room => [.pathRoom]
  | .urgent_sync => [.streams, .snd]
  | .alive_sync => [.alive, .rxProc, .pfx]
  | .ack_allowance_sync => [.ackAllowance, .owed]
  | .ack_owed_read => [.ackAllowance, .owed, .ackSince]
  | .retrans_sync => [.stall, .pfx, .calls]
  | .window_probe_sync => [.windowProbes]
  | .rto_sync | .retrans_timer_ge_lastSend => [.rto]
  | .last_send_rto => [.rto, .syns, .snd]
  | .karn_sync => [.karnF]
  | .written_eq | .send_buf_bytes => [.streams]
  | .recv_early_bytes => [.rcv]
  | .early_last_newest => [.newest]
  | .orphan_release => [.pfx]
  | .ka_owed_rxs_due => [.rxProc]
  | .invalid_ack_sync => [.invalidAckAt]
  | .passive_binding_sync => [.awaits, .calls]
  | .release_orphaned => [.released]

/-- One entry, no processed acknowledgment, that keeps the sender's oldest outstanding octet,
the deferred origin and the stall clock of an outstanding oldest octet, keeps a running R1
stall: a physical one by `flight`, a held first segment's by its origin and clock. -/
theorem sameR1Stall_snoc_of_stall {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {y : UInt32} {k : Nat}
    (flight : sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length)
    (norx : ∀ r m, e = .received r m → ¬ (r.seg.header.flags.ack = true ∧ r.d.action = .process))
    (eo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr))
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (stalled : earliestOutstanding a (proj tr) = some y →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  rcases h with st | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · exact Or.inl (flight st)
  · have pos0 : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    have pos1 : earliestRtoPosition a (tr ++ [e]) = some y := by
      unfold earliestRtoPosition at pos0 ⊢
      rw [eo, origin]; exact pos0
    have clock1 : ordinaryRtoStallSince a (tr ++ [e]) y = some o.time := by
      unfold ordinaryRtoStallSince at clock ⊢
      rw [origin]
      cases hd : (deferredRtoOrigin a tr).filter (fun o => o.seq == y) with
      | some d => rw [hd] at clock; exact clock
      | none =>
        rw [hd] at clock
        simp only [Option.map_none, Option.none_or] at clock ⊢
        have eoy : earliestOutstanding a (proj tr) = some y := by
          unfold earliestRtoPosition at pos0
          cases he : earliestOutstanding a (proj tr) with
          | some v => rw [he] at pos0; exact pos0
          | none =>
            rw [he] at pos0
            simp only [Option.none_or, Option.map_eq_some_iff] at pos0
            obtain ⟨o', ho', hs⟩ := pos0
            rw [ho'] at hd
            simp [Option.filter, hs] at hd
        rw [stalled eoy]; exact clock
    have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [List.take_of_length_le (by omega)]
        exact ⟨pos1, clock1⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · have hl : l = tr.length := by omega
        subst hl
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        have he : e = .received r m := by simpa using hget
        exact fun hack hproc => (norx r m he ⟨hack, hproc⟩).elim

/-- A received segment that is not processed and keeps the sender's state keeps the deferred
origin. -/
theorem deferredRtoOrigin_snoc_rx_np (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hne : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  have eo : earliestOutstanding a (proj (tr ++ [.received x m])) =
      earliestOutstanding a (proj tr) := by
    unfold earliestOutstanding; rw [hsnd]
  have hb : (x.d.action == .process) = false := beq_false_of_ne hne
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [eo, hb, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

end TcpLayerTopFrame
