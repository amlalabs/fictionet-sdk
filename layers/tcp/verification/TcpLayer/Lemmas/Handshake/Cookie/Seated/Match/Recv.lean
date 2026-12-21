import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Sack.Newest

/-!
# The seated row's match: the receive side

The seated row took the rebuilt <SYN> (RFC 4987 §3.6) and nothing else:
RCV.NXT = SEG.SEQ+1 of it, the window edge at RCV.NXT (the cookie <SYN,ACK>
offered window 0, and the seat announces the row's own window later), no
text, no FIN, no out-of-order runs, no urgent data, one ACK credit (the
<SYN> received; the <SYN,ACK> is no bare ACK). These are the fields of
`RowMatchesInc` that read the receive side, against the seated log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem Seat.recvState (h : SEAT) :
    receiveState (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto =
      some { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  rw [h.op.proto]; exact receiveState_rs a h.op.shape h.op.synAccepted h.op.synQueued

theorem Seat.peerFinSeq_none (h : SEAT) : peerFinSeq (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = none := by
  unfold peerFinSeq; rw [h.recvState]; rfl

theorem Seat.rcvUpOffset_none (h : SEAT) : rcvUpOffset (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = none := by
  rw [h.op.proto]
  have h1 : phase (seatInc inc p a r rm s sm).agreed [Event.received r] = .synReceived := TcpLayerCookieTrace.phase_r _ h.op.shape
  simp [rcvUpOffset, TcpLayerCookieTrace.withPrefix_rs, h1]

theorem seat_rcv_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .rcv_sync := by
  intro _ _
  have hnext : UInt32.ofNat accepted.recv.next.val = r.seg.header.seq + 1 := h.rnext_u32
  have hsa : sentAcks (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = [(s.seg.header.ack, 0)] := by
    rw [h.op.proto]; exact sentAcks_rs a h.op.shape h.op.synAckWindow
  refine ⟨{ next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }, h.recvState,
    hnext.symm, h.acc.rfin.symm,
    fun _ => (keptPeerFin_fresh (seatRow accepted ackOwed start sent eff) h.acc.earlyFin).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [h.peerFinSeq_none]
    show false = accepted.recv.fin
    rw [h.acc.rfin]
  · intro w hw y _ hin
    rw [hsa, List.mem_singleton] at hw
    subst hw
    simp [inRange32] at hin
  · intro sa hsa' w hw
    rw [hsa, List.mem_singleton] at hsa'
    subst hsa'
    have hack : s.seg.header.ack =
        UInt32.ofNat (seatRow accepted ackOwed start sent eff).recv.next.val := by
      show _ = UInt32.ofNat accepted.recv.next.val
      rw [hnext]; exact h.synAck_ack
    rw [← hack] at hw
    simp [remainingWindow, le32] at hw
  · intro q hq
    cases hq

theorem seat_rx_ack_window_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .rx_ack_window_sync := by
  intro _
  show (if accepted.has_rx_ack_window then some _ else none) =
    ((rxs (seatInc inc p a r rm s sm).proto).filter _).getLast?.map _
  rw [h.acc.hasRxAckWindow, h.op.proto, rxs_rs]
  simp [h.op.shape.r_flags, Cookie.synOnly]

theorem seat_rx_urgent_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .rx_urgent_sync := by
  intro _ _ _
  refine ⟨fun _ => ⟨h.acc.urgentSignaled, ?_⟩, fun v hv => ?_⟩
  · show accepted.recv.urgent.val ≤ accepted.recv.irs.val + 1
    rw [h.acc.urgent, h.acc.rnext]
  · rw [h.rcvUpOffset_none] at hv; cases hv

theorem Seat.rcvdData_zero (h : SEAT) : rcvdData (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = 0 := by
  rw [h.op.proto]
  have h1 : receiveState (seatInc inc p a r rm s sm).agreed [Event.received r] =
      some { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } :=
    TcpLayerTopHandshakeListenSynTrace.receiveState_listen_syn _ r h.op.shape.r_taken h.op.synAccepted
      h.op.synQueued (by rw [h.op.shape.r_flags]; rfl) (by rw [h.op.shape.r_flags]; rfl)
      (by rw [h.op.shape.r_flags]; rfl) (by rw [h.op.shape.r_data]; decide)
  have h0 : receiveState (seatInc inc p a r rm s sm).agreed ([] : List Event) = none := rfl
  simp [rcvdData, TcpLayerCookieTrace.withPrefix_rs, h0, h1]

theorem seat_recv_buf_bytes (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .recv_buf_bytes := by
  intro _ _
  have hrs : receivedStream (entries (seatInc inc p a r rm s sm).log) = [] := by
    rw [seatInc_entries]
    simp only [receivedStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.flatten_append, List.flatten_nil, List.append_nil]
    exact TcpLayerTopHandshakeListenSynTrace.receivedStream_nil_of_listenClean h.op.clean.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrs, h.rcvdData_zero]
    show 0 = 0 + accepted.recv_buffer.len.val
    rw [h.acc.recvLen]; rfl
  · show accepted.recv.next.val - (if accepted.recv.fin then 1 else 0) =
      accepted.recv.irs.val + 1 + rcvdData (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto
    rw [h.rcvdData_zero, h.acc.rfin, h.acc.rnext]
    simp
  · intro hu _
    change accepted.recv_cold.urgent_signaled = true at hu
    rw [h.acc.urgentSignaled] at hu; cases hu
  · intro k hk
    change k < accepted.recv_buffer.len.val at hk
    rw [h.acc.recvLen] at hk
    exact absurd hk (Nat.not_lt_zero _)

theorem seat_recv_early_bytes (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .recv_early_bytes := by
  intro _ _ r0 hr0
  change r0 ∈ TcpLayerSackInv.boardOf _ accepted.early.len at hr0
  simp [TcpLayerSackInv.boardOf, h.acc.earlyLen] at hr0

theorem seat_early_above_next (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .early_above_next := by
  intro _ r0 hr0
  change r0 ∈ TcpLayerSackInv.boardOf _ accepted.early.len at hr0
  simp [TcpLayerSackInv.boardOf, h.acc.earlyLen] at hr0

theorem seat_kept_fin_backed (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .kept_fin_backed := by
  intro _ active
  rw [keptPeerFin_fresh (seatRow accepted ackOwed start sent eff) h.acc.earlyFin] at active
  cases active

theorem seat_rx_urgent_floor (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .rx_urgent_floor := by
  intro _ _ _
  refine ⟨?_, fun _ v hv => ?_⟩
  · show accepted.recv.irs.val + 1 ≤ accepted.recv.urgent.val
    rw [h.acc.urgent, h.acc.rnext]
  · rw [h.rcvUpOffset_none] at hv; cases hv

theorem seat_early_fin_below_edge (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .early_fin_below_edge :=
  fun _ _ => Or.inl h.acc.earlyFin

theorem seat_early_last_newest (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .early_last_newest :=
  TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by
    show accepted.early.len.val = 0
    rw [h.acc.earlyLen]; rfl)

theorem seat_ack_allowance_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ack_allowance_sync := by
  intro _ _
  have hal : ackAllowance (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = (1, false) := by
    rw [h.op.proto]; exact ackAllowance_rs a h.op.shape h.op.synAccepted
  rw [hal]
  refine ⟨?_, fun hf => absurd hf (by decide), fun _ => Or.inl (by decide)⟩
  show accepted.recv.unacknowledged.val ≤ 1
  rw [h.acc.unacknowledged]; decide

theorem seat_ack_owed_read (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ack_owed_read := by
  intro _ _ _ hz
  have hal : ackAllowance (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = (1, false) := by
    rw [h.op.proto]; exact ackAllowance_rs a h.op.shape h.op.synAccepted
  rw [hal] at hz; cases hz

theorem seat_ack_timer_unacked (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ack_timer_unacked := by
  intro _ _ hne
  exact absurd (show accepted.timers.ack = seq.FAR from h.acc.facts.timers.2.2.2.1) hne

theorem seat_ka_owed_rxs_due (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ka_owed_rxs_due := by
  intro _ hk
  change accepted.keep_alive_owed = _ at hk
  rw [h.acc.facts.timers.2.2.2.2.2.2.2.1] at hk; cases hk

theorem seat_invalid_ack_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .invalid_ack_sync := by
  intro _ rb k
  have hnone : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto =
      none := by
    rw [h.op.proto, show [Event.received r, .sent s] = [Event.received r] ++ [.sent s] from rfl,
      invalidAckAt_append_nonReceived _ _ _ _ (fun e he x hx => by
        rw [List.mem_singleton] at he; subst he; cases hx),
      invalidAckAt_singleton_received]
  rw [hnone]
  exact h.acc.invalidAck

end TcpLayerCookieSeatedPremises
