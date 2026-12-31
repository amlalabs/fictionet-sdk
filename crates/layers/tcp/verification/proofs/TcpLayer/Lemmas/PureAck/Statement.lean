import TcpLayer.Lemmas.Timers.WindowTaken
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpSegmentRfc

/-! # A pure ACK that header prediction reads: the words of the statement

This is a lemma of TCP's, in the row's own fields. It covers SYN-RECEIVED, FIN-WAIT-1,
CLOSE-WAIT, CLOSING and LAST-ACK. ESTABLISHED has a fast path of its own, and FIN-WAIT-2
is not predicted: neither is covered here. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseSpec
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- What every live row of a reachable host has, as far as taking an ACK reads it. -/
structure WellFormedRow (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : Prop where
  mask : ColdMaskSound row
  sendRing : RingWf (bufLaw laws) row.send_buffer
  flight : PlanningFlightWf (runsLaw laws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked (row.send.una.val + 1) row.send.max.val
  issMin : seq.CYCLE.val ≤ row.send.iss.val
  issUna : row.send.iss.val ≤ row.send.una.val
  unaMax : row.send.una.val ≤ row.send.max.val
  maxLimit : row.send.max.val < seq.LIMIT.val
  recvLimit : row.recv.next.val < seq.LIMIT.val
  shift : row.agreed.send_shift.val ≤ 14
  congestion : CongestionWf row.congestion row.cc.cubic
  windowCap : row.congestion.cwnd.val ≤ 1073725440 ∧ row.congestion.ssthresh.val ≤ 1073725440
  sendRoom : row.send.max.val - row.send.una.val ≤ 1073741826
  rttConfig : (RttProofs.config row.rtt_config).Valid
  rtt : (RttProofs.tcp row.rtt).Bounded
  /-- The receive buffer is a well formed ring. -/
  recvRing : RingWf (bufLaw laws) row.recv_buffer
  /-- RCV.NXT + RCV.WND stays below the lifted sequence ceiling: `window_offered_near_limit`
  (conn.rs) keeps the right edge of the offered window below `LIMIT - 1`. -/
  edgeLimit : row.recv.edge.val < seq.LIMIT.val
  /-- Our SYN is acknowledged. FIN-WAIT-1 and CLOSING are not claimed: a CLOSE in
  SYN-RECEIVED reaches FIN-WAIT-1 with SND.UNA = ISS (RFC 9293 3.10.4), and a FIN on such a
  row reaches CLOSING. -/
  synAcked : (row.state = .Established ∨ row.state = .FinWait2 ∨ row.state = .CloseWait ∨
    row.state = .LastAck ∨ row.state = .TimeWait) → row.send.iss.val < row.send.una.val
  /-- Only CLOSE sets SND.FIN, and CLOSE leaves ESTABLISHED in the same call. -/
  finState : row.state = .Established → row.send.fin = .None
  /-- The peer's FIN is not taken: `arrive_fin` (arrive.rs) is the only `recv.fin := true`, and
  it leaves these four states in the same call (to CLOSE-WAIT, CLOSING or TIME-WAIT). -/
  peerFinFresh : (row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .FinWait1 ∨
    row.state = .FinWait2) → row.recv.fin = false
  unaNext : row.send.una.val ≤ row.send.next.val
  /-- Our FIN sits right after the text in the send buffer, which is empty once the FIN is acknowledged. -/
  finSent : ∀ at_, row.send.fin = .Sent at_ →
    (row.send.una.val ≤ at_.val → at_.val = textStart row + row.send_buffer.len.val) ∧
    (at_.val < row.send.una.val → row.send_buffer.len.val = 0)
  /-- FIN-WAIT-2 and TIME-WAIT are entered when our FIN is acknowledged (RFC 9293 3.10.7.4). -/
  ourFinAcked : (row.state = .FinWait2 ∨ row.state = .TimeWait) →
    ∃ at_, row.send.fin = .Sent at_ ∧ at_.val < row.send.una.val

/-- `bytes` is a valid TCP segment with ACK alone (PSH does not matter), no options and no
text, from the connection's peer, at RCV.NXT, that acknowledges something new. -/
structure PureAck (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network)
    (sourcePort destinationPort : U16) (bytes : Slice U8) (window : U16) (ack : U64) : Prop where
  ends : MatchesPeerConn row net sourcePort destinationPort
  segment : ∃ (segment : TcpProtoSpec.Segment) (psh : Bool) (ackWire : U32) (seqWire : U32),
    TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment ∧
    segment.header.srcPort.toNat = sourcePort.val ∧ segment.header.dstPort.toNat = destinationPort.val ∧
    segment.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                             rst := false, syn := false, fin := false } ∧
    segment.options = [] ∧ segment.data = [] ∧
    segment.header.window.toNat = window.val ∧
    segment.header.seq.toNat = seqWire.val ∧ seq.wire row.recv.next = ok seqWire ∧
    segment.header.ack.toNat = ackWire.val ∧ seq.lift_seq row.send.una ackWire = ok ack
  opened : 0 < window.val
  new : row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val

/-- The row reads such a segment by header prediction. ESTABLISHED and FIN-WAIT-2 are not
in the list: they take it another way. -/
structure ReadyForAck (row : conn.Conn Bf Rn) (clock : U64) : Prop where
  state : row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .CloseWait ∨
    row.state = .Closing ∨ row.state = .LastAck
  stamps : row.agreed.stamps = .Off
  early : row.early.len = 0#usize
  idle : row.idle = .Off
  keepAlive : row.last_keep_alive = seq.FAR
  window : 0 < row.send.window.val
  timers : clock.val < row.timers.wake.val
  notFar : row.tw_at_far = false

/-- The ACK of our SYN opens the connection. -/
def openedState (b : conn.Conn Bf Rn) : conn.State :=
  match b.state with
  | .SynReceived => match b.send.fin with | .None => .Established | _ => .FinWait1
  | s => s

def finAcked (b : conn.Conn Bf Rn) (ack : U64) : Bool :=
  match b.send.fin with | .Sent at_ => decide (at_.val < ack.val) | _ => false

def stateAfter (b : conn.Conn Bf Rn) (ack : U64) : conn.State :=
  if finAcked b ack then
    match openedState b with
    | .FinWait1 => .FinWait2 | .Closing => .TimeWait | .LastAck => .Closed | s => s
  else openedState b

/-- How far `y` is past `x` as sequence numbers on the wire, modulo 2^32 (RFC 9293 3.4). -/
def wireGap (x y : U64) : Nat := (y.val % 2 ^ 32 + 2 ^ 32 - x.val % 2 ^ 32) % 2 ^ 32

/-- RFC 9293 3.10.7.4, fifth check: this segment sets the send window. "SND.WL1 < SEG.SEQ or
(SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)", compared modulo 2^32. -/
def Newer (b : conn.Conn Bf Rn) (ack : U64) : Prop :=
  b.state = .SynReceived ∨ b.send.una = b.send.iss ∨
    (0 < wireGap b.send.wl1 b.recv.next ∧ wireGap b.send.wl1 b.recv.next < 2 ^ 31) ∨
    (wireGap b.send.wl1 b.recv.next = 0 ∧ wireGap b.send.wl2 ack < 2 ^ 31)

/-- The octets of text acknowledged: neither the SYN nor the FIN counts. -/
def textAcked (b : conn.Conn Bf Rn) (ack : U64) : Nat :=
  min ack.val (match b.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at_ => at_.val) -
    max b.send.una.val (b.send.iss.val + 1)

/-- The row steps to `clock`. -/
def rowTime (b : conn.Conn Bf Rn) (clock : U64) : U64 := if clock > b.now then clock else b.now

/-- Every optional feature the row has is off. -/
structure Plain (row : conn.Conn Bf Rn) : Prop where
  tos : row.settings.tos = 0#u8
  hopLimit : row.settings.hop_limit = none
  algorithm : row.settings.algorithm = .Reno
  ecn : row.ecn.enabled = .Off ∧ row.agreed.ecn = .Off ∧ row.ecn.timer_hold = false ∧
    row.ecn.ece_owed = false ∧ row.ecn.cwr_owed = false
  urgent : row.send_cold.urgent_active = false ∧ row.recv_cold.urgent_signaled = false
  loss : row.send_cold.prev_loss_end = 0#u64 ∧ row.congestion.recovery = .None ∧ row.sacked.len = 0#usize
  /-- No SACK duplicate ACK counted (RFC 6675; a counted one marks the row cold for arrivals,
  conn.rs refresh_cold_mask) -/
  sackDups : row.send_cold.sack_dups = 0#u8
  reopened : row.reopen.from_tw = false
  advice : row.retrans.r1_advised = false
  mask : row.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0

/-- The fields `Plain` reads, the cold mask apart. -/
def PlainReads (row : conn.Conn Bf Rn) :=
  (row.settings.tos, row.settings.hop_limit, row.settings.algorithm, row.ecn.enabled, row.agreed.ecn,
    row.ecn.timer_hold, row.ecn.ece_owed, row.ecn.cwr_owed, row.send_cold.urgent_active,
    row.recv_cold.urgent_signaled, row.send_cold.prev_loss_end, row.congestion.recovery, row.sacked.len,
    row.send_cold.sack_dups, row.reopen.from_tw, row.retrans.r1_advised)

/-- The frame of `Plain`: a row with the fields `Plain` reads of a plain row, and a mask with
none of the bits `Plain` reads, is plain. -/
theorem Plain.frame {x y : conn.Conn Bf Rn} (plain : Plain x) (same : PlainReads y = PlainReads x)
    (mask : y.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0) : Plain y := by
  simp only [PlainReads, Prod.mk.injEq] at same
  obtain ⟨tos, hop, algorithm, enabled, agreed, hold, ece, cwr, urgent, signaled, lossEnd, recovery,
    sacked, dups, reopened, advice⟩ := same
  exact ⟨tos.trans plain.tos, hop.trans plain.hopLimit, algorithm.trans plain.algorithm,
    by rw [enabled, agreed, hold, ece, cwr]; exact plain.ecn, by rw [urgent, signaled]; exact plain.urgent,
    by rw [lossEnd, recovery, sacked]; exact plain.loss, dups.trans plain.sackDups,
    reopened.trans plain.reopened, advice.trans plain.advice, mask⟩

/-- A plain row without Timestamps, with an open window and nothing held out of order, has no `COLD_TX` condition. -/
theorem Plain.coldTxClear {row : conn.Conn Bf Rn} (plain : Plain row) (stamps : row.agreed.stamps = .Off)
    (early : row.early.len = 0#usize) (window : 0 < row.send.window.val) : ColdTxClear row where
  sacked := by rw [plain.loss.2.2]; rfl
  tos := plain.tos
  hopLimit := plain.hopLimit
  ecn := plain.ecn.1
  agreedEcn := plain.ecn.2.1
  stamps := stamps
  timerHold := plain.ecn.2.2.1
  eceOwed := plain.ecn.2.2.2.1
  cwrOwed := plain.ecn.2.2.2.2
  urgent := plain.urgent.1
  lossEnd := plain.loss.1
  recovery := plain.loss.2.1
  window := fun shut => absurd (congrArg UScalar.val shut) (Nat.ne_of_gt window)
  early := by rw [early]; rfl

/-- A plain row stays plain, and its congestion window does not fall. -/
def PlainAfter (b : conn.Conn Bf Rn) (ack : U64) (a : conn.Conn Bf Rn) : Prop :=
  Plain b → 0 < a.send.window.val →
    b.state = .SynReceived ∨ b.send.una = b.send.iss ∨ b.cold_mask.val &&& conn.COLD_TX.val = 0 →
    Plain a ∧ a.cold_mask.val &&& conn.COLD_TX.val = 0 ∧
    b.congestion.cwnd.val ≤ a.congestion.cwnd.val ∧
    (a.state ≠ .Closed → (a.cold_mask.val &&& conn.COLD_IW.val ≠ 0 ↔
      if b.send.una.val ≤ b.send.iss.val + 1 then ack.val = b.send.iss.val + 1
      else b.cold_mask.val &&& conn.COLD_IW.val ≠ 0)) ∧
    (b.flight.retry_end = 0#u64 → a.state ≠ .Closed → a.flight = b.flight)

/-- The row after the ACK, field by field. -/
structure PureAckTaken (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (ack : U64) (window : U16)
    (clock : U64) (a : conn.Conn Bf Rn) : Prop where
  state : a.state = stateAfter b ack
  una : a.send.una = ack
  next : a.send.next = if b.send.next < ack then ack else b.send.next
  max : a.send.max = b.send.max
  iss : a.send.iss = b.send.iss
  fin : (a.state = .Closed → a.send.fin = .None) ∧ (a.state ≠ .Closed → a.send.fin = b.send.fin)
  windowNew : Newer b ack → a.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
    a.send.wl1 = b.recv.next ∧ a.send.wl2 = ack
  windowOld : ¬ Newer b ack → a.send.window.val = b.send.window.val - (ack.val - b.send.una.val) ∧
    a.send.wl1 = b.send.wl1 ∧ a.send.wl2 = b.send.wl2
  maxWindow : a.send.max_window.val =
    Nat.max b.send.max_window.val (window.val * 2 ^ b.agreed.send_shift.val)
  textLen : a.send_buffer.len.val = b.send_buffer.len.val - textAcked b ack
  textStorage : a.send_buffer.storage = b.send_buffer.storage
  textStart : a.send_buffer.start.val =
    if b.send_buffer.len.val ≤ textAcked b ack then 0
    else (b.send_buffer.start.val + textAcked b ack) % ((bufLaw laws).view b.send_buffer.storage).length
  receiver : a.recv = b.recv ∧ a.recv_buffer = b.recv_buffer ∧ a.early = b.early
  connection : a.agreed = b.agreed ∧ a.ends = b.ends ∧ a.tx_base_sum = b.tx_base_sum ∧
    a.tx_max_len = b.tx_max_len
  settings : a.settings = b.settings ∧ a.rtt_config = b.rtt_config ∧ a.idle = b.idle ∧
    a.last_keep_alive = b.last_keep_alive
  owner : a.generation = b.generation ∧ a.orphaned = b.orphaned ∧ a.reset = b.reset ∧
    a.bound = b.bound ∧ a.listener_port = b.listener_port
  ecn : a.ecn = b.ecn
  initial : a.send_cold.iw_sent = b.send_cold.iw_sent
  now : a.now = rowTime b clock
  reports : (a.state = .Closed → a.reports = { b.reports with close := .Normal, pending := true }) ∧
    (a.state ≠ .Closed → a.reports = b.reports)
  closed : a.state = .Closed → a.timers = conn.Timers.NONE ∧ a.ack_owed = false ∧
    a.keep_alive_owed = .No ∧ a.tw_at_far = false ∧ a.owes = resetOwes b.reset
  timeWait : a.state = .TimeWait →
    a.timers.time_wait.val = min (a.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    a.timers.wake = a.timers.time_wait ∧ a.timers.retransmit = seq.FAR ∧ a.timers.persist = seq.FAR ∧
    a.timers.ack = seq.FAR ∧ a.timers.idle = seq.FAR ∧
    a.tw_at_far = decide (a.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  opened : a.state ≠ .Closed → a.ack_owed = b.ack_owed ∧ a.keep_alive_owed = b.keep_alive_owed
  owes : a.state ≠ .Closed → b.flight.retry_end = 0#u64 → ∃ unsent : U64,
    conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst a = ok unsent ∧
    (a.owes = true ↔ b.owes = true ∨ a.ack_owed = true ∨ 0 < unsent.val ∨ a.send.fin ≠ .None ∨
      a.resend ≠ .No ∨ a.keep_alive_owed = .Owed ∨ a.send.next = a.send.iss)
  timers : a.state ≠ .Closed → a.state ≠ .TimeWait →
    PersistTaken b a ∧ a.timers.ack = b.timers.ack ∧ a.timers.idle = b.timers.idle
  waits : a.state ≠ .Closed → a.state ≠ .TimeWait → ¬ (a.state = .FinWait2 ∧ b.orphaned = true) →
    a.timers.time_wait = b.timers.time_wait ∧ a.tw_at_far = false
  retransmit : a.state ≠ .Closed → a.state ≠ .TimeWait → b.ecn.timer_hold = false →
    a.timers.retransmit = (if ack = b.send.max then seq.FAR
      else core.num.U64.saturating_add a.now (TcpEffect.rtoMs a)) ∧
    a.timers.wake.val = min a.timers.retransmit.val (min a.timers.ack.val
      (min a.timers.time_wait.val (min a.timers.persist.val a.timers.idle.val)))
  settled : ack = b.send.max → a.resend = .No
  plain : PlainAfter b ack a
  wellFormed : a.state ≠ .Closed → WellFormedRow laws a

end TcpLayerPureAck
