import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # What a run of `Conn::arrive_open_general_with` is

`ArriveOpenGeneralWithRun`, one constructor per outcome, with what the checks read (`OpenReads`,
`OpenChecks`) and the tail after an accepted ACK (`GoTail`). `arrive_open_general_with_effect`
(`TcpLayer.Effect.Arrive.ArriveOpenGeneralWith`) says that the translation makes exactly these runs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the checks past `<RST>` read: whether this end's
SYN,ACK has not gone yet, the segment's length, the PAWS verdict, the
receive window, the acceptance test, the sequence number lifted to 64 bits,
and the SYN, ACK and URG flags. -/
structure OpenReads where
  unsent : Bool
  length : U64
  paws : Bool
  window : U64
  acceptable : Bool
  lifted : U64
  syn : Bool
  ack : Bool
  urg : Bool

/-- PAWS rejects the segment: `paws_rejects`, unless this end's SYN,ACK has
not gone yet. -/
def OpenReads.pawsHit (r : OpenReads) : Bool := r.paws && !r.unsent

/-- The zero-window allowance of RFC 9293 §3.10.7.4, first check, at
RCV.NXT `next`: with a shut window, a non-SYN ACK or URG at RCV.NXT, or an
ACK at RCV.NXT + 1. -/
def OpenReads.zeroWindow (r : OpenReads) (next : U64) : Bool :=
  (decide (r.window = 0#u64) && !r.syn) &&
    ((decide (r.lifted = next) && (r.ack || r.urg)) ||
      (decide (r.lifted = core.num.U64.saturating_add next 1#u64) && r.ack))

/-- The segment is turned away at RCV.NXT `next`: PAWS rejects it, or it is
not acceptable and has no zero-window allowance. -/
def OpenReads.rejected (r : OpenReads) (next : U64) : Bool :=
  r.pawsHit || (!r.acceptable && !r.zeroWindow next)

/-- Whether an accepted segment is a SYN that ends at the fourth check (`arrive_open_syn`): every
SYN, except an old one (its number below RCV.NXT) on a SYN-RECEIVED row that would go back to
LISTEN. The old one is trimmed (RFC 9293 section 3.10.7.4: segments with "sequence numbers lower
than RCV.NXT" are trimmed, "including SYN and FIN"), and its ACK and text go on. -/
def OpenReads.synEnds (r : OpenReads) (row : conn.Conn B E) : Bool :=
  r.syn && !((decide (r.lifted < row.incarnation.recv.next) &&
    TcpLayerStateRead.synReceived row.incarnation.state) &&
      TcpLayerReturnsToListen.returnsToListen row)

/-- A segment without SYN goes past the fourth check. -/
theorem OpenReads.synEnds_of_no_syn {r : OpenReads} (row : conn.Conn B E)
    (noSyn : r.syn = false) : r.synEnds row = false := by
  simp only [OpenReads.synEnds, noSyn, Bool.false_and]

/-- A SYN goes past the fourth check exactly when it is old, on a SYN-RECEIVED row that would go
back to LISTEN. -/
theorem OpenReads.synEnds_false_iff {r : OpenReads} {row : conn.Conn B E} (syn : r.syn = true) :
    r.synEnds row = false ↔ r.lifted.val < row.incarnation.recv.next.val ∧
      row.incarnation.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true := by
  have state : TcpLayerStateRead.synReceived row.incarnation.state = true ↔
      row.incarnation.state = .SynReceived :=
    ⟨TcpLayerStateRead.synReceived_of, fun h => by rw [h]; rfl⟩
  simp only [OpenReads.synEnds, syn, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, state, and_assoc]
  exact Iff.rfl

/-- A SYN on a row that is not SYN-RECEIVED, or that would not go back to LISTEN, ends at the
fourth check. -/
theorem OpenReads.synEnds_of_syn {r : OpenReads} {row : conn.Conn B E} (syn : r.syn = true)
    (stays : row.incarnation.state ≠ .SynReceived ∨
      TcpLayerReturnsToListen.returnsToListen row = false) : r.synEnds row = true := by
  by_contra ends
  obtain ⟨_, state, back⟩ := (synEnds_false_iff syn).mp (Bool.eq_false_iff.mpr ends)
  rcases stays with other | stays
  · exact other state
  · rw [back] at stays; cases stays

/-- The calls the checks past `<RST>` made on `row`, and
what they answered (`r`). -/
structure OpenChecks (row : conn.Conn B E) (seg : arrive.Seg) (r : OpenReads) : Prop where
  readRst : arrive.has seg.flags arrive.RST = ok false
  synAckUnsent : user.Conn.syn_ack_unsent iR iM eR eM row = ok r.unsent
  segmentLength : arrive.segment_length seg = ok r.length
  pawsRejects : arrive.Conn.paws_rejects iR iM eR eM row seg = ok r.paws
  receiveWindow : conn.Conn.receive_window iR iM eR eM row = ok r.window
  acceptable : arrive.acceptable row.incarnation.recv.next r.window seg.seq r.length =
    ok r.acceptable
  liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok r.lifted
  readSyn : arrive.has seg.flags arrive.SYN = ok r.syn
  readAck : arrive.has seg.flags arrive.ACK = ok r.ack
  readUrg : arrive.has seg.flags arrive.URG = ok r.urg

/-- The row after the ACK owed for an unacceptable segment: `ack_owed` and
`owes` raised. -/
def ackOwed (row : conn.Conn B E) : conn.Conn B E :=
  { row with owes := true, incarnation.ack_owed := true }

/-- Whether the row is in a synchronized non-TIME-WAIT state (`Established`
through `LastAck`), so a `<SYN>` on the unacceptable path is paced as a
zero-length challenge ACK. -/
def isSyncedNonTw (s : conn.State) : Bool :=
  match s with
  | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
  | _ => false

/-- The length passed to `invalid_ack_paced` on the unacceptable path: zero for
a `<SYN>` in a synchronized non-TIME-WAIT state, otherwise the segment's
sequence length. -/
def OpenReads.pacedLength (r : OpenReads) (state : conn.State) : U64 :=
  if r.syn && isSyncedNonTw state then 0#u64 else r.length

/-- What an unacceptable segment does after the ACK it owes, on the row
`row1`: a segment PAWS rejected stops there; any other may be a crossing
SYN,ACK (`crossing_syn_ack_arrived`), then goes to `time_wait_again`. -/
inductive Unacceptable (row1 : conn.Conn B E) (seg : arrive.Seg) (pawsHit : Bool) :
    conn.Conn B E → Prop
  /-- PAWS rejected the segment: nothing more. -/
  | paws (hit : pawsHit = true) : Unacceptable row1 seg pawsHit row1
  /-- A SYN,ACK outside the window: `crossing_syn_ack_arrived`, then
  `time_wait_again`. -/
  | crossing {row2 row' : conn.Conn B E} (miss : pawsHit = false)
      (synAck : seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK)
      (crossed : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row1 seg = ok row2)
      (timeWait : arrive.Conn.time_wait_again iR iM eR eM row2 seg.flags seg.seq seg.text =
        ok row') :
      Unacceptable row1 seg pawsHit row'
  /-- Any other segment outside the window: `time_wait_again`. -/
  | outside {row' : conn.Conn B E} (miss : pawsHit = false)
      (notSynAck : seg.flags &&& (arrive.SYN ||| arrive.ACK) ≠ arrive.SYN ||| arrive.ACK)
      (timeWait : arrive.Conn.time_wait_again iR iM eR eM row1 seg.flags seg.seq seg.text =
        ok row') :
      Unacceptable row1 seg pawsHit row'

/-- What a `Step` other than `Go` answers. -/
def stepReply : arrive.Step → arrive.Reply
  | .Reset r => r
  | _ => .None

/-- The TSopt step of the `Go` tail on the row `row2`: an acceptable segment
with Timestamps on is noted (`note_timestamp`); any other keeps the row. -/
inductive GoStamp (row2 : conn.Conn B E) (seg : arrive.Seg) (acc : Bool) : conn.Conn B E → Prop
  /-- Acceptable, Timestamps on: `note_timestamp`. -/
  | noted {row3 : conn.Conn B E} (accepted : acc = true)
      (on : row2.incarnation.agreed.stamps = .On)
      (note : arrive.Conn.note_timestamp iR iM eR eM row2 seg = ok row3) :
      GoStamp row2 seg acc row3
  /-- Not acceptable, or Timestamps off: kept. -/
  | kept (skip : acc = false ∨ row2.incarnation.agreed.stamps = .Off) : GoStamp row2 seg acc row2

/-- The ECN state after `<CWR>` (`cwr`) on the row `row`: with ECN on, CWR
clears `ece_owed`. -/
def ecnCleared (row : conn.Conn B E) (cwr : Bool) : conn.EcnState :=
  match row.incarnation.agreed.ecn with
  | .On => if cwr then { row.incarnation.ecn with ece_owed := false } else row.incarnation.ecn
  | .Off => row.incarnation.ecn

/-- The ECN step of the `Go` tail on the row `row3`: an IP CE mark (`ce`) on
an acceptable segment with ECN on sets `ece_owed` and refreshes the cold
mask (`refresh_cold_mask`); otherwise CWR clears `ece_owed` when ECN is on
(`ecnCleared`). -/
inductive GoMark (row3 : conn.Conn B E) (ce acc cwr : Bool) : conn.Conn B E → Prop
  /-- CE on an acceptable segment with ECN on: `ece_owed` set, `refresh_cold_mask`. -/
  | marked {row4 : conn.Conn B E} (ce_ : ce = true) (accepted : acc = true)
      (on : row3.incarnation.agreed.ecn = .On)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
        { row3 with incarnation.ecn := { row3.incarnation.ecn with ece_owed := true } } = ok row4) :
      GoMark row3 ce acc cwr row4
  /-- No CE, not acceptable, or ECN off: CWR's clearing only. -/
  | unmarked (skip : ce = false ∨ acc = false ∨ row3.incarnation.agreed.ecn = .Off) :
      GoMark row3 ce acc cwr { row3 with incarnation.ecn := ecnCleared row3 cwr }

/-- The ECN setting of an old SYN,ACK, on the row `row4` after the ECN step: a segment with SYN
that came this far is the peer's SYN,ACK, and its flags settle ECN (`syn_ack_ecn`), then the cold
mask is refreshed. Without SYN the row is kept. -/
def GoSynAckEcn (row4 : conn.Conn B E) (seg : arrive.Seg) : Bool → conn.Conn B E → Prop
  | true, entered => ∃ ecnRow, arrive.Conn.syn_ack_ecn iR iM eR eM row4 seg = ok ecnRow ∧
      conn.Conn.refresh_cold_mask iR iM eR eM ecnRow = ok entered
  | false, entered => entered = row4

/-- Without CWR the ECN step clears nothing. -/
theorem ecnCleared_no_cwr (row : conn.Conn B E) : ecnCleared row false = row.incarnation.ecn := by
  unfold ecnCleared
  cases row.incarnation.agreed.ecn <;> rfl

/-- The row after the pacing answered `paced`: a CLOSED row is kept; any other
owes an ACK unless the reply is paced. -/
def pacedAnswer (row : conn.Conn B E) (paced : Bool × conn.Conn B E) : conn.Conn B E :=
  match row.incarnation.state with
  | .Closed => row
  | _ => if paced.1 then paced.2 else { paced.2 with incarnation.ack_owed := true }

/-- After the text, on a segment of `length` that was not acceptable (it came
in on the zero-window allowance), an ACK is owed unless the text closed the
row or the reply is paced (`invalidAckPacedRow`). -/
def answerOutside (acc : Bool) (length : U64) (row : conn.Conn B E) : conn.Conn B E :=
  if acc then row else pacedAnswer row (invalidAckPacedRow row length)

/-- The answer outside the window changes only `ack_owed` and the time of the
last paced reply. -/
theorem answerOutside_frame (acc : Bool) (length : U64) (row : conn.Conn B E) :
    ∃ (owed : Bool) (at_ : U64), answerOutside acc length row =
      { row with incarnation := { row.incarnation with
          ack_owed := owed
          recv_cold := { row.incarnation.recv_cold with invalid_ack_at := at_ } } } := by
  have paced : ∃ at_ : U64, (invalidAckPacedRow row length).2 =
      { row with incarnation.recv_cold.invalid_ack_at := at_ } := by
    unfold invalidAckPacedRow
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  obtain ⟨at_, paced⟩ := paced
  unfold answerOutside pacedAnswer
  rw [paced]
  cases acc
  · cases row.incarnation.state <;> cases (invalidAckPacedRow row length).1 <;>
      exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- On an acceptable segment the row is kept. -/
theorem answerOutside_accepted (length : U64) (row : conn.Conn B E) :
    answerOutside true length row = row := rfl

/-- Timestamps are on (`agreed.stamps`). -/
def stampsOn (row : conn.Conn B E) : Bool :=
  match row.incarnation.agreed.stamps with
  | .Off => false
  | .On => true

/-- ECN is on (`agreed.ecn`). -/
def ecnOn (row : conn.Conn B E) : Bool :=
  match row.incarnation.agreed.ecn with
  | .Off => false
  | .On => true

/-- The row is CLOSED. -/
def isClosed (row : conn.Conn B E) : Bool :=
  match row.incarnation.state with
  | .Closed => true
  | _ => false

/-- A FIN is queued or sent. -/
def finPending (row : conn.Conn B E) : Bool :=
  match row.incarnation.send.fin with
  | .None => false
  | _ => true

/-- A resend is owed. -/
def resendOwed (row : conn.Conn B E) : Bool :=
  match row.incarnation.resend with
  | .No => false
  | _ => true

/-- A keep-alive is owed. -/
def keepAliveOwed (row : conn.Conn B E) : Bool :=
  match row.incarnation.keep_alive_owed with
  | .Owed => true
  | .No => false

/-- Whether a row that is not CLOSED owes a segment at the end of the `Go`
tail, with `u` octets unsent: an ACK owed, unsent octets, a FIN queued or
sent, a resend owed, a keep-alive owed, or this end's SYN not sent. -/
def moreOwed (row : conn.Conn B E) (u : U64) : Bool :=
  row.incarnation.ack_owed || decide (u > 0#u64) || finPending row || resendOwed row ||
    keepAliveOwed row || decide (row.incarnation.send.next = row.incarnation.send.iss)

/-- The last step of the `Go` tail on the row `row6`: a CLOSED row is kept;
any other raises `owes` when it owes a segment (`unsent`, `moreOwed`). -/
inductive GoOwes (row6 : conn.Conn B E) : conn.Conn B E → Prop
  /-- CLOSED: kept. -/
  | closed (closed : row6.incarnation.state = .Closed) : GoOwes row6 row6
  /-- Not CLOSED: `owes` raised when it owes a segment. -/
  | live {u : U64} (live : row6.incarnation.state ≠ .Closed)
      (unsent : conn.Conn.unsent iR iM eR eM row6 = ok u) :
      GoOwes row6 (if moreOwed row6 u then { row6 with owes := true } else row6)

/-- The `Go` tail on the row `row1` that `arrive_ack_with` left, for a
segment of `length` that was acceptable when `acc`: `heard`, the TSopt step, `<CWR>`
read, the ECN step, the ECN setting of an old SYN,ACK, `arrive_text`, the paced ACK owed outside the window, then
what the row owes. -/
inductive GoTail (row1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (ce acc : Bool)
    (length : U64) : conn.Conn B E → Prop
  | run {cwr syn : Bool} {row2 row3 row4 entered row5 row' : conn.Conn B E}
      (heard : alive.Conn.heard iR iM eR eM row1 row1.now = ok row2)
      (stamp : GoStamp iR iM eR eM row2 seg acc row3)
      (readCwr : arrive.has seg.flags arrive.CWR = ok cwr)
      (mark : GoMark iR iM eR eM row3 ce acc cwr row4)
      (readSyn : arrive.has seg.flags arrive.SYN = ok syn)
      (synAck : GoSynAckEcn iR iM eR eM row4 seg syn entered)
      (text : arrive.Conn.arrive_text iR iM eR eM entered seg bytes = ok row5)
      (owes : GoOwes iR iM eR eM (answerOutside acc length row5) row') :
      GoTail row1 seg bytes ce acc length row'

/-- A run of `arrive_open_general_with` on `row`: the reply and the row it
leaves. -/
inductive ArriveOpenGeneralWithRun (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool) :
    arrive.Reply → conn.Conn B E → Prop
  /-- `<RST>`: `arrive_reset`. -/
  | reset {row' : conn.Conn B E} (readRst : arrive.has seg.flags arrive.RST = ok true)
      (reset : arrive.Conn.arrive_reset iR iM eR eM row seg.seq = ok row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- A repeated passive SYN is handled with the shared ACK pacing clock; its reply is the
  arrival's (`Advise` past R1). -/
  | passiveRetry {r : OpenReads} {reply : arrive.Reply} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (some reply, row')) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce reply row'
  /-- PAWS rejects the segment, or it is not acceptable and has no
  zero-window allowance: `invalid_ack_paced`, an ACK owed unless paced
  (`answer`), then `Unacceptable`. -/
  | unacceptable {r : OpenReads} {paced : Bool} {row0 row1 row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (rejected : r.rejected row.incarnation.recv.next = true)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (none, row))
      (pacing : conn.Conn.invalid_ack_paced iR iM eR eM row
        (r.pacedLength row.incarnation.state) = ok (paced, row0))
      (answer : row1 = if paced then row0 else ackOwed row0)
      (after : Unacceptable iR iM eR eM row1 seg r.pawsHit row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- An accepted SYN that is neither a repeated passive one nor an old one that is trimmed
  (`synEnds`): `arrive_open_syn`. -/
  | syn {r : OpenReads} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (syn : r.synEnds row = true)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (none, row))
      (openSyn : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- Accepted, past the fourth check, no `<ACK>`: dropped. -/
  | noAck {r : OpenReads} (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (goesOn : r.synEnds row = false)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (none, row))
      (noAck : r.ack = false) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row
  /-- An ACK before this end's SYN,ACK has gone: `ack_before_syn_ack`. -/
  | beforeSynAck {r : OpenReads} {reply : arrive.Reply} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (goesOn : r.synEnds row = false)
      (ack : r.ack = true) (unsent : r.unsent = true)
      (answer : arrive.Conn.ack_before_syn_ack iR iM eR eM row seg.ack = ok (reply, row')) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce reply row'
  /-- `arrive_ack_with` answered a `Step` other than `Go`: its reply, with
  `owes` raised by `ack_owed`. -/
  | stopped {r : OpenReads} {step : arrive.Step} {row1 : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (goesOn : r.synEnds row = false)
      (ack : r.ack = true) (sent : r.unsent = false)
      (ackWith : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack sackLen = ok (step, row1))
      (notGo : step ≠ .Go) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce (stepReply step)
        { row1 with owes := row1.incarnation.ack_owed || row1.owes }
  /-- `arrive_ack_with` answered `Go`: the `Go` tail. -/
  | go {r : OpenReads} {row1 row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (goesOn : r.synEnds row = false)
      (ack : r.ack = true) (sent : r.unsent = false)
      (ackWith : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack sackLen = ok (.Go, row1))
      (tail : GoTail iR iM eR eM row1 seg bytes ce r.acceptable r.length row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'

end TcpEffect
