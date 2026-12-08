import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.RetryPassiveSyn

/-! # `Conn::arrive_open_general_with`, the one place proofs read it

`arrive_open_general_with` runs the checks of RFC 9293 §3.10.7.4 on a
segment for a synchronized row (or SYN-RECEIVED), in the Rust's order:

1. An `<RST>` goes to `arrive_reset` (`reset`).
2. Every other segment is read (`OpenChecks`): its length, the PAWS
   verdict, the receive window, the acceptance test, its sequence number
   lifted to 64 bits and its SYN, ACK and URG flags.
3. A segment PAWS rejects, or one that is not acceptable and has no
   zero-window allowance, owes an ACK and is dropped; one that PAWS kept
   may still be a crossing SYN,ACK and goes to `time_wait_again`
   (`unacceptable`, with `ackOwed` and `Unacceptable`).
4. A SYN goes to `arrive_open_syn` (`syn`); a segment without `<ACK>` is
   dropped (`noAck`); an ACK before this end's SYN,ACK has gone goes to
   `ack_before_syn_ack` (`beforeSynAck`).
5. Any other ACK goes to `arrive_ack_with`. A `Step` other than `Go` ends
   the run, with `owes` raised by `ack_owed` (`stopped`); `Go` runs the
   rest (`go`, with `GoTail`): `heard`, the TSopt note, the ECN marks, the
   text, then what the row owes.

`arrive_open_general_with_effect` states a run as `ArriveOpenGeneralWithRun`.
It is the only proof that unfolds `arrive.Conn.arrive_open_general_with`.
A proof that has a run reads it with
`cases (arrive_open_general_with_effect …).mp run`; a proof that needs one
builds it with `(arrive_open_general_with_effect …).mpr (.go checks …)`.
-/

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

/-- Without CWR the ECN step clears nothing. -/
theorem ecnCleared_no_cwr (row : conn.Conn B E) : ecnCleared row false = row.incarnation.ecn := by
  unfold ecnCleared
  cases row.incarnation.agreed.ecn <;> rfl

/-- After the text, on a segment that was not acceptable (it came in on the
zero-window allowance), an ACK is owed unless the text closed the row. -/
def answerOutside (acc : Bool) (row : conn.Conn B E) : conn.Conn B E :=
  if acc then row
  else match row.incarnation.state with
    | .Closed => row
    | _ => { row with incarnation.ack_owed := true }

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
segment that was acceptable when `acc`: `heard`, the TSopt step, `<CWR>`
read, the ECN step, `arrive_text`, the ACK owed outside the window, then
what the row owes. -/
inductive GoTail (row1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (ce acc : Bool) :
    conn.Conn B E → Prop
  | run {cwr : Bool} {row2 row3 row4 row5 row' : conn.Conn B E}
      (heard : alive.Conn.heard iR iM eR eM row1 row1.now = ok row2)
      (stamp : GoStamp iR iM eR eM row2 seg acc row3)
      (readCwr : arrive.has seg.flags arrive.CWR = ok cwr)
      (mark : GoMark iR iM eR eM row3 ce acc cwr row4)
      (text : arrive.Conn.arrive_text iR iM eR eM row4 seg bytes = ok row5)
      (owes : GoOwes iR iM eR eM (answerOutside acc row5) row') :
      GoTail row1 seg bytes ce acc row'

/-- A run of `arrive_open_general_with` on `row`: the reply and the row it
leaves. -/
inductive ArriveOpenGeneralWithRun (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool) :
    arrive.Reply → conn.Conn B E → Prop
  /-- `<RST>`: `arrive_reset`. -/
  | reset {row' : conn.Conn B E} (readRst : arrive.has seg.flags arrive.RST = ok true)
      (reset : arrive.Conn.arrive_reset iR iM eR eM row seg.seq = ok row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- A repeated passive SYN is handled with the shared ACK pacing clock. -/
  | passiveRetry {r : OpenReads} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (rejected : r.rejected row.incarnation.recv.next = true)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (true, row')) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- PAWS rejects the segment, or it is not acceptable and has no
  zero-window allowance: `invalid_ack_paced`, an ACK owed unless paced
  (`answer`), then `Unacceptable`. -/
  | unacceptable {r : OpenReads} {paced : Bool} {row0 row1 row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (rejected : r.rejected row.incarnation.recv.next = true)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM row seg r.lifted r.pawsHit r.unsent =
        ok (false, row))
      (pacing : conn.Conn.invalid_ack_paced iR iM eR eM row
        (r.pacedLength row.incarnation.state) = ok (paced, row0))
      (answer : row1 = if paced then row0 else ackOwed row0)
      (after : Unacceptable iR iM eR eM row1 seg r.pawsHit row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- An accepted SYN: `arrive_open_syn`. -/
  | syn {r : OpenReads} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (syn : r.syn = true)
      (openSyn : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'
  /-- Accepted, no SYN, no `<ACK>`: dropped. -/
  | noAck {r : OpenReads} (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (noSyn : r.syn = false)
      (noAck : r.ack = false) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row
  /-- An ACK before this end's SYN,ACK has gone: `ack_before_syn_ack`. -/
  | beforeSynAck {r : OpenReads} {reply : arrive.Reply} {row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (noSyn : r.syn = false)
      (ack : r.ack = true) (unsent : r.unsent = true)
      (answer : arrive.Conn.ack_before_syn_ack iR iM eR eM row seg.ack = ok (reply, row')) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce reply row'
  /-- `arrive_ack_with` answered a `Step` other than `Go`: its reply, with
  `owes` raised by `ack_owed`. -/
  | stopped {r : OpenReads} {step : arrive.Step} {row1 : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (noSyn : r.syn = false)
      (ack : r.ack = true) (sent : r.unsent = false)
      (ackWith : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack sackLen = ok (step, row1))
      (notGo : step ≠ .Go) :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce (stepReply step)
        { row1 with owes := row1.incarnation.ack_owed || row1.owes }
  /-- `arrive_ack_with` answered `Go`: the `Go` tail. -/
  | go {r : OpenReads} {row1 row' : conn.Conn B E}
      (checks : OpenChecks iR iM eR eM row seg r)
      (accepted : r.rejected row.incarnation.recv.next = false) (noSyn : r.syn = false)
      (ack : r.ack = true) (sent : r.unsent = false)
      (ackWith : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack sackLen = ok (.Go, row1))
      (tail : GoTail iR iM eR eM row1 seg bytes ce r.acceptable row') :
      ArriveOpenGeneralWithRun row seg bytes sack sackLen ce .None row'

/-! ## The translation's matches and tests -/

private theorem stamps_read (row : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match row.incarnation.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = row.incarnation.agreed.stamps ∧ b = stampsOn row := by
  revert h
  unfold stampsOn
  cases row.incarnation.agreed.stamps <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem ecn_read (row : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match row.incarnation.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = row.incarnation.agreed.ecn ∧ b = ecnOn row := by
  revert h
  unfold ecnOn
  cases row.incarnation.agreed.ecn <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem ecn_on_read (row : conn.Conn B E) (b : Bool)
    (h : (match row.incarnation.agreed.ecn with
          | conn.Ecn.Off => (ok false : Result Bool)
          | conn.Ecn.On => ok true) = ok b) :
    b = ecnOn row := by
  revert h
  unfold ecnOn
  cases row.incarnation.agreed.ecn <;> intro h <;> exact (Result.ok_injective h).symm

private theorem state_read (row : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match row.incarnation.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = row.incarnation.state ∧ b = isClosed row := by
  revert h
  unfold isClosed
  cases row.incarnation.state <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem fin_read (row : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match row.incarnation.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)) = ok (f, b)) :
    f = row.incarnation.send.fin ∧ b = !finPending row := by
  revert h
  unfold finPending
  cases row.incarnation.send.fin <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem resend_read (row : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match row.incarnation.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = row.incarnation.resend ∧ b = !resendOwed row := by
  revert h
  unfold resendOwed
  cases row.incarnation.resend <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem keep_alive_read (row : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match row.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = row.incarnation.keep_alive_owed ∧ b = keepAliveOwed row := by
  revert h
  unfold keepAliveOwed
  cases row.incarnation.keep_alive_owed <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem step_read (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    b = true ↔ step = .Go := by
  revert h
  cases step <;> intro h <;> rw [← Result.ok_injective h] <;> simp

private theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : Result α} {x : α}
    (h : (if c then a else b) = ok x) : (c ∧ a = ok x) ∨ (¬ c ∧ b = ok x) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by rwa [ite_eq_left hc] at h⟩
  · exact Or.inr ⟨hc, by rwa [ite_eq_right hc] at h⟩

private theorem synced_read (row : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match row.incarnation.state with
          | conn.State.Closed => (ok (conn.State.Closed, false) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, true)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, true)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, true)
          | conn.State.CloseWait => ok (conn.State.CloseWait, true)
          | conn.State.Closing => ok (conn.State.Closing, true)
          | conn.State.LastAck => ok (conn.State.LastAck, true)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = row.incarnation.state ∧ b = isSyncedNonTw row.incarnation.state := by
  revert h
  unfold isSyncedNonTw
  cases row.incarnation.state <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem state_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with
        state := row.incarnation.state } } :
      conn.Conn B E) = row := rfl

private theorem stamps_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with
        agreed := { row.incarnation.agreed with stamps := row.incarnation.agreed.stamps } } } :
      conn.Conn B E) = row := rfl

private theorem ecn_agreed_eta (row : conn.Conn B E) (es : conn.EcnState) :
    ({ row with incarnation := { row.incarnation with
        agreed := { row.incarnation.agreed with ecn := row.incarnation.agreed.ecn }, ecn := es } } :
      conn.Conn B E) = { row with incarnation.ecn := es } := rfl

/-- The test of the unacceptable branch as the translation writes it. -/
private theorem rejected_eq (row : conn.Conn B E) (r : OpenReads) :
    ((r.paws && decide (¬ r.unsent = true)) ||
      (decide (¬ r.acceptable = true) &&
        decide (¬ (((decide (r.window = 0#u64) && decide (¬ r.syn = true)) &&
          ((decide (r.lifted = row.incarnation.recv.next) && (r.ack || r.urg)) ||
            (decide (r.lifted = core.num.U64.saturating_add row.incarnation.recv.next 1#u64) &&
              r.ack))) = true)))) =
      r.rejected row.incarnation.recv.next := by
  simp only [OpenReads.rejected, OpenReads.pawsHit, OpenReads.zeroWindow, decide_not,
    Bool.decide_eq_true]

private theorem paws_hit_eq (r : OpenReads) :
    (r.paws && decide (¬ r.unsent = true)) = r.pawsHit := by
  simp only [OpenReads.pawsHit, decide_not, Bool.decide_eq_true]

/-- The owed-segment test at the end of the `Go` tail as the translation
writes it. -/
private theorem more_owed_eq (row : conn.Conn B E) (u : U64) :
    (((((row.incarnation.ack_owed || decide (u > 0#u64)) || decide (¬ (!finPending row) = true)) ||
        decide (¬ (!resendOwed row) = true)) || keepAliveOwed row) ||
        decide (row.incarnation.send.next = row.incarnation.send.iss)) = moreOwed row u := by
  unfold moreOwed
  cases finPending row <;> cases resendOwed row <;> rfl

/-! ## From a run to `ArriveOpenGeneralWithRun` -/

/-- A run of `arrive_open_general_with` is an `ArriveOpenGeneralWithRun`. -/
theorem arrive_open_general_with_to_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      ok (reply, row')) :
    ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row' := by
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨rst, readRst, h⟩ := Library.bind_ok_inv h
  rcases ite_ok h with ⟨isRst, h⟩ | ⟨notRst, h⟩
  · obtain ⟨row1, reset, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [isRst] at readRst
    exact .reset readRst reset
  have readRst : arrive.has seg.flags arrive.RST = ok false := by
    rw [readRst]; simpa using notRst
  obtain ⟨unsent, synAckUnsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨length, segmentLength, h⟩ := Library.bind_ok_inv h
  obtain ⟨paws, pawsRejects, h⟩ := Library.bind_ok_inv h
  obtain ⟨window, receiveWindow, h⟩ := Library.bind_ok_inv h
  obtain ⟨acc, acceptable, h⟩ := Library.bind_ok_inv h
  obtain ⟨lifted, liftSeq, h⟩ := Library.bind_ok_inv h
  obtain ⟨syn, readSyn, h⟩ := Library.bind_ok_inv h
  obtain ⟨ack, readAck, h⟩ := Library.bind_ok_inv h
  obtain ⟨urg, readUrg, h⟩ := Library.bind_ok_inv h
  obtain ⟨sat, satRun, h⟩ := Library.bind_ok_inv h
  have satEq : sat = core.num.U64.saturating_add row.incarnation.recv.next 1#u64 := by
    simp only [lift] at satRun; exact (Result.ok_injective satRun).symm
  subst satEq
  let r : OpenReads := ⟨unsent, length, paws, window, acc, lifted, syn, ack, urg⟩
  have checks : OpenChecks iR iM eR eM row seg r :=
    ⟨readRst, synAckUnsent, segmentLength, pawsRejects, receiveWindow, acceptable,
      liftSeq, readSyn, readAck, readUrg⟩
  have test := rejected_eq row r
  rcases ite_ok h with ⟨turned, h⟩ | ⟨passed, h⟩
  · have rejected : r.rejected row.incarnation.recv.next = true := by rw [← test]; exact turned
    rw [paws_hit_eq r] at h
    obtain ⟨⟨retried, retryRow⟩, retry, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    rcases ite_ok h with ⟨didRetry, h⟩ | ⟨declined, h⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .passiveRetry checks rejected (didRetry ▸ retry)
    have notRetried : retried = false := Bool.eq_false_iff.mpr declined
    rw [notRetried] at retry
    have unchanged := retry_passive_syn_declined iR iM eR eM retry
    subst retryRow
    obtain ⟨⟨s1, synced⟩, readSynced, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := synced_read row s1 synced readSynced
    simp only [uncurry_apply_pair, state_eta] at h
    obtain ⟨pl, readPl, h⟩ := Library.bind_ok_inv h
    have plEq : pl = r.pacedLength row.incarnation.state := by
      unfold OpenReads.pacedLength
      dsimp only [r]
      cases hb : (syn && isSyncedNonTw row.incarnation.state) <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at readPl ⊢ <;>
        exact (Result.ok_injective readPl).symm
    subst plEq
    obtain ⟨⟨paced, row0⟩, pacing, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨row1, answerStep, h⟩ := Library.bind_ok_inv h
    have answer : row1 = if paced then row0 else ackOwed row0 := by
      cases paced <;> simp only [Bool.false_eq_true, ↓reduceIte] at answerStep ⊢ <;>
        exact (Result.ok_injective answerStep).symm
    rcases ite_ok h with ⟨hit, h⟩ | ⟨miss, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hit' : r.pawsHit = true := by exact hit
      exact .unacceptable checks rejected retry pacing answer (.paws hit')
    · have miss' : r.pawsHit = false := by
        exact Bool.eq_false_iff.mpr miss
      simp only [lift, bind_ok] at h
      obtain ⟨row2, crossStep, h⟩ := Library.bind_ok_inv h
      obtain ⟨row3, timeWait, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      split at crossStep
      · rename_i synAck
        exact .unacceptable checks rejected retry pacing answer (.crossing miss' synAck crossStep timeWait)
      · rename_i notSynAck
        rw [← Result.ok_injective crossStep] at timeWait
        exact .unacceptable checks rejected retry pacing answer (.outside miss' notSynAck timeWait)
  have accepted : r.rejected row.incarnation.recv.next = false := by
    rw [← test]; exact Bool.eq_false_iff.mpr passed
  rcases ite_ok h with ⟨isSyn, h⟩ | ⟨notSyn, h⟩
  · obtain ⟨row1, openSyn, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .syn checks accepted isSyn openSyn
  have noSyn : r.syn = false := Bool.eq_false_iff.mpr notSyn
  rcases ite_ok h with ⟨isAck, h⟩ | ⟨notAck, h⟩
  swap
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .noAck checks accepted noSyn (Bool.eq_false_iff.mpr notAck)
  rcases ite_ok h with ⟨isUnsent, h⟩ | ⟨notUnsent, h⟩
  · exact .beforeSynAck checks accepted noSyn isAck isUnsent h
  have sent : r.unsent = false := Bool.eq_false_iff.mpr notUnsent
  obtain ⟨⟨step, row1⟩, ackWith, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b7, readStep, h⟩ := Library.bind_ok_inv h
  have goIff := step_read step b7 readStep
  rcases ite_ok h with ⟨isGo, h⟩ | ⟨notGo, h⟩
  swap
  · have notGo' : step ≠ .Go := fun go => notGo (goIff.mpr go)
    obtain ⟨b8, owed, h⟩ := Library.bind_ok_inv h
    have b8Eq : b8 = (row1.incarnation.ack_owed || row1.owes) := by
      cases hx : row1.incarnation.ack_owed <;>
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at owed <;>
        rw [← Result.ok_injective owed] <;> simp
    subst b8Eq
    cases step with
    | Go => exact absurd rfl notGo'
    | Drop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .stopped checks accepted noSyn isAck sent ackWith notGo'
    | Reset reset =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .stopped checks accepted noSyn isAck sent ackWith notGo'
  rw [goIff.mp isGo] at ackWith
  -- The `Go` tail.
  obtain ⟨row2, heard, h⟩ := Library.bind_ok_inv h
  obtain ⟨row3, stampStep, h⟩ := Library.bind_ok_inv h
  have stamp : GoStamp iR iM eR eM row2 seg acc row3 := by
    split at stampStep
    · rename_i accepted
      obtain ⟨⟨s1, b8⟩, readStamps, stampStep⟩ := Library.bind_ok_inv stampStep
      obtain ⟨rfl, rfl⟩ := stamps_read row2 s1 b8 readStamps
      simp only [uncurry_apply_pair, stamps_eta] at stampStep
      unfold stampsOn at stampStep
      cases hs : row2.incarnation.agreed.stamps
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at stampStep
        rw [← Result.ok_injective stampStep]
        exact .kept (Or.inr hs)
      · simp only [hs, ↓reduceIte] at stampStep
        exact .noted accepted hs stampStep
    · rename_i rejected
      rw [← Result.ok_injective stampStep]
      exact .kept (Or.inl (Bool.eq_false_iff.mpr rejected))
  obtain ⟨⟨e, b8⟩, readEcn, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := ecn_read row3 e b8 readEcn
  simp only [uncurry_apply_pair] at h
  obtain ⟨cwr, readCwr, h⟩ := Library.bind_ok_inv h
  obtain ⟨es, clear, h⟩ := Library.bind_ok_inv h
  have cleared : es = ecnCleared row3 cwr := by
    revert clear
    unfold ecnCleared ecnOn
    cases row3.incarnation.agreed.ecn <;> cases cwr <;> intro clear <;>
      simp only [Bool.false_and, Bool.and_self, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at clear ⊢ <;>
      exact (Result.ok_injective clear).symm
  subst cleared
  obtain ⟨b10, readOn, h⟩ := Library.bind_ok_inv h
  obtain rfl := ecn_on_read row3 b10 readOn
  obtain ⟨row4, markStep, h⟩ := Library.bind_ok_inv h
  have mark : GoMark iR iM eR eM row3 ce acc cwr row4 := by
    simp only [ecn_agreed_eta] at markStep
    rcases ite_ok markStep with ⟨go, markStep⟩ | ⟨stay, markStep⟩
    · simp only [Bool.and_eq_true] at go
      obtain ⟨⟨ce_, accepted⟩, on⟩ := go
      have on' : row3.incarnation.agreed.ecn = .On := by
        revert on; unfold ecnOn; cases row3.incarnation.agreed.ecn <;> simp
      refine .marked ce_ accepted on' ?_
      unfold ecnCleared at markStep
      rw [on'] at markStep
      cases cwr <;> exact markStep
    · rw [← Result.ok_injective markStep]
      refine .unmarked ?_
      cases ce
      · exact Or.inl rfl
      · cases acc
        · exact Or.inr (Or.inl rfl)
        · right; right
          revert stay; unfold ecnOn
          cases row3.incarnation.agreed.ecn <;> simp
  obtain ⟨row5, text, h⟩ := Library.bind_ok_inv h
  obtain ⟨row6, answerStep, h⟩ := Library.bind_ok_inv h
  have answered : row6 = answerOutside acc row5 := by
    unfold answerOutside
    split at answerStep
    · rename_i accepted
      simp only [accepted, ↓reduceIte]
      exact (Result.ok_injective answerStep).symm
    · rename_i rejected
      simp only [Bool.eq_false_iff.mpr rejected, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨s1, b11⟩, readState, answerStep⟩ := Library.bind_ok_inv answerStep
      obtain ⟨rfl, rfl⟩ := state_read row5 s1 b11 readState
      simp only [uncurry_apply_pair] at answerStep
      obtain ⟨b12, owed, answerStep⟩ := Library.bind_ok_inv answerStep
      rw [← Result.ok_injective answerStep]
      unfold isClosed at owed
      cases hs : row5.incarnation.state <;>
        (simp only [hs, ↓reduceIte, Bool.false_eq_true] at owed
         rw [← Result.ok_injective owed])
      -- CLOSED keeps the row.
      dsimp only
      rw [← hs]
  subst answered
  obtain ⟨⟨s1, b11⟩, readState, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := state_read (answerOutside acc row5) s1 b11 readState
  simp only [uncurry_apply_pair] at h
  rcases ite_ok h with ⟨closed, h⟩ | ⟨open_, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have closed' : (answerOutside acc row5).incarnation.state = .Closed := by
      unfold isClosed at closed
      revert closed
      cases (answerOutside acc row5).incarnation.state <;> simp
    exact .go checks accepted noSyn isAck sent ackWith
      (.run heard stamp readCwr mark text (.closed closed'))
  have live : (answerOutside acc row5).incarnation.state ≠ .Closed := by
    intro closed
    apply open_
    unfold isClosed
    rw [closed]
  obtain ⟨u, unsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨f, b12⟩, readFin, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := fin_read (answerOutside acc row5) f b12 readFin
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨rs, b13⟩, readResend, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := resend_read (answerOutside acc row5) rs b13 readResend
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨ka, b14⟩, readKa, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := keep_alive_read (answerOutside acc row5) ka b14 readKa
  simp only [uncurry_apply_pair] at h
  rw [more_owed_eq] at h
  have tail := GoTail.run (iR := iR) (iM := iM) (eR := eR) (eM := eM) (bytes := bytes)
    heard stamp readCwr mark text (.live live unsent)
  rcases ite_ok h with ⟨more, h⟩ | ⟨quiet, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [more, ↓reduceIte] at tail
    exact .go checks accepted noSyn isAck sent ackWith tail
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [quiet, Bool.false_eq_true, ↓reduceIte] at tail
    exact .go checks accepted noSyn isAck sent ackWith tail

/-! ## From `ArriveOpenGeneralWithRun` to a run -/

/-- The translation past the reads of `OpenChecks`, up to the unacceptable
test, rewritten with what the checks answered. -/
local macro "open_checked " row:ident r:ident checks:ident :
    tactic => `(tactic| (
  unfold arrive.Conn.arrive_open_general_with
  rw [($checks).readRst, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [($checks).synAckUnsent, bind_ok, ($checks).segmentLength, bind_ok, ($checks).pawsRejects,
    bind_ok, ($checks).receiveWindow, bind_ok, ($checks).acceptable, bind_ok, ($checks).liftSeq,
    bind_ok, ($checks).readSyn, bind_ok, ($checks).readAck, bind_ok, ($checks).readUrg, bind_ok]
  simp only [lift, bind_ok]
  rw [rejected_eq $row $r]))

/-- An `ArriveOpenGeneralWithRun` is a run of `arrive_open_general_with`. -/
theorem arrive_open_general_with_of_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (run : ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row') :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      ok (reply, row') := by
  match run with
  | .reset (readRst := readRst) (reset := reset) .. =>
    unfold arrive.Conn.arrive_open_general_with
    rw [readRst, bind_ok]
    simp only [↓reduceIte, reset, bind_ok]
  | .passiveRetry (r := r) (checks := checks) (rejected := rejected) (retry := retry) =>
    open_checked row r checks
    rw [ite_eq_left rejected, paws_hit_eq, retry, bind_ok]
    rfl
  | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (row' := row')
      (checks := checks) (rejected := rejected) (retry := retry) (pacing := pacing) (answer := answer)
      (after := after) .. =>
    open_checked row r checks
    rw [ite_eq_left rejected, paws_hit_eq, retry, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row.incarnation.state, isSyncedNonTw row.incarnation.state))).trans ?_
    · unfold isSyncedNonTw; cases row.incarnation.state <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair, state_eta]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (r.pacedLength row.incarnation.state))).trans ?_
    · unfold OpenReads.pacedLength
      cases (r.syn && isSyncedNonTw row.incarnation.state) <;> rfl
    rw [bind_ok, pacing, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row1)).trans ?_
    · rw [answer]
      cases paced <;> rfl
    rw [bind_ok]
    match after with
    | .paws (hit := hit) .. =>
      rw [ite_eq_left hit]
    | .crossing (row2 := row2) (row' := row') (miss := miss) (synAck := synAck)
        (crossed := crossed) (timeWait := timeWait) .. =>
      rw [ite_eq_right (Bool.eq_false_iff.mp miss), ite_eq_left synAck]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row2)).trans ?_
      · exact crossed
      rw [bind_ok, timeWait, bind_ok]
    | .outside (miss := miss) (notSynAck := notSynAck) (timeWait := timeWait) .. =>
      rw [ite_eq_right (Bool.eq_false_iff.mp miss), ite_eq_right notSynAck, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row')).trans ?_
      · exact timeWait
      rw [bind_ok]
  | .syn (r := r) (checks := checks) (accepted := accepted) (syn := syn) (openSyn := openSyn) .. =>
    open_checked row r checks
    rw [ite_eq_right (Bool.eq_false_iff.mp accepted), ite_eq_left syn, openSyn, bind_ok]
  | .noAck (r := r) (checks := checks) (accepted := accepted) (noSyn := noSyn) (noAck := noAck) .. =>
    open_checked row r checks
    rw [ite_eq_right (Bool.eq_false_iff.mp accepted), ite_eq_right (Bool.eq_false_iff.mp noSyn),
      ite_eq_right (Bool.eq_false_iff.mp noAck)]
  | .beforeSynAck (r := r) (checks := checks) (accepted := accepted) (noSyn := noSyn) (ack := ack)
      (unsent := unsent) (answer := answer) .. =>
    open_checked row r checks
    rw [ite_eq_right (Bool.eq_false_iff.mp accepted), ite_eq_right (Bool.eq_false_iff.mp noSyn), ite_eq_left ack,
      ite_eq_left unsent]
    exact answer
  | .stopped (r := r) (step := step) (row1 := row1) (checks := checks) (accepted := accepted)
      (noSyn := noSyn) (ack := ack) (sent := sent) (ackWith := ackWith) (notGo := notGo) .. =>
    open_checked row r checks
    rw [ite_eq_right (Bool.eq_false_iff.mp accepted), ite_eq_right (Bool.eq_false_iff.mp noSyn), ite_eq_left ack,
      ite_eq_right (Bool.eq_false_iff.mp sent), ackWith, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok false)).trans ?_
    · cases step with
      | Go => exact absurd rfl notGo
      | Drop => rfl
      | Reset _ => rfl
    rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row1.incarnation.ack_owed || row1.owes))).trans ?_
    · cases row1.incarnation.ack_owed <;> simp
    rw [bind_ok]
    cases step with
    | Go => exact absurd rfl notGo
    | Drop => rfl
    | Reset _ => rfl
  | .go (r := r) (checks := checks) (accepted := accepted) (noSyn := noSyn) (ack := ack)
      (sent := sent) (ackWith := ackWith) (tail := tail) .. =>
    open_checked row r checks
    rw [ite_eq_right (Bool.eq_false_iff.mp accepted), ite_eq_right (Bool.eq_false_iff.mp noSyn), ite_eq_left ack,
      ite_eq_right (Bool.eq_false_iff.mp sent), ackWith, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok true)).trans ?_
    · rfl
    rw [bind_ok]
    simp only [↓reduceIte]
    match tail with
    | .run (cwr := cwr) (row2 := row2) (row3 := row3) (row4 := row4) (row5 := row5) (heard := heard)
        (stamp := stamp) (readCwr := readCwr) (mark := mark) (text := text) (owes := owes) .. =>
    rw [heard, bind_ok]
    -- The TSopt step.
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row3)).trans ?_
    · match stamp with
      | .noted (accepted := accepted) (on := on) (note := note) .. =>
        rw [ite_eq_left accepted]
        refine (congrArg (fun x => Std.bind x _)
          (?_ : _ = ok (row2.incarnation.agreed.stamps, true))).trans ?_
        · rw [on]
        rw [bind_ok]
        simp only [uncurry_apply_pair, stamps_eta, ↓reduceIte]
        exact note
      | .kept (skip := skip) .. =>
        cases hacc : r.acceptable
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · have off : row2.incarnation.agreed.stamps = .Off := by
            rcases skip with notAcc | off
            · rw [hacc] at notAcc; cases notAcc
            · exact off
          simp only [↓reduceIte]
          refine (congrArg (fun x => Std.bind x _)
            (?_ : _ = ok (row2.incarnation.agreed.stamps, false))).trans ?_
          · rw [off]
          rw [bind_ok]
          simp only [uncurry_apply_pair, stamps_eta, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    -- The ECN step.
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row3.incarnation.agreed.ecn, ecnOn row3))).trans ?_
    · unfold ecnOn; cases row3.incarnation.agreed.ecn <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [readCwr, bind_ok]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (ecnCleared row3 cwr))).trans ?_
    · unfold ecnCleared ecnOn
      cases row3.incarnation.agreed.ecn <;> cases cwr <;> rfl
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (ecnOn row3))).trans ?_
    · unfold ecnOn; cases row3.incarnation.agreed.ecn <;> rfl
    rw [bind_ok, ecn_agreed_eta, ecn_agreed_eta]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row4)).trans ?_
    · match mark with
      | .marked (ce_ := ce_) (accepted := accepted) (on := on) (refresh := refresh) .. =>
        have go : (ce && r.acceptable && ecnOn row3) = true := by
          simp only [ce_, accepted, ecnOn, on, Bool.and_self]
        rw [ite_eq_left go]
        unfold ecnCleared
        rw [on]
        cases cwr <;> exact refresh
      | .unmarked (skip := skip) .. =>
        have stay : (ce && r.acceptable && ecnOn row3) = false := by
          unfold ecnOn
          rcases skip with off | off | off <;> simp only [off, Bool.false_and, Bool.and_false]
        rw [ite_eq_right (Bool.eq_false_iff.mp stay)]
    rw [bind_ok, text, bind_ok]
    -- The ACK owed outside the window.
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (answerOutside r.acceptable row5))).trans ?_
    · unfold answerOutside
      cases r.acceptable
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (congrArg (fun x => Std.bind x _)
          (?_ : _ = ok (row5.incarnation.state, isClosed row5))).trans ?_
        · unfold isClosed; cases row5.incarnation.state <;> rfl
        rw [bind_ok]
        simp only [uncurry_apply_pair]
        unfold isClosed
        cases hs : row5.incarnation.state <;>
          simp only [↓reduceIte, bind_ok, Bool.false_eq_true]
        -- CLOSED keeps the row.
        rw [← hs]
      · simp only [↓reduceIte]
    rw [bind_ok]
    -- What the row owes.
    match owes with
    | .closed (closed := closed) .. =>
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable row5).incarnation.state, true))).trans ?_
      · rw [closed]
      rw [bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
    | .live (u := u) (live := live) (unsent := unsent) .. =>
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable row5).incarnation.state, false))).trans ?_
      · cases hs : (answerOutside r.acceptable row5).incarnation.state <;>
          first | exact absurd hs live | rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok u)).trans ?_
      · exact unsent
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable row5).incarnation.send.fin,
          !finPending (answerOutside r.acceptable row5)))).trans ?_
      · unfold finPending
        cases (answerOutside r.acceptable row5).incarnation.send.fin <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable row5).incarnation.resend,
          !resendOwed (answerOutside r.acceptable row5)))).trans ?_
      · unfold resendOwed
        cases (answerOutside r.acceptable row5).incarnation.resend <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable row5).incarnation.keep_alive_owed,
          keepAliveOwed (answerOutside r.acceptable row5)))).trans ?_
      · unfold keepAliveOwed
        cases (answerOutside r.acceptable row5).incarnation.keep_alive_owed <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      rw [more_owed_eq]
      by_cases more : moreOwed (answerOutside r.acceptable row5) u = true
      · rw [ite_eq_left more, ite_eq_left more]
      · rw [ite_eq_right more, ite_eq_right more]

/-- The effect lemma of `Conn::arrive_open_general_with`. -/
theorem arrive_open_general_with_effect (row : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ce : Bool) (reply : arrive.Reply) (row' : conn.Conn B E) :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
        ok (reply, row') ↔
      ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row' :=
  ⟨arrive_open_general_with_to_run iR iM eR eM, arrive_open_general_with_of_run iR iM eR eM⟩

/-- On a segment the acceptance test refuses, the IP CE mark changes nothing:
the run reads `ce` only for an acceptable segment (RFC 3168 §6.1.5). An
equation over the whole `Result`, failures included, which the iff over `ok`
cannot give. -/
theorem arrive_open_general_with_ce_unaccepted {row : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {length window : U64}
    (segmentLength : arrive.segment_length seg = ok length)
    (receiveWindow : conn.Conn.receive_window iR iM eR eM row = ok window)
    (unaccepted : arrive.acceptable row.incarnation.recv.next window seg.seq length = ok false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen false := by
  unfold arrive.Conn.arrive_open_general_with
  simp only [segmentLength, receiveWindow, unaccepted, bind_ok, Bool.and_false, Bool.false_and]

end TcpEffect
