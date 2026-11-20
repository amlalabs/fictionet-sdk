import TcpEngineRefines.Events
import TcpEngineRefines.Trunk
import TcpEngineRefines.Send.Record
import TcpEngineRefines.Receive.ReceiveText
import TcpEngineSpec.Inner
import TcpEngineSpec.Words

/-! # The contract of each translated function

The Fable parallel plan of 2026-11-19, "Contracts first". One `def … : Prop`
for each function of `rules.rs` that has no proof yet, in the form every
proved leaf has (`send_fin_mid`, `receive_fin_mid`, `update_path_mid`):
from the relation in the middle of an event (`Mid W s a t [] fx`) the
translated function returns, and the engine is then related to the spec
function's TCB, with the spec function's effects staged after `fx`.

A unit proves `theorem f_of (callee contracts as hypotheses) : FContract`.
`Assemble.lean` discharges them in call order with `exact`. A theorem
proved over a contract hypothesis is not counted until the contract is
discharged. A unit that finds its contract false posts the counterexample
on the ledger the same turn; it does not add a premise.

What every contract may assume, and nothing else:

- `Mid W s a t [] fx`: the relation, with nothing released. Every function
  here runs before `hold_acks(false)`, so `rel` is `[]`
  (`Mid.releasing_zero` gives `s.releasing.val = 0`).
- `Inside a.choice n t`: `TcpSpec.Inner` (`TcpEngineSpec/Inner.lean`, what
  every spec sub-function keeps, `n` sequence cycles past the machine's
  margin) and the send-side invariant. The spec service proves the keep
  lemmas; a caller gets `Inside` for the TCB between two calls from them.
- The margin, for a function whose calls move a position:
  `n + k ≤ TcpSpec.innerSlack`, `k` the number of moves (one for `dispatch`
  with its FIN, one for a probe, one for `receive_data`). An event's core
  starts with `n ≤ 2`, and no event moves more than four times (an
  acceptable ACK: the window update, the send it releases, the retained
  SYN's data, the segment's own data).
- Room for the function's own effects in the 24 staged places:
  `fx.length + (the spec effects).length ≤ 24`.
- For a segment that arrived: `Clipped` (the core clip at the input points
  gives it; the retained SYN has it from the relation).
- For a function that reads or adds to a counting word: `t.WordsFit`
  (each word below `2^63`); for one that grows a word and then calls
  another: `t.WordsNear` (each below `2^62 + 2^50`), passed down with a
  frame or growth lemma (`TcpEngineSpec/Words.lean`). A contract takes one
  only if its own proof, or a callee contract it is proved over, reads it.

Proved functions have no contract here; their theorems are the contract:
`sack_blocks_spec`, the ACK leaves of `Send/AckLeaves.lean` (unit T8: `take_ack_mid`,
`offered_window_spec`, `is_duplicate_ack_spec`, `acked_text_spec`, `ack_before_spec`,
`ack_window_mid`, `react_ecn_mid`, `ack_fin_mid`), `send_fin_mid`, `receive_text_mid`,
`receive_fin_mid`, `receive_urgent_mid`, `acknowledge_mid`,
`challenge_mid`, `update_recent_mid`, `update_path_mid`,
`enter_time_wait_mid`, `flush_mid`, `hold_release_mid` (`hold_acks(false)`),
`record_segment_spec`, `finish_segment_spec`, `decorate_ack_spec`, `decorate_sack_spec`,
`decorate_flags_spec`, `queue_segment_spec`, `timers_spec`, the poll arms
of `Timers/Poll.lean` and `Timers/PollKeep.lean`, and the command cores of
`Events/`.

The events themselves (`BelowEvent`, `CommandEvent`, `PollEvent`,
`FinishBatchEvent`, `DispatchEvent`, `DeliverEvent`, `CountRead`,
`WouldRead`, `FinReadyRead`) and the two core contracts (`CommandCore`,
`BelowCore`) are in `Events.lean` and `Shell.lean`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type}

/-- RFC 9293 section 3.4.1: the ISS an event starting from `t` carries. The
engine draws the world's number at the clock and places it in its cycle
`[2^32, 2^33)` (`draw_iss`, `TcpSpec.Event.IssInCycle`). -/
def drawnIss (W : World B S) (t : TcpSpec.Tcb) : Int :=
  2 ^ 32 + ((TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now)).toNat : Int)

/-- What a contract assumes of the spec TCB `t` in the middle of an event,
`n` sequence cycles past the machine's margin: `TcpSpec.Inner`
(`TcpEngineSpec/Inner.lean`) and the send-side invariant
(`TcpSpec.SendReach.Side`: the retransmission queue is a chain from
SND.UNA to SND.NXT, the buffer's room, the timestamp records). The spec
service proves that each spec sub-function keeps both. -/
def Inside (c : TcpSpec.Choice) (n : Nat) (t : TcpSpec.Tcb) : Prop :=
  TcpSpec.Inner c n t ∧ ∃ S Y D, TcpSpec.SendReach.Side S Y D t

/-- RFC 7323 section 4, the engine's records (spec issue E10): a timestamp
record at or below SND.UNA exists only while SND.UNA = SND.NXT. It holds
at an event's start (`TcpSpec.Ready.stale`) and until the event's first
send; the engine keeps only the records above SND.UNA, so a function that
takes a timestamp sample reads it. -/
def Fresh (t : TcpSpec.Tcb) : Prop :=
  ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext

/-- What the finalizer reads of the TCB an event's core leaves: `Inside`
at the full slack, with no count of how the event spent it. The finalizer
moves no position and counts no received octet. -/
def Settled (t : TcpSpec.Tcb) : Prop :=
  t.Wf ∧ TcpSpec.Positions t ∧ t.now < TcpSpec.horizon ∧ t.Carried ∧
    t.unackedSegments ≤ 2 ∧ t.IssBelow ∧ t.SackSafe ∧
    t.Within TcpSpec.innerSlack ∧ ∃ S Y D, TcpSpec.SendReach.Side S Y D t

/-- A TCB that is `Inside` is `Settled`. -/
theorem Inside.settled {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t) :
    Settled t :=
  ⟨h.1.wf, h.1.positions, h.1.clock, h.1.carried, h.1.segments, h.1.iss, h.1.sack,
    h.1.within.mono h.1.few, h.2⟩

section

variable (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)

local notation "Eng" => TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER

/-! ## Rendering (unit T5) -/

/-- `Ranges::span`: the retained text from `position`, `count` octets of
it, as an exact payload. -/
def SpanContract : Prop :=
  ∀ (r : send.Ranges B SLOTS) (base : Int) (text : List UInt8) (st : S) (position count : U64),
    RangesView W r base text → W.Serves st →
    base ≤ (position.val : Int) → (position.val : Int) + count.val ≤ base + text.length →
    count.val ≤ Usize.max →
    ∃ pl st', send.Ranges.span W.asRef W.asMut W.clone W.services r position count st =
        ok (pl, st') ∧
      payload W.view pl = (text.drop ((position.val : Int) - base).toNat).take count.val ∧
      PayloadExact W.view pl ∧ W.Serves st'

/-- `render` for any queue entry over the retained text (RFC 9293 sections
3.8 and 3.10.7.4, `TcpSpec.render`). The segment is as the engine builds
it: exact payload, no SACK option. -/
def RenderContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (base : Int) (text : List UInt8) (e : send.Sent) (sp : TcpSpec.Sent),
    Mid W s a t [] fx → Inside a.choice n t →
    RangesView W s.ranges base text → SentRel base text e sp → sentEnd e < 2 ^ 64 →
    ∃ seg s', rules.TcpConnection.render W.asRef W.asMut W.clone W.services s e = ok (seg, s') ∧
      segment W.view seg = TcpSpec.render t sp ∧
      PayloadExact W.view seg.payload ∧ Raw seg ∧ Mid W s' a t [] fx

/-! ## Sending (units T6, T7) -/

/-- `may_dispatch` is `TcpSpec.mayDispatch` (RFC 9293 sections 3.7.4 and
3.8.6.2.1). -/
def MayDispatchContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (count : U64),
    Mid W s a t [] fx → Inside a.choice n t →
    ∃ b, rules.TcpConnection.may_dispatch W.asRef W.asMut W.clone W.services s count = ok b ∧
      (b = true ↔ TcpSpec.mayDispatch t count.val)

/-- `dispatch` is `TcpSpec.dispatch` (RFC 9293 sections 3.8.6.2.1 and
3.9.1.2, RFC 5681 sections 3.1, 3.2 and 4.1). -/
def DispatchContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (count : U64),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.WordsFit →
    fx.length + (TcpSpec.dispatch t a.choice count.val).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.dispatch W.asRef W.asMut W.clone W.services s count = ok s' ∧
      Mid W s' a (TcpSpec.dispatch t a.choice count.val).1 []
        (fx ++ (TcpSpec.dispatch t a.choice count.val).2)

/-- `retransmit_head` is `TcpSpec.retransmitHead` (RFC 9293 section 3.8.6,
RFC 7323 section 2.4). -/
def RetransmitHeadContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    t.WordsFit →
    fx.length + (TcpSpec.retransmitHead t).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.retransmit_head W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.retransmitHead t).1 [] (fx ++ (TcpSpec.retransmitHead t).2)

/-- `timeout` is the retransmission arm of `TcpSpec.poll` (RFC 6298 rules
5.4 to 5.7, RFC 5681 section 3.1), stated as the poll arms of
`Timers/Poll.lean` are: under the conditions that select the arm. -/
def TimeoutContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    t.WordsNear →
    ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true) →
    TcpSpec.due t.now t.applicationDeadline = false →
    ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true) →
    ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true) →
    (TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext) →
    fx.length + (TcpSpec.poll t a.choice).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.timeout W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t a.choice).1 [] (fx ++ (TcpSpec.poll t a.choice).2)

/-! ## The acknowledgment (unit T9) -/

/-- `ack_advance` is `TcpSpec.ackAdvance` (RFC 9293 section 3.10.7.4, RFC
5681 section 3.2, RFC 6675 section 3). -/
def AckAdvanceContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (ack : U64),
    Mid W s a t [] fx → Inside a.choice n t → PayloadExact W.view p.payload →
    t.WordsFit →
    Fresh t → TcpSpec.holdsSequence t.state = true →
    ∃ s', rules.TcpConnection.ack_advance W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val) [] fx

/-- `receive_ack` is `TcpSpec.receiveAck` (RFC 9293 section 3.10.7.4, step
five, RFC 5681 section 3.2). -/
def ReceiveAckContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (ack : U64),
    Mid W s a t [] fx → Inside a.choice n t → n + 2 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    PayloadExact W.view p.payload → Fresh t →
    TcpSpec.holdsSequence t.state = true → t.state ≠ .synSent →
    fx.length + (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_ack W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).1 []
        (fx ++ (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).2)

/-! ## Delivery (unit T10) -/

/-- `receive_window` with `rest` unread is `TcpSpec.receiveWindow` of the
TCB with `rest` ready (RFC 9293 section 3.8.6.2.2). -/
def ReceiveWindowContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (ready : U64) (rest : List UInt8),
    Mid W s a t [] fx → Inside a.choice n t →
    ready.val = rest.length → rest.length ≤ t.ready.length →
    ∃ w, rules.TcpConnection.receive_window W.asRef W.asMut W.clone W.services s ready = ok w ∧
      w.val = TcpSpec.receiveWindow { t with ready := rest }

/-- `deliver` is `TcpSpec.deliver` (RFC 9293 sections 3.8.6.2.2, 3.8.5 and
3.10.3). -/
def DeliverContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    t.WordsFit →
    fx.length + (TcpSpec.deliver t).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.deliver W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.deliver t).1 [] (fx ++ (TcpSpec.deliver t).2)

/-- `hold_window` is `stepCore`'s `.holdWindow` (RFC 9293 section
3.8.6.2.2). -/
def HoldWindowContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (on : Bool),
    Mid W s a t [] [] → Inside a.choice n t →
    ∃ s', rules.TcpConnection.hold_window W.asRef W.asMut W.clone W.services s on =
        ok ((TcpSpec.stepCore t a.choice (.holdWindow on)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t a.choice (.holdWindow on)).1 []
        (TcpSpec.stepCore t a.choice (.holdWindow on)).2.1

/-! ## Received data and the batch (unit T11) -/

/-- `receive_data` is `TcpSpec.receiveData`: the urgent pointer, then text,
then the FIN (RFC 9293 section 3.10.7.4, steps six to eight). -/
def ReceiveDataContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    Clipped W.view p →
    fx.length + (TcpSpec.receiveData t (segment W.view p)).2.1.length ≤ 24 →
    ∃ need s', rules.TcpConnection.receive_data W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveData t (segment W.view p)).2.2 ∧
      Mid W s' a (TcpSpec.receiveData t (segment W.view p)).1 []
        (fx ++ (TcpSpec.receiveData t (segment W.view p)).2.1)

/-- `hold_acks(true)` is `TcpSpec.holdAcks true` (RFC 9293 section
3.10.7.4): bare ACKs coalesce, segments that carry an ACK with more wait
for the end of the batch. The deferred segments after it fit the deferred
slots (the machine's IP room gives it: `Engine.Free`, `Frame.deferFits`). -/
def HoldAcksMoreContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (refresh : Bool),
    Mid W s a t [] fx → Inside a.choice n t →
    (TcpSpec.holdAcks true (t, fx, refresh)).1.deferredSegments.length ≤ DEFER.val →
    ∃ s', rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services s true = ok s' ∧
      Mid W s' a (TcpSpec.holdAcks true (t, fx, refresh)).1 []
        (TcpSpec.holdAcks true (t, fx, refresh)).2.1

/-! ## The SYN (unit T12) -/

/-- `syn_mss` reads the MSS option. -/
def SynMssContract : Prop :=
  ∀ (p : types.Segment B),
    ∃ o, rules.syn_mss p = ok o ∧ o.map (·.val) = (segment W.view p).mss

/-- `syn_scale` reads the Window Scale option. -/
def SynScaleContract : Prop :=
  ∀ (p : types.Segment B),
    ∃ o, rules.syn_scale p = ok o ∧ o.map (·.val) = (segment W.view p).windowScale

/-- `negotiate` is `TcpSpec.negotiate` (RFC 9293 sections 3.2 and 3.7.1,
RFC 7323 section 2.3). -/
def NegotiateContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B),
    Mid W s a t [] fx → Inside a.choice n t →
    ∃ s', rules.TcpConnection.negotiate W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (TcpSpec.negotiate t a.choice (segment W.view p)) [] fx

/-- The TCB after a SYN is taken: the fields the LISTEN and SYN-SENT arms
of `TcpSpec.receiveSegment` set from it, the SYN retained. -/
def synTaken (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) : TcpSpec.Tcb :=
  { (TcpSpec.negotiate t c p) with
    rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
    sndWl1 := p.seq.toNat, retainedSyn := some p }

/-- `take_syn` gives `synTaken`, in the two states that take a SYN. -/
def TakeSynContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B),
    Mid W s a t [] fx → Inside a.choice n t → (t.state = .listen ∨ t.state = .synSent) →
    Clipped W.view p →
    ∃ s', rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (synTaken t a.choice (segment W.view p)) [] fx

/-- `start_syn` is `TcpSpec.startSyn` (RFC 9293 sections 3.10.1 and
3.10.7.2), from the two states that send a first SYN, with an ISS in the
engine's cycle. -/
def StartSynContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (iss : U64)
    (passive : Bool),
    Mid W s a t [] fx → Inside a.choice n t → (t.state = .closed ∨ t.state = .listen) →
    n + 1 ≤ TcpSpec.innerSlack →
    2 ^ 32 ≤ iss.val → iss.val < 2 ^ 33 →
    fx.length + (TcpSpec.startSyn t iss.val passive).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s iss passive = ok s' ∧
      Mid W s' a (TcpSpec.startSyn t iss.val passive).1 []
        (fx ++ (TcpSpec.startSyn t iss.val passive).2)

/-- A SYN in LISTEN: `take_syn` then `start_syn(iss, true)` (RFC 9293
section 3.10.7.2). The TCB between the two need not be `Inside` (a
listener back from SYN-RECEIVED keeps its old right edge until `startSyn`
resets it), so the pair has its own contract. -/
def ListenSynContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (iss : U64),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.state = .listen → Clipped W.view p → (segment W.view p).syn = true →
    2 ^ 32 ≤ iss.val → iss.val < 2 ^ 33 →
    fx.length +
      (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).2.length ≤ 24 →
    ∃ s1 s', rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services s p = ok s1 ∧
      rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s1 iss true = ok s' ∧
      Mid W s' a (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).1 []
        (fx ++ (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).2)

/-- `active_open` is the guarded core of `.activeOpen` with the drawn ISS
(RFC 9293 section 3.10.1). -/
def ActiveOpenContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (broadcast : Bool),
    Mid W s a t [] [] → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    ∃ s', rules.TcpConnection.active_open W.asRef W.asMut W.clone W.services s broadcast =
        ok ((TcpSpec.guardedCore t a.choice (.activeOpen (drawnIss W t) broadcast)).2.2, s') ∧
      Mid W s' a (TcpSpec.guardedCore t a.choice (.activeOpen (drawnIss W t) broadcast)).1 []
        (TcpSpec.guardedCore t a.choice (.activeOpen (drawnIss W t) broadcast)).2.1

/-! ## A segment in a synchronized state (unit T13) -/

/-- `return_to_listen` is `TcpSpec.returnToListen` (RFC 9293 sections
3.10.7.4), from SYN-RECEIVED. -/
def ReturnToListenContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t → t.state = .synReceived →
    ∃ s', rules.TcpConnection.return_to_listen W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.returnToListen t) [] fx

/-- `receive_reset` is `TcpSpec.receiveReset` (RFC 9293 sections 3.5.3 and
3.10.7.4), in the states `receive_synchronized` runs in. -/
def ReceiveResetContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    TcpSpec.holdsSequence t.state = true → t.state ≠ .synSent →
    fx.length + (TcpSpec.receiveReset t).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_reset W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.receiveReset t).1 [] (fx ++ (TcpSpec.receiveReset t).2)

/-- `finish_handshake` is `TcpSpec.finishHandshake` (RFC 6298 rule 5.7, RFC
5681 section 3.1). -/
def FinishHandshakeContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    ∃ s', rules.TcpConnection.finish_handshake W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.finishHandshake t a.choice) [] fx

/-- `syn_awaited` is `TcpSpec.synAwaited` (RFC 9293 section 3.10.7.4). -/
def SynAwaitedContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t →
    ∃ b, rules.TcpConnection.syn_awaited W.asRef W.asMut W.clone W.services s = ok b ∧
      (b = true ↔ TcpSpec.synAwaited t)

/-- `complete_ack` is `TcpSpec.completeAck` (RFC 9293 section 3.10.7.4,
steps five to eight for an acceptable ACK). Four moves: the window update,
the send an ACK
releases, the retained SYN's data, the segment's own data. -/
def CompleteAckContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (ack : U64),
    Mid W s a t [] fx → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    TcpSpec.holdsSequence t.state = true → t.state ≠ .synSent → Clipped W.view p →
    Fresh t →
    fx.length + (TcpSpec.completeAck t a.choice (segment W.view p) ack.val).2.1.length ≤ 24 →
    ∃ s', rules.TcpConnection.complete_ack W.asRef W.asMut W.clone W.services s p ack =
        ok ((TcpSpec.completeAck t a.choice (segment W.view p) ack.val).2.2, s') ∧
      Mid W s' a (TcpSpec.completeAck t a.choice (segment W.view p) ack.val).1 []
        (fx ++ (TcpSpec.completeAck t a.choice (segment W.view p) ack.val).2.1)

/-- `receive_accepted` is `TcpSpec.receiveAccepted` (RFC 9293 section
3.10.7.4, step five). -/
def ReceiveAcceptedContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B),
    Mid W s a t [] fx → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    TcpSpec.holdsSequence t.state = true → t.state ≠ .synSent → Clipped W.view p →
    Fresh t →
    fx.length + (TcpSpec.receiveAccepted t a.choice (segment W.view p)).2.1.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_accepted W.asRef W.asMut W.clone W.services s p =
        ok ((TcpSpec.receiveAccepted t a.choice (segment W.view p)).2.2, s') ∧
      Mid W s' a (TcpSpec.receiveAccepted t a.choice (segment W.view p)).1 []
        (fx ++ (TcpSpec.receiveAccepted t a.choice (segment W.view p)).2.1)

/-- `receive_synchronized` is `TcpSpec.receiveSynchronized` (RFC 9293
section 3.10.7.4), in every state that holds sequence space but SYN-SENT. -/
def ReceiveSynchronizedContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (ce : Bool),
    Mid W s a t [] fx → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    TcpSpec.holdsSequence t.state = true → t.state ≠ .synSent → Clipped W.view p →
    Fresh t →
    fx.length + (TcpSpec.receiveSynchronized t a.choice (segment W.view p) ce).2.1.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_synchronized W.asRef W.asMut W.clone W.services s p ce =
        ok ((TcpSpec.receiveSynchronized t a.choice (segment W.view p) ce).2.2, s') ∧
      Mid W s' a (TcpSpec.receiveSynchronized t a.choice (segment W.view p) ce).1 []
        (fx ++ (TcpSpec.receiveSynchronized t a.choice (segment W.view p) ce).2.1)

/-! ## A segment in any state, and what IP gives (unit T14) -/

/-- `receive_syn_sent` is the SYN-SENT arm of `TcpSpec.receiveSegment` (RFC
9293 section 3.10.7.3). The arm reads neither the ISS nor the CE mark. -/
def ReceiveSynSentContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (iss : Int) (ce : Bool),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    t.state = .synSent → Clipped W.view p → Fresh t →
    fx.length + (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.1.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_syn_sent W.asRef W.asMut W.clone W.services s p =
        ok ((TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.2, s') ∧
      Mid W s' a (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).1 []
        (fx ++ (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.1)

/-- `receive_segment` is `TcpSpec.receiveSegment` with the drawn ISS (RFC
9293 sections 3.10.7.1 to 3.10.7.4). The engine does not choose TIME-WAIT
reuse (`Frame.choice`: the Rust choices have no such field). -/
def ReceiveSegmentContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (ce : Bool),
    Mid W s a t [] fx → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    Clipped W.view p → Fresh t →
    fx.length +
      (TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce).2.1.length ≤ 24 →
    ∃ s', rules.TcpConnection.receive_segment W.asRef W.asMut W.clone W.services s p ce =
        ok ((TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce).2.2, s') ∧
      Mid W s' a (TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce).1 []
        (fx ++ (TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce).2.1)

/-- `segment` is the guarded core of `.segment` with the drawn ISS (RFC
9293 section 3.10.7): the arrival, then the batch's hold or release. -/
def SegmentContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (x : types.Arrival B),
    Mid W s a t [] [] → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    Clipped W.view x.segment → Fresh t →
    (TcpSpec.guardedCore t a.choice
      (.segment (arrival W.view x) (drawnIss W t))).1.deferredSegments.length ≤ DEFER.val →
    ∃ s' fx, rules.TcpConnection.segment W.asRef W.asMut W.clone W.services s x =
        ok ((TcpSpec.guardedCore t a.choice
          (.segment (arrival W.view x) (drawnIss W t))).2.2, s') ∧
      (TcpSpec.guardedCore t a.choice (.segment (arrival W.view x) (drawnIss W t))).2.1 =
        TcpSpec.guardedRelease t a.choice (.segment (arrival W.view x) (drawnIss W t)) ++ fx ∧
      Mid W s' a
        (TcpSpec.guardedCore t a.choice (.segment (arrival W.view x) (drawnIss W t))).1
        (TcpSpec.guardedRelease t a.choice (.segment (arrival W.view x) (drawnIss W t))) fx

/-- `accept` is the guarded core of `.accept` with the drawn ISS (RFC 9293
section 3.10.1: the retained SYN is processed as in LISTEN). -/
def AcceptContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb),
    Mid W s a t [] [] → Inside a.choice n t → n + 4 ≤ TcpSpec.innerSlack →
    Fresh t →
    ∃ s', rules.TcpConnection.accept W.asRef W.asMut W.clone W.services s =
        ok ((TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).2.2, s') ∧
      Mid W s' a (TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).1 []
        (TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).2.1

/-! ## The timers and the path probe (unit T15) -/

/-- `zero_window_probe` is `TcpSpec.zeroWindowProbe` (RFC 9293 section
3.8.6.1), while persisting. -/
def ZeroWindowProbeContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    TcpSpec.persisting t = true →
    fx.length + (TcpSpec.zeroWindowProbe t).2.length ≤ 24 →
    ∃ s', rules.TcpConnection.zero_window_probe W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.zeroWindowProbe t).1 [] (fx ++ (TcpSpec.zeroWindowProbe t).2)

/-- `poll` is `TcpSpec.poll` (RFC 9293 sections 3.8.3 and 3.10.8, RFC 6298
section 5): the ten arms joined. -/
def PollContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb),
    Mid W s a t [] [] → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t a.choice).1 [] (TcpSpec.poll t a.choice).2

/-- `probe_path` is `stepCore`'s `.probePath` (RFC 4821, RFC 8899: a probe
at a candidate MTU). -/
def ProbePathContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (mtu : U64),
    Mid W s a t [] [] → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.WordsNear →
    mtu.val < 2 ^ 32 →
    ∃ s', rules.TcpConnection.probe_path W.asRef W.asMut W.clone W.services s mtu = ok s' ∧
      Mid W s' a (TcpSpec.stepCore t a.choice (.probePath mtu.val)).1 []
        (TcpSpec.stepCore t a.choice (.probePath mtu.val)).2.1

/-! ## The finalizer (unit T2)

One segment of the fold is proved: `finish_segment_spec`
(`Trunk/FinishSegment.lean`, unit T1). Its two premises about the segment
(`short`, `sent`) are facts about the spec effect; the spec service proves
them for every effect of `guardedCore` and every deferred segment. -/

/-- The finalizer, for any event at any clock (`time` is the engine's
clock, or the poll's target). `t0` is the TCB the event starts from, after
`advance`. Every spec fact comes from spec lemmas about `step`: the
machine's invariants before and after (`inv`, `after`, `stamped`), and
`Settled` of the core's TCB. -/
def FinalizeContract : Prop :=
  ∀ (s1 : Eng) (a : TcpSpec.Shell) (P : TcpSpec.SocketPair) (L : UInt64) (time : Nat)
    (ev : TcpSpec.Event) (fx : List TcpSpec.Effect) (b : rules.Before) (base : Int)
    (text : List UInt8),
    TcpSpec.Mid P L a.choice a.engine →
    TcpSpec.After
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev)) →
    TcpSpec.EStamp (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev)) →
    a.choice.reopenTimeWait = false →
    BeforeRel base text b (TcpSpec.advance a.engine.tcb time) →
    (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).2.1 =
      TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev ++ fx →
    Mid W s1 a (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).1
      (TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev) fx →
    Settled
      (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).1 →
    ∃ s', rules.TcpConnection.finalize W.asRef W.asMut W.clone W.services s1 b
        (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).2.2 = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev) }

end

end TcpEngineRefines
