import TcpProtoSpec.Core.OfferedWindow
import TcpProtoSpec.Core.RecvOk

namespace TcpProtoSpec

/- RFC 9293 §3.10.7.2, verbatim:

  -  Set RCV.NXT to SEG.SEQ+1, IRS is set to SEG.SEQ, and any other
     control or text should be queued for processing later.  ISS
     should be selected and a SYN segment sent of the form:

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  If SND.UNA > ISS (our SYN has been ACKed), change the
     connection state to ESTABLISHED, form an ACK segment

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

  -  and send it.  Data or controls that were queued for
     transmission MAY be included.  Some TCP implementations
     suppress sending this segment when the received segment
     contains data that will anyways generate an acknowledgment in
     the later processing steps, saving this extra acknowledgment of
     the SYN from being sent.  If there are other controls or text
     in the segment, then continue processing at the sixth step
     under Section 3.10.7.4 where the URG bit is checked; otherwise,
     return.

  -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/- RFC 9293 §3.8.6.1, verbatim:

  When the receiving TCP peer has a zero window and a segment arrives,
  it must still send an acknowledgment showing its next expected
  sequence number and current window (zero).
-/

/-- The reply to `x`, a segment without text taken under the zero-window
allowance, was withheld by the pacing (`ActionOk`). Two endpoints with full
windows whose probes were refused otherwise answer each other's ACKs without
end. -/
def Rx.replyWithheld (x : Rx) : Bool := zeroWindowEmptyAck x && x.d.throttled

/-- The reply an arriving segment owes, if any: the ACK or reset its action
names, on processing a SYN the <SYN,ACK> (§3.10.7.2, §3.10.7.3 "enter
SYN-RECEIVED, form a SYN,ACK segment ... and send it") or, when it
acknowledges this side's SYN, the ACK of §3.10.7.3 ("form an ACK segment
<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send it"), which "Some TCP
implementations suppress ... when the received segment contains data that
will anyways generate an acknowledgment", so it is owed only for a segment
with neither data nor FIN; and on processing an outside-window zero-window
segment in a synchronized state, the mandatory ACK of §3.8.6.1, unless it is
paced (`Rx.replyWithheld`). -/
def demandedReply (a : Agreed) (p : List Event) (x : Rx) : Option Reply :=
  match x.d.action with
  | .replyAck => if passiveSynRetry a p x then some .synAck else some (.ack x.d.rcvNxt)
  | .replyRst | .rstClose => some (.rst x.seg)
  | .process =>
    match phase a p with
    | .start => some .synAck
    | .synSent =>
      if x.seg.header.flags.ack then
        if x.seg.data.isEmpty && !x.seg.header.flags.fin then some .ackData else none
      else some .synAck
    | .synReceived | .synchronized =>
      if x.d.verdict == .outsideWindow && !x.replyWithheld then some (.ack x.d.rcvNxt) else none
  | _ => none

theorem demandedReply_ordinary {a p x} (action : x.d.action = .replyAck)
    (ordinary : passiveSynRetry a p x = false) :
    demandedReply a p x = some (.ack x.d.rcvNxt) := by
  simp [demandedReply, action, ordinary]

theorem demandedReply_retry {a p x} (action : x.d.action = .replyAck)
    (retry : passiveSynRetry a p x = true) :
    demandedReply a p x = some .synAck := by
  simp [demandedReply, action, retry]

/- RFC 9293 §3.10.7.4, verbatim:

  o  In general, the processing of received segments MUST be
     implemented to aggregate ACK segments whenever possible
     (MUST-58).  For example, if the TCP endpoint is processing a
     series of queued segments, it MUST process them all before
     sending any ACK segments (MUST-59).
-/

/- RFC 9293 §3.10.7.4, verbatim:

         o  For implementations that do not follow RFC 5961, the
            original behavior described in RFC 793 follows in this
            paragraph.  If the SYN is in the window it is an error: send
            a reset, any outstanding RECEIVEs and SEND should receive
            "reset" responses, all segment queues should be flushed, the
            user should also receive an unsolicited general "connection
            reset" signal, enter the CLOSED state, delete the TCB, and
            return.
-/

/- RFC 9293 §3.10.7.4 (Second, check the RST bit), verbatim:

   o  If the RST bit is set, then any outstanding RECEIVEs and
      SEND should receive "reset" responses.  All segment queues
      should be flushed.  Users should also receive an unsolicited
      general "connection reset" signal.  Enter the CLOSED state,
      delete the TCB, and return.
-/

/-- Remove the first queued `.rst orig` reply in `o` that segment `s` answers
under `RstFormOk` (RFC 9293 §3.10.7.4 fifth check), preserving the order of all
remaining owed replies. -/
def removeAnsweredRst (s : Segment) : List Reply → Option (List Reply)
  | [] => none
  | .rst orig :: rest =>
    if RstFormOk orig s then some rest
    else (removeAnsweredRst s rest).map (.rst orig :: ·)
  | r :: rest => (removeAnsweredRst s rest).map (r :: ·)

/-- The arrival `x`, processed after the log `p`, takes the connection out
of SYN-RECEIVED into ESTABLISHED: the log is in SYN-RECEIVED and is
established once `x` is on it, so `x` acknowledged our SYN (§3.10.7.4 fifth
check). -/
def entersEstablished (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  phase a p == .synReceived && established a (p ++ [.received x])

/-- An owed reply once our SYN is acknowledged: a <SYN,ACK> still owed is
owed as the ACK of the peer's SYN, `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`
(§3.10.7.3), with RCV.NXT as `n`; every other reply is unchanged. -/
def Reply.settled (n : UInt32) : Reply → Reply
  | .synAck => .ack n
  | r => r

/-- Settle handshake replies on establishment, preserving the order of all other replies. -/
def settleOwed (a : Agreed) (p : List Event) (x : Rx) (o : List Reply) : List Reply :=
  if entersEstablished a p x then
    if (ourSyns p).any (·.isSynAck) then o.filter (· != .synAck)
    else o.map (Reply.settled x.d.rcvNxt)
  else o

theorem map_settled_of_no_synAck (n : UInt32) :
    ∀ o : List Reply, Reply.synAck ∉ o → o.map (Reply.settled n) = o
  | [], _ => rfl
  | r :: rest, h => by
    have h1 : r ≠ .synAck := by rintro rfl; exact h (by simp)
    have h2 : Reply.synAck ∉ rest := fun m => h (by simp [m])
    rw [List.map_cons, map_settled_of_no_synAck n rest h2]
    cases r with
    | synAck => exact absurd rfl h1
    | ack _ | ackData | rst _ => rfl

/-- Outside SYN-RECEIVED nothing is settled. -/
theorem settleOwed_of_phase {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : phase a p ≠ .synReceived) : settleOwed a p x o = o := by
  have hne : (phase a p == .synReceived) = false := by
    cases hp : phase a p <;> simp_all
  simp [settleOwed, entersEstablished, hne]

/-- Before the peer's SYN is processed nothing is settled. -/
theorem settleOwed_of_peerSyn_none {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : peerSyn p = none) : settleOwed a p x o = o := by
  apply settleOwed_of_phase
  unfold phase established
  rw [h]
  simp only [Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem settleOwed_of_not_enters {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (h : entersEstablished a p x = false) : settleOwed a p x o = o := by
  simp [settleOwed, h]

private theorem sndState_snoc_settle (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  have aux : ∀ acc l, withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]
  simp [sndState, withPrefix, aux]

/-- Only a processed arrival settles: our SYN's acknowledgment latch moves
only on a processed ACK. -/
theorem settleOwed_of_not_process {a : Agreed} {p : List Event} {x : Rx} (o : List Reply)
    (h : x.d.action ≠ .process) : settleOwed a p x o = o := by
  unfold settleOwed entersEstablished
  cases hph : (phase a p == .synReceived)
  · rfl
  · simp only [beq_iff_eq] at hph
    have key : established a p = false ∧ (peerSyn p).isSome = true := by
      unfold phase at hph
      cases h1 : established a p
      · cases h2 : (peerSyn p).isSome
        · simp only [h1, h2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hph
          split at hph <;> cases hph
        · exact ⟨rfl, rfl⟩
      · simp only [h1, Bool.true_or, ↓reduceIte] at hph
        cases hph
    have hsa : (sndState a p).synAcked = false := by
      have := key.1
      unfold established at this
      rw [key.2, Bool.true_and] at this
      exact this
    have hb : (x.d.action == .process) = false := by simpa using h
    have hsame : (sndState a (p ++ [.received x])).synAcked = (sndState a p).synAcked := by
      rw [sndState_snoc_settle]
      simp only [sndStep, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hest : established a (p ++ [.received x]) = false := by
      unfold established
      rw [hsame, hsa, Bool.and_false]
    simp [hest]

/-- Before our first SYN no arrival settles an owed reply: our SYN cannot be
acknowledged yet. -/
theorem settleOwed_of_ourSyns_nil {a : Agreed} {p : List Event} (x : Rx) (o : List Reply)
    (h : ourSyns p = []) : settleOwed a p x o = o := by
  apply settleOwed_of_not_enters
  have hrx : ourSyns (p ++ [.received x]) = ourSyns p := by
    unfold ourSyns txs
    rw [List.filterMap_append]
    simp [Event.tx?]
  have hsa := sndState_synAcked_false_of_ourSyns_nil a (p ++ [.received x]) (by rw [hrx]; exact h)
  simp [entersEstablished, established, hsa]

/-- With no <SYN,ACK> owed, nothing is settled. -/
theorem settleOwed_of_no_synAck (a : Agreed) (p : List Event) (x : Rx) {o : List Reply}
    (h : Reply.synAck ∉ o) : settleOwed a p x o = o := by
  unfold settleOwed
  split
  · split
    · exact List.filter_eq_self.mpr (fun q member => by
        apply bne_iff_ne.mpr
        exact fun same => h (same ▸ member))
    · exact map_settled_of_no_synAck _ o h
  · rfl

/-- What settling leaves owed: each reply was owed before, or is the ACK an
owed <SYN,ACK> became. -/
theorem mem_settleOwed {a : Agreed} {p : List Event} {x : Rx} {l : List Reply} {q : Reply}
    (h : q ∈ settleOwed a p x l) : q ∈ l ∨ (q = .ack x.d.rcvNxt ∧ Reply.synAck ∈ l) := by
  unfold settleOwed at h
  split at h
  · split at h
    · exact .inl (List.mem_filter.mp h).1
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 h
      cases q0 with
      | synAck => exact .inr ⟨rfl, hq0⟩
      | ack _ | ackData | rst _ => exact .inl hq0
  · exact .inl h

theorem mem_settleOwed_rst {a : Agreed} {p : List Event} {x : Rx} {l : List Reply} {o : Segment}
    (h : Reply.rst o ∈ settleOwed a p x l) : Reply.rst o ∈ l := by
  rcases mem_settleOwed h with h | ⟨h, _⟩
  · exact h
  · cases h

@[simp] theorem settleOwed_nil (a : Agreed) (p : List Event) (x : Rx) : settleOwed a p x [] = [] :=
  settleOwed_of_no_synAck a p x (by simp)

/-- A segment answering the first reply can also answer a later one.
An ordinary ACK continues to aggregate the queued ACKs. A SYN-ACK answering
an owed SYN-ACK also covers ordinary ACKs through its acknowledgment
number. The ACK completing an active open keeps its own sequence rule. -/
def Reply.coalesces (head : Reply) (s : Segment) (queued : Reply) : Bool :=
  match head with
  | .ack _ =>
    queued.isAck || (queued == .synAck && s.isSynAck && !s.header.flags.rst && !s.header.flags.fin)
  | .ackData => queued.isAck
  | .synAck =>
    match queued with
    | .ack n =>
      s.header.flags.syn && s.header.flags.ack && !s.header.flags.rst &&
        !s.header.flags.fin && le32 n s.header.ack
    | _ => false
  | .rst _ => false

/-- Repeated requests share the outstanding SYN,ACK, keeping older replies first. -/
def queueDemand (pending : List Reply) (r : Reply) (isRepeat : Bool) : List Reply :=
  if isRepeat && r == .synAck && pending.contains r then pending else pending ++ [r]

theorem queueDemand_repeated {pending : List Reply} {r : Reply} {isRepeat : Bool}
    (shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending) :
    queueDemand pending r isRepeat = pending := by
  obtain ⟨rfl, rfl, member⟩ := shared
  simp [queueDemand, member]

theorem queueDemand_ordinary {pending : List Reply} {r : Reply} {isRepeat : Bool}
    (fresh : ¬ (isRepeat = true ∧ r = .synAck ∧ r ∈ pending)) :
    queueDemand pending r isRepeat = pending ++ [r] := by
  simp only [queueDemand, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    and_assoc, ite_eq_right fresh]

@[simp] theorem mem_queueDemand {pending : List Reply} {r q : Reply} {isRepeat : Bool} :
    q ∈ queueDemand pending r isRepeat ↔ q ∈ pending ∨ q = r := by
  by_cases shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending
  · rw [queueDemand_repeated shared]
    obtain ⟨_, _, member⟩ := shared
    exact ⟨Or.inl, fun h => h.elim id (fun same => same.symm ▸ member)⟩
  · simp [queueDemand_ordinary shared]

theorem queueDemand_append (pending : List Reply) (r : Reply) (isRepeat : Bool) :
    ∃ extra, queueDemand pending r isRepeat = pending ++ extra := by
  by_cases shared : isRepeat = true ∧ r = .synAck ∧ r ∈ pending
  · exact ⟨[], by rw [queueDemand_repeated shared, List.append_nil]⟩
  · exact ⟨[r], queueDemand_ordinary shared⟩

/-- A segment that only acknowledges: ACK set, no SYN, FIN or RST and no
data. A keep-alive is a probe at SND.NXT-1 (§3.8.4), not an acknowledgment
of an arrival. -/
def bareAck (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  s.header.flags.ack && !s.header.flags.syn && !s.header.flags.fin && !s.header.flags.rst &&
  s.data.isEmpty && !keepAliveForm (sndState a p) s

/-- A standalone acknowledgment at SND.MAX and RCV.NXT can answer its own
request while the retransmission of a previously sent SYN,ACK is held. The
endpoint checks the configured threshold against its timer history. -/
def retryAckForm (a : Agreed) (p : List Event) (s : Segment) : List Reply → Bool
  | .synAck :: rest =>
    bareAck a p s && (ourSyns p).any (·.isSynAck) && s.header.seq == (sndState a p).nxt &&
      (receiveState a p).any (fun q => s.header.ack == q.next) && rest.contains (.ack s.header.ack)
  | _ => false

/-- One entry's effect on the owed replies. A sent RST matching any owed
`.rst orig` via `RstFormOk` answers and removes that `.rst orig` while keeping
the order of remaining owed replies; otherwise a sent segment discharges the
first one, and an ACK also discharges every other owed ACK, since one ACK
answers them all (MUST-58, MUST-59: "it MUST process them all before sending
any ACK segments"). The bare ACK sent while a <SYN,ACK> retransmission is held
(`retryAckForm`) is at RCV.NXT, so it too discharges every owed ACK and
leaves the <SYN,ACK> owed. The reset of `rstClose` flushes the replies owed before
it: §3.10.7.4 "send a reset, ... all segment queues should be flushed, ...
enter the CLOSED state", so that reset is the one reply still owed. Likewise,
a received segment that ends the incarnation (`.reset`, `.toListen`, `.reopen`)
flushes all queued replies (§3.10.7.4: "All segment queues should be flushed",
"Enter the CLOSED state, delete the TCB, and return"), just as `.closed` does.
A processed arrival that enters ESTABLISHED from SYN-RECEIVED turns an owed
<SYN,ACK> into the ACK of the peer's SYN (`settleOwed`, §3.10.7.4 fifth
check). -/
def owedStep (a : Agreed) (o : List Reply) (pe : List Event × Event) : List Reply :=
  match pe.2 with
  | .received x =>
    if x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen then []
    else
      match demandedReply a pe.1 x with
      | some r =>
        if x.d.action == .rstClose then [r]
        else queueDemand (settleOwed a pe.1 x o) r (x.d.action == .replyAck)
      | none => settleOwed a pe.1 x o
  | .sent x =>
    if x.seg.header.flags.rst then
      match removeAnsweredRst x.seg o with
      | some o' => o'
      | none =>
        match o with
        | [] => []
        | r :: rest => if r.isAck then rest.filter (fun q => !q.isAck) else rest
    else
      match o with
      | [] => []
      | r :: rest =>
        if retryAckForm a pe.1 x.seg (r :: rest) then
          (r :: rest).filter (fun q => !q.isAck)
        else rest.filter (fun q => !(r.coalesces x.seg q))
  | .closed _ _ => []
  | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _
  | .closeRequested _ => o

theorem Replies.owedStep_received_mem {a pre rx} {old : List Reply} {q : Reply}
    (member : q ∈ owedStep a old (pre, .received rx)) :
    q ∈ settleOwed a pre rx old ∨ demandedReply a pre rx = some q := by
  unfold owedStep at member
  dsimp only at member
  split at member
  · cases member
  · cases demand : demandedReply a pre rx with
    | none => rw [demand] at member; exact .inl member
    | some reply =>
      rw [demand] at member
      change q ∈ (if rx.d.action == .rstClose then [reply] else queueDemand _ reply _) at member
      split at member
      · exact .inr (congrArg some (List.mem_singleton.mp member).symm)
      · rcases mem_queueDemand.mp member with kept | rfl
        · exact .inl kept
        · exact .inr rfl

/-- The replies owed after the log, oldest first. -/
def owedReplies (a : Agreed) (tr : List Event) : List Reply :=
  (withPrefix tr).foldl (owedStep a) []

/- RFC 9293 §3.10.7.4, verbatim:

  o  If an incoming segment is not acceptable, an acknowledgment
     should be sent in reply (unless the RST bit is set, if so
     drop the segment and return):

     <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/- RFC 9293 §3.8.5, verbatim:

   The method employs an urgent field that is carried in all segments
   transmitted.  The URG control flag indicates that the urgent field is
   meaningful and must be added to the segment sequence number to yield
   the urgent pointer.  The absence of this flag indicates that there is
   no urgent data outstanding.
-/

/- RFC 1122 §4.2.3.2, verbatim:

   A host that is receiving a stream of TCP data segments can
   increase efficiency in both the Internet and the hosts by
   sending fewer than one ACK (acknowledgment) segment per data
   segment received; this is known as a "delayed ACK" [TCP:5].
-/

/- RFC 9293 §3.8.6.3, verbatim:

   A TCP endpoint SHOULD implement a delayed ACK (SHLD-18), but an ACK
   should not be excessively delayed; in particular, the delay MUST be
   less than 0.5 seconds (MUST-40).  An ACK SHOULD be generated for at
   least every second full-sized segment or 2*RMSS bytes of new data
   (where RMSS is the MSS specified by the TCP endpoint receiving the
   segments to be acknowledged, or the default value if not specified)
   (SHLD-19).
-/

/-- A sent segment is the reply `r` after the log `p`, with every field the
RFC fixes. For `.ack`, any segment carrying `ACK` with `ack >= rcvNxt`
(`RcvNxtOk`) and `RST` clear delivers the owed acknowledgment. This
includes piggybacked acknowledgments, retransmissions, and keep-alive
probes (RFC 1122 §4.2.3.2, RFC 9293 §3.8.6.3). While our SYN is
unacknowledged (SYN-RECEIVED, or FIN-WAIT-1 entered by a CLOSE in
SYN-RECEIVED), a retransmitted SYN-ACK at ISS with no FIN and no text also
delivers it (RFC 9293 §3.10.4, §3.8.1, §3.10.7.4). -/
def ReplyOk (a : Agreed) (p : List Event) (s : Segment) : Reply → Prop
  | .ack rcvNxt =>
    s.header.flags.ack = true ∧
    (s.header.flags.syn = false ∨
      ((sndState a p).synAcked = false ∧ (sndState a p).iss = some s.header.seq ∧
        s.header.flags.fin = false ∧ s.data = [])) ∧
    s.header.flags.rst = false ∧ le32 rcvNxt s.header.ack = true ∧ RcvNxtOk a p s.header.ack ∧
    ((sndState a p).iss = none → s.header.flags.fin = false ∧ s.data = [])
  | .ackData =>
    s.header.flags.ack = true ∧ s.header.flags.syn = false ∧ s.header.flags.rst = false ∧
    s.header.seq = (sndState a p).nxt ∧ RcvNxtOk a p s.header.ack
  | .synAck =>
    s.header.flags.syn = true ∧ s.header.flags.ack = true ∧ s.header.flags.rst = false ∧
    s.header.flags.fin = false
  | .rst o => RstFormOk o s

/-- The last segment sent or received. -/
def lastRxTx (tr : List Event) : Option Event :=
  (tr.filter fun e => match e with
    | .sent _ | .received _ => true
    | _ => false).getLast?

/-- The last segment received owes the reset of `rstClose`, not yet sent. -/
def awaitingRstClose (tr : List Event) : Bool :=
  match lastRxTx tr with
  | some (.received r) => r.d.action == .rstClose
  | _ => false

/-- The connection is over: deleted (`Event.closed`), reset by the peer,
returned to LISTEN, reopened as a new connection, or closed after the reset
of `rstClose` went out. -/
def ended (tr : List Event) : Bool :=
  (withPrefix tr).any fun pe =>
    match pe.2 with
    | .closed _ _ => true
    | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
    | .sent _ => awaitingRstClose pe.1
    | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _
    | .closeRequested _ => false

/- RFC 7323 §5.3, verbatim:

  R1)  If there is a Timestamps option in the arriving segment,
       SEG.TSval < TS.Recent, TS.Recent is valid (see later
       discussion), and if the RST bit is not set, then treat the
       arriving segment as not acceptable:

          Send an acknowledgment in reply as specified in Section 3.9
          of [RFC0793], page 69, and drop the segment.

          Note: it is necessary to send an <ACK> segment in order to
          retain TCP's mechanisms for detecting and recovering from
          half-open connections.  For an example, see Figure 10 of
          [RFC0793].

  R2)  If the segment is outside the window, reject it (normal TCP
       processing).

  R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
-/

/- RFC 3168 §6.1.3, verbatim:

  6.1.3.  The TCP Receiver

     When TCP receives a CE data packet at the destination end-system, the
     TCP data receiver sets the ECN-Echo flag in the TCP header of the
     subsequent ACK packet.  If there is any ACK withholding implemented,
     as in current "delayed-ACK" TCP implementations where the TCP
     receiver can send an ACK for two arriving data packets, then the
     ECN-Echo flag in the ACK packet will be set to '1' if the CE
     codepoint is set in any of the data packets being acknowledged.  That
     is, if any of the received data packets are CE packets, then the
     returning ACK has the ECN-Echo flag set.

     To provide robustness against the possibility of a dropped ACK packet
     carrying an ECN-Echo flag, the TCP receiver sets the ECN-Echo flag in
     a series of ACK packets sent subsequently.  The TCP receiver uses the
     CWR flag received from the TCP sender to determine when to stop
     setting the ECN-Echo flag.

     After a TCP receiver sends an ACK packet with the ECN-Echo bit set,
     that TCP receiver continues to set the ECN-Echo flag in all the ACK
     packets it sends (whether they acknowledge CE data packets or non-CE

     data packets) until it receives a CWR packet (a packet with the CWR
     flag set).  After the receipt of the CWR packet, acknowledgments for
     subsequent non-CE data packets do not have the ECN-Echo flag set. If
     another CE packet is received by the data receiver, the receiver
     would once again send ACK packets with the ECN-Echo flag set.  While
     the receipt of a CWR packet does not guarantee that the data sender
     received the ECN-Echo message, this does suggest that the data sender
     reduced its congestion window at some point *after* it sent the data
     packet for which the CE codepoint was set.

     We have already specified that a TCP sender is not required to reduce
     its congestion window more than once per window of data.  Some care
     is required if the TCP sender is to avoid unnecessary reductions of
     the congestion window when a window of data includes both dropped
     packets and (marked) CE packets.  This is illustrated in [Floyd98].
-/

/- RFC 5961 §3.2, verbatim:

      After sending the challenge ACK, TCP MUST drop the unacceptable
      segment and stop processing the incoming packet further.  Further
      segments destined to this connection will be processed as normal.
-/

/-- The "in window" verdict under `cfg`'s acceptability switches
(`acceptWindowOverlap`, `acceptRightEdgeEmpty`). When both switches are off,
this is `InWindowOk`. -/
abbrev InWindowOkWith (cfg : LocalConfig) (rw : RcvWindow) (s : Segment)
    (inWindow : Bool) : Prop :=
  InWindowOkFlags cfg.acceptWindowOverlap cfg.acceptRightEdgeEmpty rw s inWindow

/- RFC 7323 §2.3, verbatim:

  Since the max window is 2^S (where S is the scaling shift count)
  times at most 2^16 - 1 (the maximum unscaled window), the maximum
  window is guaranteed to be < 2^30 if S <= 14.
-/

/-- The decision on an arriving segment `x` after the log `p` is allowed.

* The octets decode as the segment (`Received`).
* The TSval used: for a handshake SYN, one of its TSvals or none if it has
  none (Appendix D, RFC 7323 §4.3); otherwise `PawsTsInput` with Snd.TS.OK.
* The verdict follows `rxEffect`, or is the silent drop of a segment
  missing its TSopt (RFC 7323 §3.2); invalidation meets `InvalidateOk`.
* An RST echo is selected from its TSopts for the optional stricter
  acceptance policy (§5.2); its TSval never controls that policy or PAWS.
* The action meets `ActionOk`; an RTT sample meets `RttmOk`. A SYN the
  address rules silence is dropped with no reply instead (§3.9.2.3,
  MUST-57, MUST-63, `discardsSyn`): a SYN IP reports as addressed to a
  broadcast or multicast address or from a source invalid as a source
  (`Arrival`), or on a connection whose local address TCP recognizes as a
  multicast or limited broadcast address (`Network.localGroup`).
* In SYN-RECEIVED and the synchronized states: the window verdict meets
  `InWindowOk` against RCV.NXT, RCV.WND and every <ACK> this side sent
  (RFC 7323 §2.4 rule 1, RFC 9293 Table 6); RCV.NXT is one the log allows
  (`RcvNxtOk`); RCV.WND is one we offered, or while only our <SYN>s have
  gone at most RCV.BUFF and the max window of any scale (`RcvWndOffered`, RFC 7323 §2.3),
  or with no scale agreed what is left of that (`RcvWndUnscaled`).
  Before them a segment is in window exactly when it is a SYN.
* ECN (RFC 3168 §6.1.1, §6.1.3, §6.1.5; RFC 5961 §§3.2, 4.2, 5.2): a CE mark
  can be honored only if present on a non-RST segment; on an accepted and
  processed (`action = .process`) data segment it MUST be honored when
  `ecnRequired`; rejected/dropped segments stop processing and do not force CE
  honoring; out-of-window segments may be ignored ("SHOULD ignore the CE
  codepoint on out-of-window packets", RFC 3168 §6.1.5). -/
def RecvOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let sy := synced a p
  Received net x.bytes (.accept x.seg) ∧
  (if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
   else x.d.rstEcho = none) ∧
  (if isHandshakeSyn p x then OptionChoice (x.seg.tsValues.map (·.1)) x.d.tsVal
   else PawsTsInput (tsOkNow a p) x.seg x.d.tsVal) ∧
  (x.d.verdict = (rxEffect a (tsState a p) p x).1 ∨
    (x.d.verdict = .dropMissingTs ∧ missingTs a p x = true)) ∧
  InvalidateOk a p x ∧ ReceiveQueueOk a p x ∧
  RttmOk net cfg a p x ∧
  (if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
    x.d.action = .dropSilent
   else ActionOk net cfg a p x) ∧
  (x.d.ceHonored = true → x.ce = true ∧ sy = true ∧ x.seg.header.flags.rst = false) ∧
  (sy = false → x.d.inWindow = x.seg.isSyn) ∧
  (sy = true →
    InWindowOkWith cfg { rcvNxt := x.d.rcvNxt, rcvWnd := x.d.rcvWnd, sentAcks := sentAcks a p }
      x.seg x.d.inWindow ∧
    RcvNxtOk a p x.d.rcvNxt ∧
    (RcvWndOffered (min cfg.rcvBuff (65535 * 2 ^ 14)) a p x.d.rcvNxt x.d.rcvWnd ∨
      RcvWndUnscaled (min cfg.rcvBuff (65535 * 2 ^ 14)) a p x.d.rcvWnd) ∧
    (x.ce = true → x.d.verdict = .accept → x.d.action = .process → x.seg.data ≠ [] →
      ecnRequired p = true → x.d.ceHonored = true))

theorem RecvOk.action {net cfg a p x} (recv : RecvOk net cfg a p x) :
    if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
      x.d.action = .dropSilent else ActionOk net cfg a p x := by
  repeat first | exact recv.1 | replace recv := recv.2

theorem RecvOk.rcvNxt {net cfg a p x} (recv : RecvOk net cfg a p x) (sync : synced a p = true) :
    RcvNxtOk a p x.d.rcvNxt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, window⟩ := recv
  exact (window sync).2.1


end TcpProtoSpec
