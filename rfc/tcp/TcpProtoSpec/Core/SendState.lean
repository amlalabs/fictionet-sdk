import TcpProtoSpec.Core.Config

namespace TcpProtoSpec

/-! ## Values computed from the log -/

/- RFC 7323 §2.4, verbatim:

  1)  The receiver MUST honor, as in window, any segment that would
      have been in window for any <ACK> sent by the receiver.
-/

/-- Unconsumed (ACK field, window in octets) of <ACK>s this side sent: the window
field shifted by the Rcv.Wind.Shift in force, unscaled in a SYN segment
(RFC 7323 §2.2, §2.3). Consumed positions are retired before sequence wrap
(RFC 9293 §3.10.7.4). An <RST> is not an <ACK> here. -/
def sentAcks (a : Agreed) (tr : List Event) : List (UInt32 × Nat) :=
  (withPrefix tr).foldl (fun windows pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.ack && !t.seg.header.flags.rst then
        windows.filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
          if t.seg.isSyn then t.seg.header.window.toNat
          else t.seg.header.window.toNat * 2 ^ rcvShiftNow a pe.1)]
      else windows
    | .received r =>
      if (peerSyn pe.1).isSome then windows.filterMap (remainingWindow r.d.rcvNxt)
      else windows
    | _ => windows) []

/- RFC 7323 §4.3, verbatim:

  (1)  The connection state is augmented with two 32-bit slots:

       TS.Recent holds a timestamp to be echoed in TSecr whenever a
       segment is sent, and Last.ACK.sent holds the ACK field from the
       last segment sent.  Last.ACK.sent will equal RCV.NXT except when
       <ACK>s have been delayed.

  (2)  If:

           SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent

       then SEG.TSval is copied to TS.Recent; otherwise, it is ignored.

  (3)  When a TSopt is sent, its TSecr field is set to the current
       TS.Recent value.
-/

/-- Last.ACK.sent is the ACK field from the last connection acknowledgment.
A reset reply acknowledges the segment it answers in that segment's sequence
space. -/
def lastAckSentIn (tr : List Event) : Option UInt32 :=
  ((txs tr).filter fun t => t.seg.header.flags.ack && !t.seg.header.flags.rst).getLast?.map
    (·.seg.header.ack)

/-- The RCV.NXT last announced: the ACK field of the last non-<RST> segment
sent with ACK (an <RST> reply's ACK field is SEG.SEQ+SEG.LEN of the segment
it answers, `RstFormOk`, not RCV.NXT). -/
def lastRcvNxtSent (tr : List Event) : Option UInt32 :=
  ((txs tr).filter fun t => t.seg.header.flags.ack && !t.seg.header.flags.rst).getLast?.map
    (·.seg.header.ack)

/- RFC 9293 §3.10.7.4, verbatim:

  +  If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
     SEG.ACK.  Any segments on the retransmission queue that
     are thereby entirely acknowledged are removed.  Users
     should receive positive acknowledgments for buffers that
     have been SENT and fully acknowledged (i.e., SEND buffer
     should be returned with "ok" response).  If the ACK is a
     duplicate (SEG.ACK =< SND.UNA), it can be ignored.  If
     the ACK acks something not yet sent (SEG.ACK > SND.NXT),
     then send an ACK, drop the segment, and return.

  +  If SND.UNA =< SEG.ACK =< SND.NXT, the send window should
     be updated.  If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ
     and SND.WL2 =< SEG.ACK)), set SND.WND <- SEG.WND, set
     SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK.
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  If the SYN bit is on and the security/compartment is
     acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
     SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
     is an ACK), and any segments on the retransmission queue that
     are thereby acknowledged should be removed.
-/

/- RFC 9293 §3.10.7.3, verbatim:

  -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

        <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

  -  and send it.  Set the variables:

        SND.WND <- SEG.WND

        SND.WL1 <- SEG.SEQ

        SND.WL2 <- SEG.ACK
-/

/-- SND.WL2 before the first window update, with the peer's SYN `ps` taken and
our ISS `iss` chosen: ISS on a passive open (RFC 9293 leaves it unset there;
Linux tcp_create_openreq_child sets it to ISS), and the SYN's SEG.ACK when the
peer's SYN arrived in SYN-SENT (§3.10.7.3: "SND.WL2 <- SEG.ACK"). -/
def initialWl2 (ps : Rx) (iss : UInt32) : UInt32 :=
  if ps.d.activeOpen then ps.seg.header.ack else iss

/-- The window update test before any window is set (the peer's SYN `ps`
taken, our ISS `iss` chosen): it reads SND.WL1 = IRS (§3.10.7.3 "SND.WL1 <-
SEG.SEQ"; Linux tcp_create_openreq_child sets snd_wl1 to the peer's ISN) and
SND.WL2 = `initialWl2`; otherwise every segment is newer. -/
def initialNewer (ps : Option Rx) (iss : Option UInt32) (seq ack : UInt32) : Bool :=
  match ps, iss with
  | some ps, some i =>
    lt32 ps.seg.header.seq seq || (ps.seg.header.seq == seq && le32 (initialWl2 ps i) ack)
  | _, _ => true

/-- One log entry's effect on the send variables.

* A sent segment other than an <RST>: the first SYN fixes ISS, with
  SND.UNA = ISS and SND.NXT just past it (§3.10.7.2, §3.10.7.3, §3.10.4);
  after that SND.NXT is just past the furthest sequence number sent. When
  that SYN answers a processed peer <SYN> (passive open, §3.10.7.2), the
  SYN's window (unscaled, RFC 7323 §2.2) counts toward MAX.SND.WND; before
  ISS is fixed a received segment changes nothing.
* A processed segment with ACK (§3.10.7.3 fourth check, §3.10.7.4 fifth
  check): "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK";
  the window is taken when SND.UNA =< SEG.ACK =< SND.NXT and, once a window
  is set, "SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)"
  (RFC 9293 §3.10.7.4 fifth check); before a window is set (a peer <SYN>
  taken), the same test reads SND.WL1 = IRS and SND.WL2 = `initialWl2` (ISS on
  a passive open, the SYN's SEG.ACK when it arrived in SYN-SENT before our SYN
  was sent), scaled by Snd.Wind.Shift (RFC 7323 §2.3; unscaled on SYN/SYN,ACK, §2.2).
* Simultaneous open (§3.10.7.3 fourth check): a processed initial <SYN>
  without ACK in SYN-SENT sets SND.WND <- SEG.WND (unscaled, RFC 7323 §2.2),
  SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK.
* MAX.SND.WND is "the largest window that the local sender has ever received
  from its peer (subject to window scaling)" (RFC 9293 §3.10.7.4 fifth check). -/
def sndStep (a : Agreed) (st : SndState) (pe : List Event × Event) : SndState :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst || keepAliveForm st t.seg then st
    else
      let e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
      match st.iss with
      | none =>
        if t.seg.isSyn then
          { st with iss := some t.seg.header.seq, nxt := e, una := t.seg.header.seq,
                    maxWnd := max st.maxWnd ((peerSyn pe.1).elim 0 fun r => peerWindow r.seg 0) }
        else st
      | some _ => { st with nxt := if lt32 st.nxt e then e else st.nxt }
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      let advances := lt32 st.una ak && le32 ak st.nxt
      let w := peerWindow r.seg (sndShiftNow a pe.1)
      let newer : Bool := (!st.synAcked && advances) || match st.wnd with
        | none => initialNewer (peerSyn pe.1) st.iss r.seg.header.seq ak
        | some (wl1, wl2, _) => lt32 wl1 r.seg.header.seq || (wl1 == r.seg.header.seq && le32 wl2 ak)
      let adopt := le32 st.una ak && le32 ak st.nxt && newer
      { st with
        una := if advances then ak else st.una
        synAcked := st.synAcked || (st.iss == some st.una && advances)
        wnd := if adopt then some (r.seg.header.seq, ak, w) else st.wnd
        effWnd := if adopt then w else if advances then st.effWnd - (ak - st.una).toNat else st.effWnd
        maxWnd := max st.maxWnd w }
    else if r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone then
      let w := peerWindow r.seg 0
      { st with
        wnd := some (r.seg.header.seq, r.seg.header.ack, w)
        effWnd := w
        maxWnd := max st.maxWnd w }
    else st
  | _ => st

/-- The send variables after the log. -/
def sndState (a : Agreed) (tr : List Event) : SndState :=
  (withPrefix tr).foldl (sndStep a) SndState.init

/-- Unbounded count of sent stream data octets cumulatively acknowledged by
the peer (excluding the SYN sequence space octet), safe across 4 GiB wraps. -/
def ackedStreamOffset (a : Agreed) (p : List Event) : Nat :=
  (withPrefix p).foldl (fun acc pe =>
    let before := sndState a pe.1
    let after := sndStep a before pe
    if before.iss.isSome && lt32 before.una after.una then
      let delta := (after.una - before.una).toNat
      let synBytes := if !before.synAcked && after.synAcked then 1 else 0
      acc + (delta - synBytes)
    else acc) 0

/- RFC 7323 §4.1, verbatim:

  RTTM Rule: A TSecr value received in a segment MAY be used to update
             the averaged RTT measurement only if the segment advances
             the left edge of the send window, i.e., SND.UNA is
             increased.
-/

/- RFC 7323 §5.2, verbatim:

  option SHOULD be included in the <RST>.  When an <RST> segment is
  received, it MUST NOT be subjected to the PAWS check by verifying an
  acceptable value in SEG.TSval, and information from the Timestamps
  option MUST NOT be used to update connection state information.
  SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

/-- RFC 7323 §4.1 RTTM rule: a received TSecr may update the averaged RTT
only when this segment advances SND.UNA. The sample is the current timestamp
clock minus the echoed timestamp, in the same modular clock space. ACK must
be set (§3.2), TSopt must have been negotiated, and the option must be one
actually received with the selected TSval. An RST supplies no sample (§5.2).
The update is optional; `rttSampleTicks` observes whether it actually occurs. -/
def RttmOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  match x.d.rttSampleTicks with
  | none => True
  | some sample =>
    x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
    x.seg.header.flags.rst = false ∧ tsOkNow a (p ++ [.received x]) = true ∧
    lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = true ∧
    ∃ q ∈ x.seg.tsValues, x.d.tsVal = some q.1 ∧
      sample = cfg.tsValue net x.seg.header.dstPort x.seg.header.srcPort x.t - q.2

/- RFC 9293 §3.8.6, verbatim:

  A TCP receiver SHOULD NOT shrink the window, i.e., move the right
  window edge to the left (SHLD-14).  However, a sending TCP peer MUST
  be robust against window shrinking, which may cause the "usable
  window" (see Section 3.8.6.2.1) to become negative (MUST-34).

  If this happens, the sender SHOULD NOT send new data (SHLD-15), but
  SHOULD retransmit normally the old unacknowledged data between
  SND.UNA and SND.UNA+SND.WND (SHLD-16).  The sender MAY also
  retransmit old data beyond SND.UNA+SND.WND (MAY-7), but SHOULD NOT
  time out the connection if data beyond the right window edge is not
  acknowledged (SHLD-17).  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).
-/

/- RFC 9293 §3.8.6.2.1, verbatim:

  The "usable window" is:

     U = SND.UNA + SND.WND - SND.NXT
-/

/-- SND.UNA and SND.WND: the base and size of the send window (RFC 7323
§2.4 rules 3 and 5, "the window announced by the most recent <ACK>", kept
by the update rule of §3.10.7.4). RFC 9293 measures the window from
SND.UNA: §3.8.6 "the old unacknowledged data between SND.UNA and
SND.UNA+SND.WND", §3.8.6.2.1 "U = SND.UNA + SND.WND - SND.NXT". An ACK that
advances SND.UNA without passing the SND.WL1/SND.WL2 test moves the base
and leaves SND.WND. -/
def peerAckWindow (a : Agreed) (tr : List Event) : Option (UInt32 × Nat) :=
  (sndState a tr).wnd.map fun w => ((sndState a tr).una, w.2.2)

/-- Without a transmitted SYN, the sender cannot have acknowledged its SYN. -/
theorem sndState_synAcked_false_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).synAcked = false := by
  have hgen : ∀ (pre rest : List Event) (st : SndState),
      st.iss = none → st.synAcked = false →
      (∀ e ∈ rest, match e with | .sent x => x.seg.isSyn = false | _ => True) →
      ((withPrefixAux pre rest).foldl (sndStep a) st).synAcked = false := by
    intro pre rest
    induction rest generalizing pre with
    | nil => intro st _ hsa _; exact hsa
    | cons e rs ih =>
      intro st hiss hsa hns
      have he := hns e List.mem_cons_self
      have hrs := fun x hx => hns x (List.mem_cons_of_mem _ hx)
      simp only [withPrefixAux, List.foldl_cons]
      cases e with
      | sent x =>
        dsimp only at he
        have hstep : sndStep a st (pre, .sent x) = st := by
          dsimp only [sndStep]; split
          · rfl
          · rw [hiss]; simp [he]
        rw [hstep]; exact ih (pre ++ [.sent x]) st hiss hsa hrs
      | received x =>
        have hstep : sndStep a st (pre, .received x) = st := by
          simp [sndStep, hiss]
        rw [hstep]; exact ih (pre ++ [.received x]) st hiss hsa hrs
      | _ =>
        exact ih _ st hiss hsa hrs
  apply hgen [] p SndState.init rfl rfl
  intro e he
  cases e with
  | sent x =>
    cases hsyn : x.seg.isSyn with
    | false => exact hsyn
    | true =>
      exfalso
      have hmem : x.seg ∈ ourSyns p := by
        unfold ourSyns
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.sent x, he, rfl⟩, rfl⟩, hsyn⟩
      rw [h] at hmem; cases hmem
  | _ => trivial

/-- The connection is established once the peer's SYN was processed and
our SYN was acknowledged (§3.10.7.3, §3.10.7.4). That event is latched;
comparing current SND.UNA against ISS would fail after half the sequence
space, contrary to RFC 7323's support for wrapped sequence numbers. -/
def established (a : Agreed) (tr : List Event) : Bool :=
  (peerSyn tr).isSome && (sndState a tr).synAcked

/-- Where the connection stands, for the rules of §3.10.7. -/
inductive Phase where
  /-- Nothing sent or processed yet: LISTEN, or before an active OPEN. -/
  | start
  /-- SYN-SENT: this side sent an initial <SYN>; no SYN of the peer
  processed. -/
  | synSent
  /-- SYN-RECEIVED: the peer's SYN processed; this side's SYN not yet
  acknowledged. -/
  | synReceived
  /-- ESTABLISHED and the states after it. -/
  | synchronized
deriving DecidableEq, Repr

/- RFC 9293 §3.3.2, verbatim:

  LISTEN -  represents waiting for a connection request from any remote
     TCP peer and port.

  SYN-SENT -  represents waiting for a matching connection request
     after having sent a connection request.

  SYN-RECEIVED -  represents waiting for a confirming connection
     request acknowledgment after having both received and sent a
     connection request.

  ESTABLISHED -  represents an open connection, data received can be
     delivered to the user.  The normal state for the data transfer
     phase of the connection.

  FIN-WAIT-1 -  represents waiting for a connection termination request
     from the remote TCP peer, or an acknowledgment of the connection
     termination request previously sent.

  FIN-WAIT-2 -  represents waiting for a connection termination request
     from the remote TCP peer.

  CLOSE-WAIT -  represents waiting for a connection termination request
     from the local user.

  CLOSING -  represents waiting for a connection termination request
     acknowledgment from the remote TCP peer.

  LAST-ACK -  represents waiting for an acknowledgment of the
     connection termination request previously sent to the remote TCP
     peer (this termination request sent to the remote TCP peer already
     included an acknowledgment of the termination request sent from
     the remote TCP peer).

  TIME-WAIT -  represents waiting for enough time to pass to be sure
     the remote TCP peer received the acknowledgment of its connection
     termination request and to avoid new connections being impacted by
     delayed segments from previous connections.

  CLOSED -  represents no connection state at all.
-/

/- RFC 9293 §3.10.4, verbatim:

   SYN-RECEIVED STATE

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.
-/

def phase (a : Agreed) (tr : List Event) : Phase :=
  if established a tr || ((peerSyn tr).isSome && (ourFinSeq tr).isSome) then .synchronized
  else if (peerSyn tr).isSome then .synReceived
  else if (ourSyns tr).isEmpty then .start
  else .synSent

/-- An established connection is synchronized. -/
theorem phase_synchronized_of_established {a : Agreed} {tr : List Event}
    (h : established a tr = true) : phase a tr = .synchronized := by
  unfold phase; simp [h]

/-- Before our FIN, the connection is synchronized exactly when it is established. -/
theorem phase_synchronized_beq_of_no_fin {a : Agreed} {tr : List Event}
    (hf : ourFinSeq tr = none) : (phase a tr == .synchronized) = established a tr := by
  unfold phase
  cases he : established a tr
  · simp only [hf, Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  · rfl

/-- Before our FIN, a connection not established is not synchronized. -/
theorem phase_ne_synchronized_of_no_fin {a : Agreed} {tr : List Event}
    (h : established a tr = false) (hf : ourFinSeq tr = none) : phase a tr ≠ .synchronized := by
  intro hs
  have hb := phase_synchronized_beq_of_no_fin (a := a) hf
  rw [hs, h] at hb
  exact absurd hb (by decide)

/-- Before our FIN, a synchronized connection is established. -/
theorem established_of_phase_synchronized {a : Agreed} {tr : List Event}
    (h : phase a tr = .synchronized) (hf : ourFinSeq tr = none) :
    established a tr = true := by
  rw [← phase_synchronized_beq_of_no_fin hf, h]
  rfl

/-- `synAckStep` moves ISS, SND.NXT, SND.UNA and the acknowledged-SYN latch
as `sndStep` does. -/
theorem synAckStep_agrees (a : Agreed) (st st' : SndState) (pe : List Event × Event)
    (h1 : st.iss = st'.iss) (h2 : st.nxt = st'.nxt) (h3 : st.una = st'.una)
    (h4 : st.synAcked = st'.synAcked) :
    (synAckStep st pe).iss = (sndStep a st' pe).iss ∧
      (synAckStep st pe).nxt = (sndStep a st' pe).nxt ∧
      (synAckStep st pe).una = (sndStep a st' pe).una ∧
      (synAckStep st pe).synAcked = (sndStep a st' pe).synAcked := by
  have hk : ∀ seg, keepAliveForm st seg = keepAliveForm st' seg := by
    intro seg; unfold keepAliveForm; rw [h2, h3, h4]
  obtain ⟨pre, e⟩ := pe
  cases e with
  | sent t =>
    simp only [synAckStep, sndStep, hk]
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm st' t.seg) = true
    · simp only [hc, ↓reduceIte]; exact ⟨h1, h2, h3, h4⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [h1]
      cases hi : st'.iss with
      | none =>
        by_cases hs : t.seg.isSyn = true
        · simp [hs, h4]
        · simp [hs, h1, h2, h3, h4]
      | some _ => simp [h2, h3, h4]
  | received r =>
    simp only [synAckStep, sndStep]
    rw [h1, h2, h3, h4]
    by_cases c1 : (r.d.action == .process && r.seg.header.flags.ack && st'.iss.isSome) = true
    · simp only [c1, ↓reduceIte]; simp
    · simp only [c1, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨h1, h2, h3, h4⟩
  | _ => exact ⟨h1, h2, h3, h4⟩

/-- `ourSynAcked` is the acknowledged-SYN latch of `sndState`, whatever the
agreement. -/
theorem ourSynAcked_eq (a : Agreed) (tr : List Event) :
    ourSynAcked tr = (sndState a tr).synAcked := by
  unfold ourSynAcked sndState
  have hgen : ∀ (l : List (List Event × Event)) (st st' : SndState),
      st.iss = st'.iss → st.nxt = st'.nxt → st.una = st'.una → st.synAcked = st'.synAcked →
      (l.foldl synAckStep st).synAcked = (l.foldl (sndStep a) st').synAcked := by
    intro l
    induction l with
    | nil => intro st st' _ _ _ h4; exact h4
    | cons pe rest ih =>
      intro st st' h1 h2 h3 h4
      obtain ⟨g1, g2, g3, g4⟩ := synAckStep_agrees a st st' pe h1 h2 h3 h4
      exact ih _ _ g1 g2 g3 g4
  exact hgen _ _ _ rfl rfl rfl rfl

/-- On an established log with crossed SYNs the crossed handshake is
completed by a processed ACK of our SYN (RFC 9293 §3.10.7.4). -/
theorem crossingAckSeen_of_established (a : Agreed) {tr : List Event}
    (h : established a tr = true) (hc : crossingSyns tr = true) : crossingAckSeen tr = true := by
  unfold crossingAckSeen
  rw [ourSynAcked_eq a]
  unfold established at h
  unfold crossingSyns at hc
  simp only [Bool.and_eq_true] at h hc ⊢
  refine ⟨?_, h.2⟩
  obtain ⟨s, hs, hsi⟩ := List.any_eq_true.mp hc.1
  unfold ourSyns at hs
  obtain ⟨hs_map, _⟩ := List.mem_filter.mp hs
  obtain ⟨t, ht, hseg⟩ := List.mem_map.mp hs_map
  exact List.any_eq_true.mpr ⟨t, ht, by rw [hseg]; exact hsi⟩

/-- A crossing SYN,ACK is a SYN-RECEIVED notion: on a synchronized log no
SYN,ACK crosses (RFC 9293 §3.10.7.4 fourth check, RFC 5961 §4.2). -/
theorem crossingSynAck_false_of_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (h : phase a p = .synchronized) : crossingSynAck p x = false := by
  have hcase : established a p = true ∨ (ourFinSeq p).isSome = true := by
    unfold phase at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with he | ⟨_, hf⟩
      · exact Or.inl he
      · exact Or.inr hf
    · exfalso
      split at h
      · cases h
      · split at h <;> cases h
  have hg : ((ourFinSeq p).isNone && !ourSynAcked p) = false := by
    rcases hcase with he | hf
    · unfold established at he
      simp only [Bool.and_eq_true] at he
      rw [ourSynAcked_eq a, he.2]; simp
    · cases hq : ourFinSeq p with
      | none => rw [hq] at hf; cases hf
      | some _ => rfl
  unfold crossingSynAck crossingSynAckTests
  split
  · cases hA : (ourFinSeq p).isNone <;> cases hB : ourSynAcked p <;> simp_all
  · rfl

/-- The states §3.10.7.4 covers ("Other States"). -/
def synced (a : Agreed) (tr : List Event) : Bool :=
  match phase a tr with
  | .synReceived | .synchronized => true
  | _ => false


end TcpProtoSpec
