import TcpProtoSpec.Core.RecvAction

namespace TcpProtoSpec

/- The action taken on an arriving segment is allowed.

* LISTEN, the start of a passive log (§3.10.7.2): the log starts with a
  <SYN> without ACK or RST, which is processed. (Other segments arriving in
  LISTEN start no connection, `ListenOk`.)
* SYN-SENT (§3.10.7.3): "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset
  (unless the RST bit is set, if so drop the segment and return)"; an <RST>
  with an acceptable ACK resets the connection ("If the ACK was acceptable,
  then signal to the user 'error: connection reset', drop the segment, enter
  CLOSED state"; "Otherwise (no ACK), drop the segment"). The sequence
  number of such an <RST> is not checked: §3.5.3 "In the SYN-SENT state (a
  RST received in response to an initial SYN), the RST is acceptable if the
  ACK field acknowledges the SYN", and RFC 5961 §3.2 changes the check only
  "In all states except SYN-SENT". A SYN is processed; "if neither of the
  SYN or RST bits is set, then drop the segment" (RFC 9293 §3.10.7.3).
* SYN-RECEIVED and the synchronized states (RFC 9293 §3.10.7.4): PAWS R1 rejects with
  an ACK (RFC 7323 §5.3); a segment missing its TSopt may be dropped
  silently (RFC 7323 §3.2); "If an incoming segment is not acceptable, an
  acknowledgment should be sent in reply (unless the RST bit is set, if so
  drop the segment and return)" (RFC 9293 §3.10.7.4 first check); with RCV.WND = 0 the "special allowance
  ... to accept valid ACKs, URGs, and RSTs" (RFC 9293 §3.10.7.4 first check) lets a non-SYN segment that
  begins at RCV.NXT through to the later checks with its data dropped (a
  valid one: Table 6 accepts SEG.SEQ = RCV.NXT alone at a zero window, and
  only the segment's length fails it); a segment that passed goes
  through `SyncedActionOk`. With reset mitigation, an RST uses that
  definition's current-window validation independently of `inWindow`,
  including an exact RST at zero window (RFC 5961 section 3.2).
  With the SYN mitigation, a SYN outside a passive SYN-RECEIVED gets the
  challenge ACK "irrespective of the sequence number" (RFC 5961 section
  4.2), so out of the window too its ACK is a challenge ACK, which the
  throttle of section 7 may withhold (`ChallengeOk`).
  In TIME-WAIT a new <SYN> may reopen the
  connection (MAY-2). A <SYN> with a Timestamps option in TIME-WAIT may
  instead be handled by RFC 6191's algorithm, whatever PAWS and the
  acceptability test say of it: "When the improved
  algorithm is implemented, the logic above is not applicable for incoming
  SYN segments with Timestamp Options, received on a connection in the
  TIME-WAIT state" (RFC 9293 §3.10.7.4 first check), and RFC 6191 §2 either honors it ("creating a
  connection in the SYN-RECEIVED state") or says "Otherwise, silently drop
  the incoming SYN segment, thus leaving the previous incarnation of the
  connection in the TIME-WAIT state" (RFC 6191 §2); RFC 6191 §3 names the PAWS case: when the
  SYN's timestamp "is smaller than the last timestamp seen on the previous
  incarnation of the connection, the heuristics fail, and the result is no
  worse than the current state of affairs.  That is, the SYN segment is
  ignored". Which of the two RFC 6191 decides is `TimeWaitReuseOk`.

An RST rejected by the optional TSecr acceptance policy is silently dropped
(RFC 7323 §5.2), before the ordinary reset rules.

A segment is never the cause of an abort except as these rules say: in
particular a missing TSopt never is (RFC 7323 §3.2, "A TCP MUST NOT abort a
TCP connection because any segment lacks an expected TSopt"). -/

/- RFC 9293 §3.4, verbatim:

  A TCP receiver MUST process the RST and URG fields of all incoming
  segments, even when the receive window is zero (MUST-66).
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  If the RCV.WND is zero, no segments will be acceptable, but
     special allowance should be made to accept valid ACKs, URGs,
     and RSTs.
-/

/- RFC 6191 §2, verbatim:

  Processing of SYN segments received for connections in the TIME-WAIT
  state SHOULD occur as follows:

  o  If the previous incarnation of the connection used Timestamps,
     then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, and the timestamp contained in the incoming SYN
        segment is greater than the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, the timestamp contained in the incoming SYN
        segment is equal to the last timestamp seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), and the Sequence Number of the incoming SYN segment
        is greater than the last sequence number seen on the previous
        incarnation of the connection (for that direction of the data
        transfer), honor the connection request (creating a connection
        in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the connection request (creating a
        connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.

  o  If the previous incarnation of the connection did not use
     Timestamps, then:

     *  If TCP Timestamps would be enabled for the new incarnation of
        the connection, honor the incoming connection request (creating
        a connection in the SYN-RECEIVED state).

     *  If TCP Timestamps would not be enabled for the new incarnation
        of the connection, but the Sequence Number of the incoming SYN
        segment is greater than the last sequence number seen on the
        previous incarnation of the connection (for the same direction
        of the data transfer), honor the incoming connection request
        (creating a connection in the SYN-RECEIVED state).

     *  Otherwise, silently drop the incoming SYN segment, thus leaving
        the previous incarnation of the connection in the TIME-WAIT
        state.
-/

/- RFC 7323 §5.2, verbatim:

  The choice of incoming timestamps to be saved for this comparison
  MUST guarantee a value that is monotonically non-decreasing.  For
  example, an implementation might save the timestamp from the segment
  that last advanced the left edge of the receive window, i.e., the
  most recent in-sequence segment.  For simplicity, the value TS.Recent
  introduced in Section 4.3 is used instead, as using a common value
  for both PAWS and RTTM simplifies the implementation.
-/

/-- The saved monotonically non-decreasing timestamp on the connection
(`TS.Recent`, RFC 7323 §5.2, §4.3; RFC 6191 §2): excludes `<RST>`,
PAWS-rejected, and out-of-window segments, uses the PAWS-selected `r.d.tsVal`,
and never moves backwards on reordered segments. -/
def lastTsVal (a : Agreed) (p : List Event) : Option UInt32 :=
  (tsState a p).map (·.st.tsRecent)

/-- RFC 6191 §2 decision for an incoming SYN in TIME-WAIT: whether the
connection request is honored (`true`) or silently dropped (`false`). -/
def rfc6191Honor (tsForNew : Bool) (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  let newTs := !s.tsValues.isEmpty && tsForNew
  let synTs := s.tsValues.head?.map (·.1)
  let seqGreater := (peerFinSeq a p).any fun f => lt32 f s.header.seq
  if tsOkNow a p then
    (newTs && (match lastTsVal a p, synTs with
      | some l, some t => lt32 l t || (l == t && seqGreater)
      | _, _ => false)) || (!newTs && seqGreater)
  else newTs || seqGreater

/- RFC 9293 §3.10.7.4, verbatim:

         o  If the RCV.WND is zero, no segments will be acceptable, but
            special allowance should be made to accept valid ACKs, URGs,
            and RSTs.
-/

/-- This side's SYN segments in `p` carried the Timestamps option. -/
def ourTsOffered (p : List Event) : Bool :=
  (ourSyns p).any fun o => !o.tsValues.isEmpty

/-- Whether, in SYN-SENT, `x` carries a nonzero `TSecr` outside the `TSval`
range this end could have sent between its opening SYN and `x.t` (RFC 7323
section 4.1). Only checked when the opening SYN carried Timestamps; a zero
`TSecr` is accepted. -/
def synSentUnsentEcho (cfg : LocalConfig) (p : List Event) (x : Rx) : Bool :=
  match (txs p).find? (fun t => t.seg.isSyn) with
  | none => false
  | some firstSyn =>
    match firstSyn.seg.tsValues.head?, x.seg.tsValues.head? with
    | some (first, _), some (_, echo) =>
      echo != 0 &&
        (UInt32.ofNat (cfg.clock.ticks x.t) - UInt32.ofNat (cfg.clock.ticks firstSyn.t) <
          echo - first)
    | _, _ => false

/-- A valid timestamp echo cannot select the unsent-echo receive branch. -/
theorem synSentUnsentEcho_guard_false {cfg : LocalConfig} {p : List Event} {x : Rx} {ack : Prop}
    (echo : cfg.checkSynSentTsEcho = true → synSentUnsentEcho cfg p x = false) :
    ¬ (cfg.checkSynSentTsEcho = true ∧ ack ∧ synSentUnsentEcho cfg p x = true) := by
  rintro ⟨enabled, _, unsent⟩
  rw [echo enabled] at unsent
  cases unsent

/- RFC 1122 §4.2.2.13, verbatim:

            When a connection is closed actively, it MUST linger in
            TIME-WAIT state for a time 2xMSL (Maximum Segment
            Lifetime).  However, it MAY accept a new SYN from the
            remote TCP to reopen the connection directly from TIME-WAIT
            state, if it:

            (1)  assigns its initial sequence number for the new
                 connection to be larger than the largest sequence
                 number it used on the previous connection incarnation,
                 and

            (2)  returns to TIME-WAIT state if the SYN turns out to be
                 an old duplicate.
-/

/-- A <SYN> `s` that may reopen the connection in TIME-WAIT after `p`, for a
new incarnation whose <SYN,ACK> carries Timestamps when `tsForNew` and `s`
does (RFC 9293 §3.6.1 MAY-2, RFC 6191 §2): an initial <SYN> without RST
whose sequence number is above the peer's FIN, or one RFC 6191 §2 honors
(`rfc6191Honor`). Where it is handed to a record in LISTEN (`CloseCause.handOff`,
`HostForm.HandOffsOk`), the new incarnation is that record's, so `tsForNew` is
its offer. -/
def twSynMayReopen (tsForNew : Bool) (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  timeWait a p && s.isInitialSyn && !s.header.flags.rst &&
    ((peerFinSeq a p).any (fun fin => lt32 fin s.header.seq) || rfc6191Honor tsForNew a p s)

/-- Reopening is permitted for an eligible TIME-WAIT SYN (RFC 9293 §3.6.1
MAY-2, RFC 6191 §2). If no listener can accept it, the ordinary synchronized
receive rules apply on the TIME-WAIT connection. -/
def twReopenOk (x : Rx) : Prop :=
  x.d.action = .reopen

/- RFC 9293 §3.10.7.3 (SYN-SENT STATE), verbatim:

      Fourth, check the SYN bit:

      -  This step should be reached only if the ACK is ok, or there is
         no ACK, and the segment did not contain a RST.

      -  If the SYN bit is on and the security/compartment is
         acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
         SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
         is an ACK), and any segments on the retransmission queue that
         are thereby acknowledged should be removed.

   RFC 9293 §3.7.1, verbatim:

   The maximum size of a segment that a TCP endpoint really sends, the
   "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
   (that reflects the available reassembly buffer size at the remote
   host, the EMTU_R [19]) and the largest transmission size permitted by
   the IP layer (EMTU_S [19]):

   Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize
-/

/-- Zero-window allowance for a non-RST, non-SYN segment (RFC 9293 §3.10.7.4
first check): ACK or URG at RCV.NXT, or ACK at RCV.NXT + 1. -/
def zeroWindowAllowed (x : Rx) : Bool :=
  let s := x.seg
  let f := s.header.flags
  x.d.rcvWnd == 0 && !f.syn &&
    ((s.header.seq == x.d.rcvNxt && (f.ack || f.urg)) ||
      (s.header.seq == x.d.rcvNxt + 1 && f.ack))

/-- The passive opening SYN again, at IRS with no ACK: it can request another
SYN,ACK (`DEVIATIONS.md`, the early SYN,ACK resend).
Octets or a FIN on it can reach into the window; they are not read. A copy PAWS
rejects is not one. -/
def passiveSynRetry (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let f := x.seg.header.flags
  relistens a p && !reopenedLog p && (x.d.verdict == .outsideWindow || x.d.verdict == .accept) &&
    f.syn && !f.ack && !f.rst &&
    (peerSyn p).any (fun syn => syn.seg.header.seq == x.seg.header.seq)

theorem passiveSynRetry_of_no_syn {a : Agreed} {p : List Event} {x : Rx}
    (noSyn : x.seg.header.flags.syn = false) : passiveSynRetry a p x = false := by
  simp [passiveSynRetry, noSyn]

/-- The SYN that gets the <SYN,ACK> again is the one that can refuse ECN. -/
theorem passiveSynRetry_eq (a : Agreed) (p : List Event) (x : Rx) :
    passiveSynRetry a p x = repeatsOpeningSyn p x := by
  unfold passiveSynRetry repeatsOpeningSyn relistens phase established
  rw [ourSynAcked_eq a]
  cases (sndState a p).synAcked <;> cases peerSyn p <;> cases ourFinSeq p <;> cases ourSyns p <;>
    cases reopenedLog p <;> simp

/-- `x` occupies no sequence space and was processed under the zero-window
allowance (RFC 9293 §3.10.7.4 first check): it is not acceptable, so a reply
is owed, and only its ACK field was used. -/
def zeroWindowEmptyAck (x : Rx) : Bool :=
  x.d.action == .process && x.d.verdict == .outsideWindow &&
    x.seg.data.isEmpty && !x.seg.header.flags.fin

/-- Whether an arrival `x` after the connection log `p` enters a pacing-eligible
invalid-ACK or challenge-ACK check under `LocalConfig.invalidAckPaceMs` (Linux
`tcp_invalid_ratelimit`):
- in-window non-exact `<RST>` challenge attempt (RFC 5961 §3.2),
- PAWS-rejected or out-of-window segment without zero-window allowance that
  occupies no sequence space, or any `<SYN>` in a synchronized non-TIME-WAIT
  state (Linux `syn_challenge`),
- segment processed under the zero-window allowance that occupies no sequence
  space (`zeroWindowEmptyAck`),
- acceptable `<SYN>` challenge attempt outside passive-open SYN-RECEIVED
  (RFC 5961 §4.2),
- unacceptable `<ACK>` outside `[SND.UNA - MAX.SND.WND, SND.NXT]` once our SYN
  was sent, occupying no sequence space (RFC 5961 §5.2).

Segments carrying payload text or `<FIN>` on the ordinary invalid-reply paths
are not eligible, so retransmitted text or `<FIN>` is always answered.
Challenge attempts are eligible before the RFC 5961 §7 count check, so an
unpaced challenge attempt refreshes the shared timestamp even if the count
limit then declines the challenge ACK. -/
def invalidAckPaceEligible (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let ph := phase a p
  let s := x.seg
  let f := s.header.flags
  if !(ph == .synReceived || ph == .synchronized) then false
  else if x.d.action == .process then zeroWindowEmptyAck x
  else if x.d.action == .reopen || x.d.action == .replyRst then false
  else if f.rst then
    if !rstEchoAccepted cfg a p x then false
    else cfg.rfc5961Rst && s.header.seq != x.d.rcvNxt &&
      rstInCurrentWindow 0 (effectiveRcvWnd a p x) ((s.header.seq - x.d.rcvNxt).toNat : Int)
  else if x.d.verdict == .dropMissingTs then false
  else if passiveSynRetry a p x then !(ourSyns p).isEmpty
  else if timeWait a p && s.isInitialSyn && cfg.rfc6191 &&
      !rfc6191Honor x.d.timestampOffer a p s &&
      x.d.action == .dropSilent && !x.d.throttled then false
  else if x.d.verdict == .rejectSendAck || (!x.d.inWindow && !zeroWindowAllowed x) then
    let synced := ph == .synchronized && !timeWait a p
    (f.syn && synced) || (s.data.isEmpty && !f.syn && !f.fin)
  else if f.syn then
    let passiveRcvd := relistens a p
    !passiveRcvd && cfg.rfc5961Syn
  else if !f.ack then false
  else
    let st := sndState a p
    !(ourSyns p).isEmpty &&
      ackAction cfg.rfc5961Ack (ph == .synReceived) (ackCheckUna cfg a p) st.nxt
        (ackReach cfg a p) s.header.ack == .replyAck &&
      s.data.isEmpty && !f.fin

/-- One step of the shared per-connection invalid/challenge ACK pacing
timestamp along a connection log. -/
def invalidAckAtStep (cfg : LocalConfig) (a : Agreed) (pace : Nat)
    (p : List Event) (atOpt : Option Nat) (e : Event) : Option Nat :=
  match e with
  | .received x =>
    if invalidAckPaceEligible cfg a p x then
      match atOpt with
      | some at_ => if at_ ≤ x.t && x.t - at_ < pace then some at_ else some x.t
      | none => some x.t
    else atOpt
  | _ => atOpt

/-- Shared per-connection timestamp (ms) of the last unpaced invalid-ACK or
challenge-ACK attempt along `p`, or `none` when pacing is off or no eligible
attempt has occurred. -/
def invalidAckAt (cfg : LocalConfig) (a : Agreed) (p : List Event) : Option Nat :=
  match cfg.invalidAckPaceMs with
  | none => none
  | some pace => (withPrefix p).foldl (fun at_ pe => invalidAckAtStep cfg a pace pe.1 at_ pe.2) none

/-- Whether an eligible invalid-ACK or challenge-ACK attempt at time `t` after
prefix `p` is held back by `cfg.invalidAckPaceMs`. Always `false` when
`cfg.invalidAckPaceMs = none`. -/
def invalidAckPaced (cfg : LocalConfig) (a : Agreed) (p : List Event) (t : Nat) : Bool :=
  match cfg.invalidAckPaceMs with
  | none => false
  | some pace =>
    match invalidAckAt cfg a p with
    | none => false
    | some at_ => decide (at_ ≤ t) && decide (t - at_ < pace)

theorem invalidAckAt_nil (cfg : LocalConfig) (a : Agreed) :
    invalidAckAt cfg a [] = none := by
  unfold invalidAckAt
  cases cfg.invalidAckPaceMs <;> rfl

theorem invalidAckAt_snoc (cfg : LocalConfig) (a : Agreed) (pace : Nat)
    (hpace : cfg.invalidAckPaceMs = some pace) (p : List Event) (e : Event) :
    invalidAckAt cfg a (p ++ [e]) =
      invalidAckAtStep cfg a pace p (invalidAckAt cfg a p) e := by
  simp [invalidAckAt, hpace, Progress.withPrefix_append, List.foldl_append]

theorem invalidAckAt_snoc_nonReceived (cfg : LocalConfig) (a : Agreed) (p : List Event) (e : Event)
    (h : ∀ x, e ≠ .received x) :
    invalidAckAt cfg a (p ++ [e]) = invalidAckAt cfg a p := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold invalidAckAt; rw [hpace]
  | some pace =>
    rw [invalidAckAt_snoc cfg a pace hpace]
    cases e with
    | received x => exact absurd rfl (h x)
    | _ => rfl

theorem invalidAckPaced_none {cfg : LocalConfig} (hnone : cfg.invalidAckPaceMs = none)
    (a : Agreed) (p : List Event) (t : Nat) :
    invalidAckPaced cfg a p t = false := by
  unfold invalidAckPaced
  rw [hnone]

/-- RFC 9293 §3.10.7.4, second, fourth and fifth checks (with RFC 5961
§3.2/§4.2/§5.2 when enabled): what an acceptable segment does in SYN-RECEIVED
and the synchronized states.
* Second check (`f.rst`): with RFC 5961 RST mitigation, an exact-sequence RST
  resets (returns a passive SYN-RECEIVED to LISTEN), a nonexact RST in the
  current window draws a challenge ACK (`ChallengeOk`), and any other RST is
  silently dropped; without mitigation, every RST resets (returns passive
  SYN-RECEIVED to LISTEN).
* Fourth check (`f.syn`): with RFC 5961 SYN mitigation outside a passively
  opened SYN-RECEIVED, a SYN draws a challenge ACK (`ChallengeOk`); otherwise
  the passive opening SYN again (`passiveSynRetry`) is dropped and its <SYN,ACK>
  owed again, unless none has gone yet or the invalid-ACK pacing withholds it,
  and a SYN in the window (`synInWindow`) returns a passive SYN-RECEIVED to
  LISTEN and resets any other connection (`rstClose`). A SYN before the window
  is trimmed off ("trimming off any portions that lie outside the window
  (including SYN and FIN)", RFC 9293 §3.10.7.4 first check): the rest of its
  segment goes on to the fifth check.
* Fifth check, ACK (RFC 9293 §3.10.7.4 fifth check). "if the ACK bit is off, drop the segment and return".
  With the RFC 5961 ACK check: `((SND.UNA - MAX.SND.WND) =< SEG.ACK =< SND.NXT)`,
  "All incoming segments whose ACK value doesn't satisfy the above condition
  MUST be discarded and an ACK sent back" (RFC 9293 §3.10.7.4 fifth check). SYN-RECEIVED: "If SND.UNA
  < SEG.ACK =< SND.NXT, then enter ESTABLISHED state", else "form a reset
  segment <SEQ=SEG.ACK><CTL=RST> and send it". Synchronized: "If the ACK acks
  something not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the
  segment, and return"; otherwise the segment goes on (a duplicate ACK "can
  be ignored"). With `boundAckByAcknowledged`, once our SYN is acknowledged the
  backward reach SND.UNA - MAX.SND.WND stops at the first octet after the SYN:
  MAX.SND.WND is taken as at most the octets acknowledged after it. After a
  CLOSE in SYN-RECEIVED an ACK that does not cover our SYN is not acceptable
  either (`ackCheckUna`). Under
  `LocalConfig.invalidAckPaceMs`, a zero-length bad-ACK answer after our SYN is
  sent is silently dropped while paced. -/
def SyncedActionOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (act : RxAction) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let st := sndState a p
  let passiveRcvd : Bool := relistens a p
  if f.rst = true then
    if cfg.rfc5961Rst = true ∧ s.header.seq ≠ x.d.rcvNxt then
      if rstInCurrentWindow 0 (effectiveRcvWnd a p x) ((s.header.seq - x.d.rcvNxt).toNat : Int)
      then ChallengeOk cfg x.d.throttled act else act = .dropSilent
    else act = (if passiveRcvd then RxAction.toListen else RxAction.reset)
  else if f.syn = true ∧ passiveRcvd = false ∧ cfg.rfc5961Syn = true then ChallengeOk cfg x.d.throttled act
  else if passiveSynRetry a p x = true then
    act = (if (ourSyns p).isEmpty || invalidAckPaced cfg a p x.t then RxAction.dropSilent
      else RxAction.replyAck)
  else if f.syn = true ∧ synInWindow a p x = true then
    act = (if passiveRcvd then RxAction.toListen else RxAction.rstClose)
  else if f.ack = false then act = .dropSilent
  else
    let base := ackAction cfg.rfc5961Ack (phase a p == .synReceived) (ackCheckUna cfg a p) st.nxt
      (ackReach cfg a p) s.header.ack
    if base == .replyAck && !(ourSyns p).isEmpty && s.data.isEmpty && !f.fin &&
        invalidAckPaced cfg a p x.t then
      act = .dropSilent
    else
      act = base

def ActionOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let s := x.seg
  let mmsS := pathLimit (cfg.pathVersion net.version) p
  let f := s.header.flags
  let st := sndState a p
  if phase a p != .start && f.rst && !rstEchoAccepted cfg a p x then x.d.action = .dropSilent
  else
    match phase a p with
    | .start =>
      if f.ack = true then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if f.rst = true then x.d.action = .dropSilent
      else if f.syn = true then
        -- As in SYN-SENT below (`noSendRoom`, RFC 9293 §3.7.1): an initial
        -- <SYN> leaving an effective send MSS of zero at MMS_S now (with
        -- Timestamps counted when locally offered at `x` and carried on `s`)
        -- may be answered with a reset instead of being processed.
        x.d.action = .process ∨
          (noSendRoom mmsS (tsUsedWith x.d.timestampOffer s) s = true ∧ x.d.action = .replyRst)
      else x.d.action = .dropSilent
    | .synSent =>
      let ak := s.header.ack
      if f.ack = true ∧ (le32 ak (st.iss.getD 0) = true ∨ lt32 st.nxt ak = true) then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if cfg.checkSynSentTsEcho = true ∧ f.ack = true ∧ synSentUnsentEcho cfg p x = true then
        x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
      else if f.rst = true then
        x.d.action = (if f.ack then RxAction.reset else RxAction.dropSilent)
      else if f.syn = true then
        -- The named exception of `noSendRoom` (RFC 9293 §3.7.1): a SYN or
        -- SYN,ACK leaving an effective send MSS of zero at MMS_S now (the
        -- path limit of the connection's IP version; Timestamps counted
        -- when both this side's SYN and `s` carry them) may be answered with
        -- a reset instead of being processed. For a SYN,ACK (its ACK is
        -- acceptable here) the abort in response is an `AbortCloseOk` cause;
        -- a <SYN> answered so leaves the connection in SYN-SENT.
        x.d.action = .process ∨
          (noSendRoom mmsS (tsUsedWith (ourTsOffered p) s) s = true ∧ x.d.action = .replyRst)
      else x.d.action = .dropSilent
    | .synReceived | .synchronized =>
      let oowPaceable : Bool :=
        (f.syn && phase a p == .synchronized && !timeWait a p) ||
          (s.data.isEmpty && !f.syn && !f.fin)
      let retry := passiveSynRetry a p x
      let oowReplyAction : RxAction :=
        if (retry && (ourSyns p).isEmpty) ||
            ((retry || oowPaceable) && invalidAckPaced cfg a p x.t)
        then .dropSilent else .replyAck
      (timeWait a p = true ∧ s.isInitialSyn = true ∧ f.rst = false ∧
        ((x.d.verdict ≠ .rejectSendAck ∧ x.d.verdict ≠ .dropMissingTs ∧
            (x.d.inWindow = true ∨ (peerFinSeq a p).any (fun fin => lt32 fin s.header.seq) = true) ∧
            twReopenOk x) ∨
         (cfg.rfc6191 = true ∧
            if rfc6191Honor x.d.timestampOffer a p s then twReopenOk x else x.d.action = .dropSilent))) ∨
      (if x.d.verdict = .rejectSendAck then x.d.action = oowReplyAction
       else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
       else if f.rst = true ∧ cfg.rfc5961Rst = true then SyncedActionOk cfg a p x x.d.action
       else if x.d.inWindow = true then SyncedActionOk cfg a p x x.d.action
       else if x.d.rcvWnd = 0 ∧ f.syn = false ∧ s.header.seq = x.d.rcvNxt ∧ (f.rst = true ∨ f.urg = true) then
         SyncedActionOk cfg a p x x.d.action
       else
         x.d.action = (if f.rst then RxAction.dropSilent else oowReplyAction) ∨
         (f.syn = true ∧ f.rst = false ∧ cfg.rfc5961Syn = true ∧
           relistens a p = false ∧ ChallengeOk cfg x.d.throttled x.d.action) ∨
         (x.d.rcvWnd = 0 ∧ f.syn = false ∧
           (s.header.seq = x.d.rcvNxt ∨ (f.ack = true ∧ s.header.seq = x.d.rcvNxt + 1)) ∧
           SyncedActionOk cfg a p x x.d.action ∧
           -- Its reply is owed unless the pacing withholds it.
           (zeroWindowEmptyAck x = true → x.d.throttled = invalidAckPaced cfg a p x.t)))

/-- `ActionOk` reads the network only for its IP version (MMS_S, `pathLimit`). -/
theorem actionOk_iff_of_version {n₁ n₂ : Network} (h : n₁.version = n₂.version)
    (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) :
    ActionOk n₁ cfg a p x ↔ ActionOk n₂ cfg a p x := by
  unfold ActionOk; rw [h]

/-- A segment `ActionOk` rejects on both IP versions it rejects on every network. -/
theorem not_actionOk_of_versions {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h4 : ¬ ActionOk (.ipv4 0 0) cfg a p x) (h6 : ¬ ActionOk (.ipv6 0 0) cfg a p x) (net : Network) :
    ¬ ActionOk net cfg a p x := by
  cases net
  · exact fun h => h4 ((actionOk_iff_of_version rfl cfg a p x).mp h)
  · exact fun h => h6 ((actionOk_iff_of_version rfl cfg a p x).mp h)


end TcpProtoSpec
