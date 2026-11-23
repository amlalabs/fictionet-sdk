module

@[expose] public section

/-!
# RFC 6582: NewReno fast recovery, and RFC 5681 equation (2)

The sender's steps of RFC 6582 §3.2 (the `recover` variable, the third
duplicate ACK, full and partial acknowledgments in fast recovery, and the
retransmission timeout) and the cwnd increase of RFC 5681 §3.1 equation (2),
each as a rule on the congestion variables before and after one event, with
a positive and a negative witness for each.

Sequence numbers here are counted without wrapping (`Nat`): the "highest
sequence number transmitted" is SND.MAX − 1, and an acknowledgment number is
the next sequence number the receiver expects. The bounds RFC 5681 sets on
the same events (equation (4), "MUST NOT increment cwnd by more than SMSS
bytes", "MUST NOT be increased by more than SMSS bytes per RTT") are
`TcpProtoSpec.CongestionStepOk` and `TcpProtoSpec.CaPerRttOk`; this module
states the values the algorithms choose within them.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 5681 §3.1 eq. (2) | `cwnd += min (N, SMSS)` per ACK in slow start; once per RTT in congestion avoidance | `equation2`, `Equation2Ok` |
| 6582 §3.2 step 1 | `recover` starts at the ISS | `InitOk` |
| 6582 §3.2 step 2 | Third duplicate ACK: fast retransmit only when the ACK covers more than `recover`, which then becomes the highest sequence number transmitted | `covers`, `ThirdDupAckOk` |
| 6582 §3.2 step 3 | Full ACK: cwnd to `min (ssthresh, max(FlightSize, SMSS) + SMSS)` or ssthresh, fast recovery ends | `FullAckOk` |
| 6582 §3.2 step 3 | Partial ACK: retransmit the first unacknowledged segment, deflate cwnd by the octets acknowledged, add back SMSS when at least SMSS was acknowledged, stay in fast recovery | `PartialAckOk`, `RecoveryAckOk` |
| 6582 §3.2 step 4 | Retransmission timeout: `recover` to the highest sequence number transmitted, fast recovery ends | `TimeoutOk` |
-/

namespace TcpProtoSpec.NewReno

/-- The sender's congestion variables that NewReno reads and sets: cwnd,
ssthresh and SMSS (RFC 5681 §§2, 3.1), `recover` (RFC 6582 §3.2), and
whether the fast recovery procedure is running (RFC 6582 §6: "An
implementation may want to use a separate flag to record whether or not it
is presently in the fast recovery procedure"). -/
structure State where
  cwnd : Nat
  ssthresh : Nat
  smss : Nat
  recover : Nat
  fastRecovery : Bool

/-! ## RFC 5681 §3.1 equation (2) -/

/- RFC 5681 §3.1, verbatim:

     During slow start, a TCP increments cwnd by at most SMSS bytes for
     each ACK received that cumulatively acknowledges new data.  Slow
     start ends when cwnd exceeds ssthresh (or, optionally, when it
     reaches it, as noted above) or when congestion is observed.  While
     traditionally TCP implementations have increased cwnd by precisely
     SMSS bytes upon receipt of an ACK covering new data, we RECOMMEND
     that TCP implementations increase cwnd, per:

        cwnd += min (N, SMSS)                      (2)

     where N is the number of previously unacknowledged bytes acknowledged
     in the incoming ACK.
-/

/- RFC 5681 §3.1, verbatim:

     During congestion avoidance, cwnd is incremented by roughly 1 full-
     sized segment per round-trip time (RTT).  Congestion avoidance
     continues until congestion is detected.  The basic guidelines for
     incrementing cwnd during congestion avoidance are:

        * MAY increment cwnd by SMSS bytes

        * SHOULD increment cwnd per equation (2) once per RTT

        * MUST NOT increment cwnd by more than SMSS bytes
-/

/-- RFC 5681 §3.1 equation (2): "cwnd += min (N, SMSS)", with `n` the
previously unacknowledged octets the ACK acknowledges. -/
def equation2 (cwnd n smss : Nat) : Nat := cwnd + min n smss

/-- RFC 5681 §3.1: cwnd goes from `cwnd` to `cwnd'` by equation (2) for an
ACK that acknowledges `n` new octets (per ACK in slow start, "once per RTT"
in congestion avoidance). -/
def Equation2Ok (cwnd n smss cwnd' : Nat) : Prop := cwnd' = equation2 cwnd n smss

/-! ## RFC 6582 §3.2 -/

/- RFC 6582 §3.2, verbatim:

   1)  Initialization of TCP protocol control block:
       When the TCP protocol control block is initialized, recover is
       set to the initial send sequence number.
-/

/-- RFC 6582 §3.2 step 1: "When the TCP protocol control block is
initialized, recover is set to the initial send sequence number", outside
fast recovery. -/
def InitOk (iss : Nat) (s : State) : Prop :=
  s.recover = iss ∧ s.fastRecovery = false

/- RFC 6582 §3.2, verbatim:

   Step 2 above specifies a check that the Cumulative Acknowledgment
   field covers more than recover.  Because the acknowledgment field
   contains the sequence number that the sender next expects to receive,
   the acknowledgment "ack_number" covers more than recover when

      ack_number - 1 > recover;
-/

/-- RFC 6582 §3.2: the Cumulative Acknowledgment `ack` "covers more than
recover when ack_number - 1 > recover". -/
def covers (ack recover : Nat) : Prop := ack - 1 > recover

instance (ack recover : Nat) : Decidable (covers ack recover) :=
  inferInstanceAs (Decidable (ack - 1 > recover))

/- RFC 6582 §3.2, verbatim:

   The procedures specified in Section 3.2 of [RFC5681] are followed,
   with the modifications listed below.  Note that this specification
   avoids the use of the key words defined in RFC 2119 [RFC2119], since
   it mainly provides sender-side implementation guidance for
   performance improvement, and does not affect interoperability.

   2)  Three duplicate ACKs:
       When the third duplicate ACK is received, the TCP sender first
       checks the value of recover to see if the Cumulative
       Acknowledgment field covers more than recover.  If so, the value
       of recover is incremented to the value of the highest sequence
       number transmitted by the TCP so far.  The TCP then enters fast
       retransmit (step 2 of Section 3.2 of [RFC5681]).  If not, the TCP
       does not enter fast retransmit and does not reset ssthresh.
-/

/-- RFC 6582 §3.2 step 2: the third duplicate ACK, with Cumulative
Acknowledgment `ack`, when `highest` is "the highest sequence number
transmitted by the TCP so far"; `retransmit` is whether the segment at
SND.UNA is retransmitted now.

* When `ack` covers more than `recover`: "the value of recover is
  incremented to the value of the highest sequence number transmitted by
  the TCP so far. The TCP then enters fast retransmit": the segment is
  retransmitted and fast recovery runs. The values of ssthresh and cwnd are
  RFC 5681 §3.2 steps 2 and 3, `TcpProtoSpec.CongestionStepOk` (and, for
  CUBIC, RFC 9438 §4.6, `TcpProtoSpec.Cubic.LossDecreaseOk`).
* Otherwise (RFC 6582 §3.2: "the TCP does not enter fast retransmit and
  does not reset ssthresh") nothing is retransmitted, fast recovery does
  not start, `recover` stays, and neither ssthresh nor cwnd grows. RFC 6582
  uses no RFC 2119 key words and changes RFC 5681 §3.2 (RFC 6582 §3.2:
  "with the modifications listed below").
  The MUST of RFC 5681 §3.2 step 2, to set ssthresh "to no more than the
  value given in equation (4)" on the third duplicate ACK, is
  `TcpProtoSpec.CongestionStepOk`. A sender held to
  both may lower ssthresh and cwnd here; this rule allows that and forbids
  raising either. -/
def ThirdDupAckOk (s : State) (ack highest : Nat) (retransmit : Bool) (s' : State) : Prop :=
  if covers ack s.recover then
    s'.recover = highest ∧ s'.fastRecovery = true ∧ retransmit = true
  else
    s'.recover = s.recover ∧ s'.fastRecovery = s.fastRecovery ∧ retransmit = false ∧
      s'.ssthresh ≤ s.ssthresh ∧ s'.cwnd ≤ s.cwnd

/- RFC 6582 §3.2, verbatim:

   3)  Response to newly acknowledged data:
       Step 6 of [RFC5681] specifies the response to the next ACK that
       acknowledges previously unacknowledged data.  When an ACK arrives
       that acknowledges new data, this ACK could be the acknowledgment
       elicited by the initial retransmission from fast retransmit, or
       elicited by a later retransmission.  There are two cases:

       Full acknowledgments:
       If this ACK acknowledges all of the data up to and including
       recover, then the ACK acknowledges all the intermediate segments
       sent between the original transmission of the lost segment and
       the receipt of the third duplicate ACK.  Set cwnd to either (1)
       min (ssthresh, max(FlightSize, SMSS) + SMSS) or (2) ssthresh,
       where ssthresh is the value set when fast retransmit was entered,
       and where FlightSize in (1) is the amount of data presently
       outstanding.  This is termed "deflating" the window.
-/

/-- RFC 6582 §3.2 step 3, full acknowledgments: "Set cwnd to either (1) min
(ssthresh, max(FlightSize, SMSS) + SMSS) or (2) ssthresh", with `flight`
"the amount of data presently outstanding", and "Exit the fast recovery
procedure"; ssthresh and `recover` stay. -/
def FullAckOk (s : State) (flight : Nat) (s' : State) : Prop :=
  (s'.cwnd = min s.ssthresh (max flight s.smss + s.smss) ∨ s'.cwnd = s.ssthresh) ∧
    s'.fastRecovery = false ∧ s'.ssthresh = s.ssthresh ∧ s'.recover = s.recover

/- RFC 6582 §3.2, verbatim:

       Partial acknowledgments:
       If this ACK does *not* acknowledge all of the data up to and
       including recover, then this is a partial ACK.  In this case,
       retransmit the first unacknowledged segment.  Deflate the
       congestion window by the amount of new data acknowledged by the
       Cumulative Acknowledgment field.  If the partial ACK acknowledges
       at least one SMSS of new data, then add back SMSS bytes to the
       congestion window.  This artificially inflates the congestion
       window in order to reflect the additional segment that has left
       the network.  Send a new segment if permitted by the new value of
       cwnd.  This "partial window deflation" attempts to ensure that,
       when fast recovery eventually ends, approximately ssthresh amount
       of data will be outstanding in the network.  Do not exit the fast
       recovery procedure (i.e., if any duplicate ACKs subsequently
       arrive, execute step 4 of Section 3.2 of [RFC5681]).
-/

/-- RFC 6582 §3.2 step 3, partial acknowledgments of `acked` new octets:
"retransmit the first unacknowledged segment. Deflate the congestion window
by the amount of new data acknowledged by the Cumulative Acknowledgment
field. If the partial ACK acknowledges at least one SMSS of new data, then
add back SMSS bytes to the congestion window." "Do not exit the fast
recovery procedure"; ssthresh and `recover` stay. A deflation by more than
cwnd leaves no window (`Nat` subtraction stops at zero). -/
def PartialAckOk (s : State) (acked : Nat) (retransmit : Bool) (s' : State) : Prop :=
  s'.cwnd = s.cwnd - acked + (if s.smss ≤ acked then s.smss else 0) ∧ retransmit = true ∧
    s'.fastRecovery = true ∧ s'.ssthresh = s.ssthresh ∧ s'.recover = s.recover

/-- RFC 6582 §3.2 step 3: an ACK in fast recovery up to `ack` (the next
sequence number the receiver expects), acknowledging `acked` new octets,
with `flight` outstanding after it. It acknowledges "all of the data up to
and including recover" when `recover < ack`: a full acknowledgment, with no
retransmission; otherwise a partial one. -/
def RecoveryAckOk (s : State) (ack acked flight : Nat) (retransmit : Bool) (s' : State) : Prop :=
  if s.recover < ack then FullAckOk s flight s' ∧ retransmit = false
  else PartialAckOk s acked retransmit s'

/- RFC 6582 §3.2, verbatim:

   4)  Retransmit timeouts:
       After a retransmit timeout, record the highest sequence number
       transmitted in the variable recover, and exit the fast recovery
       procedure if applicable.
-/

/-- RFC 6582 §3.2 step 4: "After a retransmit timeout, record the highest
sequence number transmitted in the variable recover, and exit the fast
recovery procedure if applicable", with `highest` that number. The values
of cwnd and ssthresh are RFC 5681 §3.1 (`TcpProtoSpec.CongestionStepOk`)
and, for CUBIC, RFC 9438 §4.8 (`TcpProtoSpec.Cubic.TimeoutOk`). -/
def TimeoutOk (highest : Nat) (s' : State) : Prop :=
  s'.recover = highest ∧ s'.fastRecovery = false

/-! ## Witnesses -/

section Witnesses

/-- A connection in fast recovery: 14 segments of cwnd, ssthresh 7 segments,
`recover` at 100000. -/
def exRecovery : State :=
  { cwnd := 20440, ssthresh := 10220, smss := 1460, recover := 100000, fastRecovery := true }

/-- A connection in congestion avoidance after a timeout that recorded
`recover` = 100000. -/
def exOpen : State :=
  { cwnd := 14600, ssthresh := 10220, smss := 1460, recover := 100000, fastRecovery := false }

/-- Positive witness: equation (2) adds SMSS for an ACK of two segments. -/
theorem witness_equation2_pos : Equation2Ok 14600 2920 1460 16060 := by
  unfold Equation2Ok equation2
  decide

/-- Negative witness: equation (2) rejects the SMSS*SMSS/cwnd step of
equation (3) (146 octets at cwnd 14600) for an ACK of a full segment. -/
theorem witness_equation2_neg : ¬ Equation2Ok 14600 1460 1460 14746 := by
  unfold Equation2Ok equation2
  decide

/-- Positive witness: `recover` starts at the ISS. -/
theorem witness_init_pos :
    InitOk 5000 { cwnd := 4380, ssthresh := 1073725440, smss := 1460, recover := 5000,
                  fastRecovery := false } := by
  unfold InitOk
  decide

/-- Negative witness: `recover` starting at zero for ISS 5000 is rejected. -/
theorem witness_init_neg :
    ¬ InitOk 5000 { cwnd := 4380, ssthresh := 1073725440, smss := 1460, recover := 0,
                    fastRecovery := false } := by
  unfold InitOk
  decide

/-- Positive witness: a third duplicate ACK at 100002 covers more than
`recover` = 100000 (100001 > 100000): fast retransmit, `recover` to the
highest sequence number transmitted. -/
theorem witness_third_dup_covered_pos :
    ThirdDupAckOk exOpen 100002 160000 true
      { exOpen with cwnd := 11680, ssthresh := 7300, recover := 160000,
                    fastRecovery := true } := by
  unfold ThirdDupAckOk
  decide

/-- Positive witness: a third duplicate ACK at 100001 does not cover
`recover` = 100000 (100000 > 100000 is false): no fast retransmit, cwnd and
ssthresh stay. -/
theorem witness_third_dup_not_covered_pos :
    ThirdDupAckOk exOpen 100001 160000 false exOpen := by
  unfold ThirdDupAckOk
  decide

/-- Negative witness: a third duplicate ACK at 100001, not covering
`recover` = 100000, may not enter fast retransmit (the burst after a
timeout). -/
theorem witness_third_dup_neg :
    ¬ ThirdDupAckOk exOpen 100001 160000 true
        { exOpen with cwnd := 11680, ssthresh := 7300, recover := 160000,
                      fastRecovery := true } := by
  unfold ThirdDupAckOk
  decide

/-- Negative witness: a third duplicate ACK that does not cover `recover`
may not raise cwnd. -/
theorem witness_third_dup_inflate_neg :
    ¬ ThirdDupAckOk exOpen 100001 160000 false { exOpen with cwnd := 18980 } := by
  unfold ThirdDupAckOk
  decide

/-- Positive witness: a full acknowledgment sets cwnd to ssthresh (option
(2)) and ends fast recovery. -/
theorem witness_full_ack_pos :
    FullAckOk exRecovery 0 { exRecovery with cwnd := 10220, fastRecovery := false } := by
  unfold FullAckOk
  decide

/-- Negative witness: a full acknowledgment may not keep the inflated cwnd. -/
theorem witness_full_ack_neg :
    ¬ FullAckOk exRecovery 0 { exRecovery with fastRecovery := false } := by
  unfold FullAckOk
  decide

/-- Positive witness: a partial acknowledgment of two segments deflates cwnd
by 2920, adds back 1460, retransmits, and stays in fast recovery. -/
theorem witness_partial_ack_pos :
    PartialAckOk exRecovery 2920 true { exRecovery with cwnd := 18980 } := by
  unfold PartialAckOk
  decide

/-- Negative witness: a partial acknowledgment may not end fast recovery
with cwnd at ssthresh (RFC 5681 Reno's step 6). -/
theorem witness_partial_ack_neg :
    ¬ PartialAckOk exRecovery 2920 false
        { exRecovery with cwnd := 10220, fastRecovery := false } := by
  unfold PartialAckOk
  decide

/-- Positive witness: an ACK at 60000, below `recover` = 100000, is partial;
one at 100001 is full. -/
theorem witness_recovery_ack_pos :
    RecoveryAckOk exRecovery 60000 2920 30000 true { exRecovery with cwnd := 18980 } ∧
      RecoveryAckOk exRecovery 100001 2920 0 false
        { exRecovery with cwnd := 10220, fastRecovery := false } := by
  unfold RecoveryAckOk FullAckOk PartialAckOk
  decide

/-- Negative witness: an ACK at 100000 acknowledges up to 99999, not
`recover` itself, so it is partial and may not end fast recovery. -/
theorem witness_recovery_ack_neg :
    ¬ RecoveryAckOk exRecovery 100000 2920 0 false
        { exRecovery with cwnd := 10220, fastRecovery := false } := by
  unfold RecoveryAckOk FullAckOk PartialAckOk
  decide

/-- Positive witness: a timeout records the highest sequence number
transmitted and ends fast recovery. -/
theorem witness_timeout_pos :
    TimeoutOk 160000 { exRecovery with cwnd := 1460, recover := 160000,
                                       fastRecovery := false } := by
  unfold TimeoutOk
  decide

/-- Negative witness: a timeout that keeps the old `recover` is rejected. -/
theorem witness_timeout_neg :
    ¬ TimeoutOk 160000 { exRecovery with cwnd := 1460, fastRecovery := false } := by
  unfold TimeoutOk
  decide

end Witnesses

end TcpProtoSpec.NewReno
