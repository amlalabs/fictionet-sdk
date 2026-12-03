# Where Fictionet's TCP departs from, or chooses within, the RFCs

The spec in `Tcp/Spec/` states the RFCs. This file lists every place the
implementation in `layers/tcp` knowingly does something the RFC text does not
require, or picks one reading of text that allows several. Real peers'
deviations are in `OBSERVED.md`, not here.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away.

Kinds:
- **Departs:** behavior the RFC text does not allow.
- **Adds a limit:** a bound or extra rule the RFC does not state.
- **Chooses:** the RFC leaves the behavior open; this is the option taken.
- **Reads:** the RFC text is ambiguous; this is the reading the spec and the
  implementation share.

## User timeout restarts on progress

- **Does:** the user timeout counts from the last time an ACK moved SND.UNA
  forward, not from when the data was submitted (`stalledSince`, commit
  c9804409a7). A connection that keeps making partial progress is not aborted.
- **RFC 9293 3.9.1.1 (OPEN):** "If data is not successfully delivered to the
  destination within the timeout period, the TCP endpoint will abort the
  connection."
- **Kind:** Departs (weaker than the text).
- **Why:** Linux behaves this way; kept so long transfers on slow paths do not
  abort.
- **Goes away:** yes. To be reverted after the TCP top theorem lands (owner,
  2026-11-24). The R1/R2 half of the same commit is a faithful reading and
  stays.

## Retransmit timer re-armed on every resend of SND.UNA

- **Does:** every resend of the first unacknowledged octet, including a fast
  retransmit, sets the retransmit timer to max(current, now + RTO). The persist
  timer runs only with nothing in flight.
- **RFC 6298 (5.1):** "Every time a packet containing data is sent (including
  a retransmission), if the timer is not running, start it running." (5.3):
  "When an ACK is received that acknowledges new data, restart the
  retransmission timer."
- **Kind:** Chooses (RFC 6298 does not say what a fast retransmit does to a
  running timer).
- **Why:** Linux `tcp_rearm_rto` / `tcp_reset_xmit_timer`; keeps the timer at
  or after the last send of SND.UNA (proof clause
  `retrans_timer_ge_lastSend`).
- **Goes away:** no.

## Reno fast-recovery inflation capped

- **Does:** Reno's window inflation during fast recovery stops at
  LARGEST_WINDOW.
- **RFC 6582 3.2:** "If the partial ACK acknowledges at least one SMSS of new
  data, then add back SMSS bytes to the congestion window. This artificially
  inflates the congestion window..." (no upper bound stated).
- **Kind:** Adds a limit.
- **Why:** Linux `snd_cwnd_clamp`; keeps cwnd representable and is needed for
  the ECN sync clause after a Reno to CUBIC switch (proof clause
  `cwnd_le_largest`).
- **Goes away:** no.

## Congestion state reset on an algorithm change

- **Does:** switching the congestion-control algorithm (Reno and CUBIC)
  resets CUBIC's state.
- **RFC 9438:** says nothing about switching algorithms mid-connection.
- **Kind:** Chooses.
- **Why:** Linux `tcp_reinit_congestion_control`; without it a stale CUBIC
  epoch carries over.
- **Goes away:** no.

## ECN hold: FIN and zero-window probe wait too

- **Does:** after an ECN-Echo with a congestion window of one, new data, a
  FIN and a zero-window probe all wait for the retransmit timer.
- **RFC 3168 6.1.2:** "the sending TCP MUST reset the retransmit timer on
  receiving the ECN-Echo packet when the congestion window is one. The sending
  TCP will then be able to send a new packet only when the retransmit timer
  expires."
- **Kind:** Reads ("a new packet" taken to include a FIN and a probe).
- **Why:** a FIN or probe is a new packet; letting them through would send
  during the hold.
- **Goes away:** no.

## Timestamps on a crossed SYN,ACK

- **Does:** in a simultaneous open where the peer's SYN carried no
  Timestamps option, sending Timestamps on the crossed SYN,ACK is allowed,
  not required.
- **RFC 7323 3.2:** "A TCP MAY send the TSopt in an initial <SYN> segment
  ... and MAY send a TSopt in <SYN,ACK> only if it received a TSopt in the
  initial <SYN> segment for the connection."
- **Kind:** Reads. In a simultaneous open both sides send an initial <SYN>,
  and the text does not say whose SYN it means. The spec takes it as our own
  SYN (spec commit b089f00cb3). If it means the peer's SYN, this entry is a
  departure, and should be reviewed with that in mind.
- **Goes away:** no.

## Recovery deflation counts SACK recovery

- **Does:** the spec's `isRecoveryDeflation` treats a window reduction inside
  SACK-based recovery like one inside NewReno recovery.
- **RFC 6675 / RFC 6937:** describe SACK recovery and its window reduction
  separately from NewReno's deflation.
- **Kind:** Reads (ruling 2026-11-29, spec commit 9a7eb03486).
- **Goes away:** no.

## Initial window counts toward MAX.SND.WND on a passive open

- **Does:** a listener accepting a SYN records the SYN's window in
  MAX.SND.WND, as an active open does.
- **RFC 9293 3.8.6.2.1:** uses Max(SND.WND) for sender silly-window avoidance
  and does not say when it starts.
- **Kind:** Chooses.
- **Why:** Linux `tcp_create_openreq_child`; makes both open paths agree.
- **Goes away:** no.

## A SYN or SYN,ACK with no room to send data is reset

- **Does:** if the peer's MSS leaves no room for any data, the connection is
  reset instead of using a floor (no 48-octet send MSS floor, no 552-octet path
  MTU floor).
- **RFC 9293 MUST-16 / RFC 1191:** set the limits on MSS and path MTU; neither
  says what to do when nothing fits.
- **Kind:** Chooses (ruling 2026-11-29; the earlier Linux-style floors were
  reversed).
- **Goes away:** no.

## A segment that overlaps the receive window is acceptable

- **Does:** a segment with text is acceptable when any octet of it falls in
  the receive window, including one that starts before RCV.NXT and ends past
  RCV.NXT + RCV.WND; the octets outside the window are trimmed and the new
  text kept (`arrive::acceptable`, native `80d0dd7310`).
- **RFC 9293 3.10.7.4, Table 6:** a segment is acceptable if
  "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND or RCV.NXT =< SEG.SEQ+SEG.LEN-1 <
  RCV.NXT+RCV.WND". A segment spanning the whole window has neither end in
  it. The same section processes "the idealized segment that begins at
  RCV.NXT and does not exceed the window".
- **Kind:** Departs.
- **Why:** Linux `tcp_sequence` (net/ipv4/tcp_input.c) drops only a segment
  that ends before RCV.WUP or starts past the window limit. A sender that
  repacketizes a retransmission across the window (smoltcp does) otherwise
  stalls until its next retransmission (DST campaign 2026-11-28, finding N1: 13 s).
- **Goes away:** no.

## An empty segment at the right window edge is acceptable

- **Does:** a zero-length segment with RCV.NXT =< SEG.SEQ =< RCV.NXT +
  RCV.WND is acceptable, the right edge included (native `d18028cb00`).
- **RFC 9293 3.10.7.4, Table 6:** for SEG.LEN = 0 and RCV.WND > 0,
  "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND".
- **Kind:** Departs.
- **Why:** Linux `tcp_sequence` drops only a segment whose start is after
  RCV.NXT plus the window, so a bare ACK at the right edge is processed.
- **Goes away:** no.

## A segment without a timestamp is processed

- **Does:** on a connection that agreed Timestamps, a non-RST segment that
  carries no TSopt is processed; PAWS applies only to segments that carry one
  (native `08515fa62a`).
- **RFC 7323 3.2:** "If a non-<RST> segment is received without a TSopt, a TCP
  SHOULD silently drop the segment."
- **Kind:** Departs (from a SHOULD).
- **Why:** Linux `tcp_validate_incoming` runs the PAWS check only when
  `tp->rx_opt.saw_tstamp` is set, and processes a segment without TSopt.
- **Goes away:** no.

Sources: `.fictionet-comp-work/plans/deferred-work-20261128.md` section 0 and
the 2026-11-29 entries; board rulings of 2026-11-28 and 2026-11-29.
