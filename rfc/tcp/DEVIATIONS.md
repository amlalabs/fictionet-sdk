# Where Fictionet's TCP departs from, or chooses within, the RFCs

The spec in `TcpProtoSpec/` states the RFCs. This file lists every place the
implementation in `crates/layers/tcp` knowingly does something the RFC text does not
require, or picks one reading of text that allows several.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away.

Kinds:
- **Departs:** behavior the RFC text does not allow.
- **Adds a limit:** a bound or extra rule the RFC does not state.
- **Chooses:** the RFC leaves the behavior open; this is the option taken.
- **Reads:** the RFC text is ambiguous; this is the reading the spec and the
  implementation share.

## User timeout restarts on progress

- **Does:** the user timeout counts from when TCP first handed the segment to the
  layer below, or from the last time an ACK moved SND.UNA forward, not from when
  the data was submitted (`rtoStallSince`). A connection that keeps making partial progress is not aborted.
  While the peer's window is closed the timeout counts from the first window
  probe that the peer has not answered.
- **RFC 9293 3.9.1.1 (OPEN):** "If data is not successfully delivered to the
  destination within the timeout period, the TCP endpoint will abort the
  connection."
- **Kind:** Departs (weaker than the text).
- **Why:** Linux behaves this way; kept so long transfers on slow paths do not
  abort. The start differs from Linux for data: Linux counts it from its first
  retransmission (`retrans_stamp`, set in `tcp_retransmit_skb`), and here the time
  in the layer below counts too, as the RFC's words ask. For a SYN both count
  from when it is handed down (`tcp_connect`).
  With a closed window Linux counts from the first probe, answered or not
  (`tcp_probe_timer`, 6.12, by its source, not run), and ends a connection whose
  peer answers every probe. RFC 9293 3.8.6.1 does not let it: "As long as the
  receiving TCP peer continues to send acknowledgments in response to the probe
  segments, the sending TCP peer MUST allow the connection to stay open
  (MUST-37)."
- **Goes away:** yes. Not yet reverted. The
  R1/R2 counting beside it is a faithful reading and stays.

## User timeout of a listener's half-open connection

- **Does:** the user timeout does not end a connection in SYN-RECEIVED from a
  passive OPEN (`relistens`) before its SYN,ACK has been resent
  (`0 < retransmissionTimeouts`): the first expiry of the retransmission timer
  resends the SYN,ACK (`userTimeoutExpiredAt`, `TimeoutCloseOk`). From then on
  the user timeout ends the connection as soon as it has run out, at the
  resend itself if it ran out before, aborting to CLOSED with
  `Report.userTimeout`.
- **RFC 9293 3.10.8:** "For any state if the user timeout expires, flush all
  queues, signal the user \"error: connection aborted due to user timeout\" in
  general and for any outstanding calls, delete the TCB, enter the CLOSED
  state, and return."
- **Kind:** Departs.
- **Why:** with a user timeout shorter than the first retransmission timeout
  (1 s), the connection would end before its SYN,ACK was sent a second time.
  The peer answers the second one also when the connection is gone, and learns
  that from the reset its ACK gets (RFC 9293 3.10.7.1: "An incoming segment
  not containing a RST causes a RST to be sent in response."). Linux resends a request's SYN,ACK whatever `TCP_USER_TIMEOUT`
  says. Shown by `passive_syn_received_user_timeout_waits_for_syn_ack_resend`,
  `passive_syn_received_user_timeout_closes_after_syn_ack_resend`, and
  `passive_syn_received_close_arms_user_timeout`
  (`crates/layers/tcp/tests/suite/connection_setup.rs`).
- **Goes away:** no.

## No user timeout unless one is set

- **Does:** a connection has no user timeout until the application sets one
  (`userTimeoutNow`). Without one, R2 ends a connection whose segments go
  unanswered.
- **RFC 9293 3.9.1.1 (OPEN):** "The present global default is five minutes."
- **Linux:** has none either (`TCP_USER_TIMEOUT` is 0 until it is set).
- **Kind:** Reads (the sentence tells of a default, with no MUST or SHOULD).
- **Why:** as Linux. A connection that gets no answer ends by R2 all the same
  (RFC 9293 3.8.3).
- **Goes away:** no.

## A program cannot set R2

- **Does:** TCP has R2 as a setting of the connection (`TcpSetting::R2Ms`), but
  the socket options (`TcpOptions`) and the C interface do not offer it. R2 stays
  at three minutes. A user timeout longer than that is accepted and does not
  hold: a connection whose segments get no answer ends after about three minutes
  all the same.
- **RFC 9293 3.8.3:** "An application MUST (MUST-21) be able to set the value for
  R2 for a particular connection."
- **Linux:** `TCP_USER_TIMEOUT` takes the place of `tcp_retries2`, shorter or
  longer (6.12, by its source, not run).
- **Kind:** Departs.
- **Why:** this is a fault, not a choice.
- **Goes away:** yes, once a program can set R2 and a longer user timeout holds.
  Not yet done.

## An R2 below R1 takes effect after R1

- **Does:** R1 is three retransmission timeouts and R2 is a time, a setting of
  the connection. When R2 has passed before R1 is reached, the connection
  closes at the first timeout after R1, the fourth (`r2AboveR1`).
- **RFC 9293 3.8.3:** "When the number of transmissions of the same segment
  reaches a threshold R2 greater than R1, close the connection." and "An
  application MUST (MUST-21) be able to set the value for R2 for a particular
  connection."
- **Kind:** Reads (the text does not say what an R2 below R1 does).
- **Why:** (c) has R2 greater than R1, and the negative advice and the report
  owed at R1 come before the close. The user timeout does not wait for R1, so
  an application that gives up sooner sets that. Linux `tcp_write_timeout`
  does not compare the two: a short `TCP_USER_TIMEOUT` closes before
  `tcp_retries1` is reached (6.12, by its source, not run). Shown by
  `r2_set_below_r1_closes_after_r1_plus_one_timeouts`
  (`crates/layers/tcp/tests/suite/user_calls_and_settings.rs`).
- **Goes away:** no.

## The timeouts that count to R1 and R2 take the time of their backoffs

- **Does:** for a data segment in an open window, `n` timeouts that count to R1
  and R2 come no sooner than the backed-off RTOs of all but the first of them
  take, counted from the start of the stall with the smallest RTO
  (`TimeoutCountTakesTime`). It is asked neither of a SYN nor of the probes of a
  closed window.
- **RFC 9293 3.8.3 (a):** "R1 and R2 might be measured in time units or as a
  count of retransmissions (with the current RTO and corresponding backoffs as a
  conversion factor, if needed)."
- **Kind:** Reads ("might" and "if needed" name no bound).
- **Why:** Linux converts the count of a data segment with the smallest RTO
  (`retransmits_timed_out` and `tcp_model_timeout` in `net/ipv4/tcp_timer.c`),
  and uses the count alone for a SYN and for probes. It starts from its first
  retransmission (`retrans_stamp`). Here the stall starts sooner, and an ACK that
  opens the window starts it again but not the timer, so the first timeout has no
  bound of this kind.
- **Goes away:** no.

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

## Early SYN,ACK resend after a duplicate passive SYN

- **Does:** in passive SYN-RECEIVED, a SYN without ACK at IRS can resend
  the original SYN,ACK. Attempts share the 500 ms invalid-ACK spacing. Octets
  and a FIN on that SYN are dropped; the peer sends them again.
- **RFC 9293 3.10.7.4:** without octets the segment is outside the receive
  window and normally gets an empty ACK. With octets its SYN is trimmed off,
  and the rest, having no ACK, is dropped without a reply.
- **Linux:** the same as here (`tcp_check_req`, "Check for pure retransmitted
  SYN").
- **Kind:** Adds a reply.
- **Why:** a lost SYN,ACK otherwise costs a full RTO.
- **Timer:** on the early resend the deadline becomes
  `max(current deadline, send time + RTO)` with the current RTO. The resend
  neither backs off nor takes an RTT sample.
- **Fair runs.** A valid peer ACK that establishes the connection can
  discharge a queued SYN,ACK at the head when the wire history already
  contains our SYN,ACK. Other replies keep their FIFO order. The first
  crossing still requires its physical reply or connection termination. The
  initial window is capped at one SMSS when the repeated SYN,ACK is sent, as
  specified by RFC 5681 section 3.1.
- **ECN reduction history.** The scan records the sent-data offset when a
  SYN,ACK actually repeats our still-unacknowledged SYN at its original
  sequence number. A timer-driven repeat records the same offset. A first
  SYN,ACK, standalone ACK, or blocked send contributes no reduction through
  this rule. A later ECE in the same window does not cut the window again
  (RFC 3168 section 6.1.2).
- **Owed acknowledgments.** The bare ACK sent while a SYN,ACK resend is
  held is at RCV.NXT, so it answers every owed acknowledgment, as any ACK
  does. The SYN,ACK stays owed.
- **Held resend.** When the R2 threshold blocks the resend, the row sends
  nothing, is neither ready nor deferred, and still owes the SYN,ACK until
  the next timeout returns it to LISTEN or a valid SYN,ACK goes out. The
  owed-reply invariant names that state: one owed SYN,ACK, SYN-RECEIVED,
  SND.UNA = SND.NXT = ISS < SND.MAX, R2 reached, and the retransmit timer
  armed (or, at the clock limit where `now + RTO` saturates, the same
  progress clock every other armed row uses).
- **Retransmission timing.** The resend is timed by the owed reply, not by
  a timer expiry: `RetransmitTimingOk` accepts a SYN,ACK at the ISS while
  the log owes one.
- **Goes away:** no.

## An old SYN,ACK opens a passive half-open connection

- **Does:** in passive SYN-RECEIVED, a SYN,ACK that starts at or before IRS,
  acknowledges our SYN, and has text or a FIN that reaches the window has its
  SYN trimmed off. The rest is processed, and its ACK opens the connection on
  that segment.
- **RFC 9293 3.10.7.4:** "One could tailor actual segments to fit this
  assumption by trimming off any portions that lie outside the window
  (including SYN and FIN)", and in SYN-RECEIVED "If SND.UNA < SEG.ACK =<
  SND.NXT, then enter ESTABLISHED state".
- **Linux:** differs (v6.12, read, not run). For one at IRS `tcp_check_req`
  creates the child socket, but `tcp_validate_incoming` answers the segment
  with a challenge ACK and drops it. The connection opens on the next good
  ACK. For one that starts before IRS `tcp_check_req` sends a reset and drops
  the half-open connection.
- **Kind:** Chooses ("could" leaves the trimming open).
- **Why:** the ACK is good, and the processing the RFC describes opens on it.
- **Goes away:** no.

## A port keeps answering SYNs while a connection it accepted is open

- **Does:** with a cookie key (`Tcp::set_cookie_key`, Net's
  `Config::cookie_key`), a SYN that finds no TCB and no record in
  LISTEN is answered with a SYN,ACK and no record, when the port and
  address are covered by the passive OPEN of a record whose connection is
  still open. A record keeps its port from its passive OPEN until it is
  CLOSED (2 MSL after TIME-WAIT, a reset, or ABORT), is released, or opens
  actively. TIME-WAIT counts as open, so a server that closes first keeps
  its port for other peers. The SYN,ACK carries a SYN cookie (RFC 4987
  section 3.6), and the Diffserv field of the listener whose connection
  keeps the port. The peer's ACK of it is seated in the lowest record in
  LISTEN when it arrives, and the connection goes on from there as if that
  record had taken the SYN. Without a cookie key nothing changes.
  A Diffserv field that the program sets for its listener once that
  connection's handshake is done does not reach the cookies: they keep the one
  the port was opened with, or that was set before the handshake was done, for
  as long as only that record keeps the port. In Linux the listener is a
  socket of its own, and the next SYN,ACK has the new field
  (`tcp_v4_send_synack`).
- **RFC 9293 3.10.7.1:** "An incoming segment not containing a RST causes a
  RST to be sent in response."
- **Kind:** Departs.
- **Why:** smoltcp-style servers hold one socket per connection and call
  `listen` on a new socket once one is taken. Without this the port would
  reset every client that arrives while the socket is busy.
- **Goes away:** no.

## Cookie format and life

- **Does:** the cookie is the SYN,ACK's sequence number: a 30-bit SipHash
  tag over both addresses, both ports, the peer's ISN, a 64-bit epoch
  number and the MSS bucket, above two bits that give the bucket. The
  buckets are 536, 1300, 1440 and 1460 octets for IPv4 and 1220, 1420, 1440
  and 8940 for IPv6; the cookie carries the largest not above the peer's
  MSS. An epoch is 60 s. An ACK confirms the cookie in the epoch it was made
  and the next (60 to 120 s), and only if this host sent a cookie SYN,ACK
  less than 120 s before. A SYN whose MSS is below the table's first value
  gets no cookie and takes the CLOSED reset. The cookie key is its own
  secret, separate from the ISN key.
- **RFC 4987 section 3.6:** "The exact mechanism for encoding state into
  the SYN-ACK sequence number can be implementation dependent."
- **Kind:** Chooses.
- **Why:** the record rebuilt from the ACK must never send larger segments
  than the peer allowed.
- **Goes away:** no.

## A cookie SYN,ACK offers window 0 and only MSS

- **Does:** the cookie SYN,ACK has an MSS option and no other: no Window
  Scale, SACK-Permitted or Timestamps, and no ECN. The connection a cookie
  opens uses none of them. The SYN,ACK offers window 0, on every host. The
  record that takes the ACK sends an ACK with its real window at once.
- **RFC 4987 section 3.6:** "The problem with SYN cookies is that commonly
  implemented schemes are incompatible with some TCP options, if the cookie
  generation scheme does not consider them."
- **Kind:** Chooses.
- **Why:** a cookie is sent only when no record can take text. With window 0
  a conforming peer sends only segments at SEG.SEQ = IRS+1 before it is
  seated (a bare ACK, a window probe or a FIN), and each one confirms the
  cookie, so none is reset. The record that takes it accepts the ACK under
  the zero-window allowance (RFC 9293 3.10.7.4) and leaves any octet or FIN
  for the peer to send again once it sees the window. The cost is one window
  update before data when a record was already free.
- **Goes away:** no.

## A cookie's initial sequence number is not clock-driven

- **Does:** a connection opened from a cookie has the cookie as its ISS.
- **RFC 9293 3.4.1:** "A TCP implementation MUST use the above type of
  "clock" for clock-driven selection of initial sequence numbers (MUST-8)".
- **Kind:** Departs.
- **Why:** the ISS carries the cookie; it is how the host knows the ACK
  without keeping the SYN.
- **Goes away:** no.

## No RTT sample from a cookie handshake

- **Does:** a connection opened from a cookie takes no RTT sample from its
  SYN,ACK.
- **RFC 6298 section 3:** "TCP MUST take at least one RTT measurement per
  RTT (unless that is not possible per Karn's algorithm)."
- **Kind:** Departs.
- **Why:** the host keeps nothing per cookie, so the SYN,ACK's send time is
  not known when the ACK arrives.
- **Goes away:** no.

## A valid cookie ACK with no record in LISTEN is dropped

- **Does:** an ACK that confirms a cookie while no record is in LISTEN for
  it gets no reply and changes nothing.
- **RFC 9293 3.10.7.1:** "An incoming segment not containing a RST causes a
  RST to be sent in response."
- **Kind:** Departs (omits a reply).
- **Why:** the peer holds a connection it rightly believes is open. It sends
  again (a window probe, its FIN or its ACK) and is seated when the
  application listens again. A reset would end that connection.
- **Goes away:** no.

## No reset for a segment that comes while the queue of resets is full

- **Does:** the host keeps the resets it owes in a queue of fixed size
  (`resets` in `memory::Config`; Net sets it to TCP's `RESETS`, 4) until the
  layer below takes them. A SYN,ACK with a cookie waits in the same queue.
  While it is full, some segments are not taken (`Arrived::Untaken`): they
  are lost, as if lost on the way, and nothing is sent for them. These are a
  segment for which there is no connection and no listener (one with RST too,
  which gets no reply anyway), one that a listener or a connection in
  SYN-SENT or SYN-RECEIVED would answer with a reset, and a SYN that would
  get a cookie. A SYN without ACK is not taken either while resets are owed
  for its own pair and the queue has no place for all of them: they were due
  before it came (ABORT, 3.10.5), and an answer that left first would open a
  connection that they may end. Every other segment is taken: one of a connection past
  SYN-RECEIVED always, unless a timer has just ended that connection. A peer
  that sends again gets its reset then, if the queue has a place; one that
  does not send again gets none. The rules allow this by name (`controlOnly`
  in `RfcFormTcpCalls.lean`).
- **RFC 9293 3.10.7.1:** "An incoming segment not containing a RST causes a
  RST to be sent in response."
- **Linux:** differs (v6.12, read, not run). `tcp_v4_rcv` and `tcp_v6_rcv`
  send the reset while they handle the segment (`tcp_v4_send_reset`,
  `tcp_v6_send_reset`), so there is no queue of them that can be full. A reset
  for which there is no memory or no route is not sent, and not tried again
  (`ip_send_unicast_reply`, `tcp_v6_send_response`).
- **Kind:** Departs (omits a reply).
- **Why:** a reset waits here until the layer below asks for a segment, and
  the queue is memory the caller gives, which does not grow. Not taking the
  new segment keeps the resets already owed.
- **Goes away:** no.

## No active OPEN for a pair whose cookie SYN,ACK has not left

- **Does:** while a SYN,ACK with a cookie for a pair waits in the queue of
  resets, an active OPEN of that pair is refused with "connection already
  exists" (`Tcp::cookie_waits`). `connect` then takes the next port when it
  drew the port, and answers `InvalidState` when the program named it. Once
  the SYN,ACK has left, the same call opens. A reset that waits for the pair
  leaves before the new SYN; the OPEN is refused, for room, only if the queue
  has no place for it.
- **RFC 9293 3.10.1 (CLOSED):** the errors of an active OPEN name no segment
  of the host that has not left.
- **Kind:** Departs. No rule of an RFC asks for this refusal.
- **Why:** the SYN,ACK would leave after the OPEN, with an initial sequence
  number that is not the new connection's. It needs a cookie key, and an OPEN
  from the listening port to the peer whose SYN was just answered.
- **Goes away:** not decided.

## A first segment waits for the replies owed when its connection opened

- **Does:** the replies TCP owes to no connection and the segments of its
  connections go in turn. The first segment of a connection, opened by a SYN, an
  active OPEN or a cookie, also waits until every reply that was owed between
  the same two sockets when it opened has left. A reply that comes to be owed
  later does not hold it back. Neither does one that IP or the link puts off in
  the same poll, for example since its router does not answer. That one
  can reach the peer after the new SYN. It then ends the new connection there if
  its number is the one the peer expects next or, at a peer without RFC 5961,
  anywhere in its window: the SYN is sent again, or a connection that was open
  already is reset, and the program has to open it again.
- **RFC 9293 3.10.1 (CLOSED):** "A SYN segment of the form <SEQ=ISS><CTL=SYN> is
  sent." It says nothing of segments that wait to be sent.
- **Linux:** promises no such order (v6.12, read, not run). A reset goes to the
  device's queue while the segment it answers is handled
  (`tcp_v4_send_reset`, `tcp_v6_send_reset`), and the SYN of a later `connect`
  goes there after it. With `pfifo_fast`, the kernel's default, both leave in
  that order if their priority is the same. With `fq_codel` they are in general
  in two flows: the SYN has the hash of its socket (`sk_set_txhash`), and the
  reset has none of its own or that of the connection it is for. So the SYN can
  leave first when the flow of the reset has more waiting.
- **Kind:** Chooses.
- **Why:** a reset that answers a segment of before the connection, sent after
  its first segment, could end the new connection at the peer. A router that does
  not answer must not stop a connection that goes by another one.
- **Goes away:** no.

## A SYN from an IPv4-mapped source opens nothing

- **Does:** a listener silently drops a SYN without ACK, RST or FIN from an
  IPv4-mapped IPv6 source (`::ffff:0:0/96`). A port that a live connection
  keeps open also sends no cookie for it (`mapped_peer`, `mapped_source`),
  and a TIME-WAIT record does not hand such a SYN off to a listener
  (`may_hand_off_time_wait`).
  An ACK from such a source opens nothing either, even if it confirms a
  cookie: a listener answers it with the reset of RFC 9293 section 3.10.7.2.
- **RFC 9293 section 3.10.7.2:** a listener normally answers a SYN with a
  SYN,ACK. RFC 4291 section 2.5.5.2 defines mapped addresses without
  specifying how TCP handles such a source.
- **Kind:** Departs.
- **Why:** a mapped address represents an IPv4 peer. Linux 6.12 rejects
  such a source on the IPv6 wire in `tcp_v6_conn_request`, before
  `tcp_conn_request` decides whether to send a cookie. For the ACK this is
  stricter than Linux, whose `cookie_v6_check` does not test the source.
- **Goes away:** no.

## A SYN for a pair in TIME-WAIT gets no cookie

- **Does:** a SYN whose pair has a record in TIME-WAIT goes to that record,
  exactly as without a cookie key: the record hands it to a record in
  LISTEN (see "A fresh SYN in TIME-WAIT is handed to a listener without
  restoration") or answers it itself, with an ACK. Only when 2 MSL have
  passed and the record is CLOSED can the pair get a cookie.
- **RFC 9293 3.6.1:** "it MAY accept a new SYN from the remote TCP endpoint
  to reopen the connection directly from TIME-WAIT state (MAY-2), if it: (1)
  assigns its initial sequence number for the new connection to be larger
  than the largest sequence number it used on the previous connection
  incarnation, and (2) returns to TIME-WAIT state if the SYN turns out to
  be an old duplicate."
- **Kind:** Chooses.
- **Why:** a cookie can give neither: its ISS is a keyed tag, and a cookie
  connection has no TIME-WAIT record to return to.
- **Goes away:** no.

## Limits of a port kept by cookies

- **Does:** these follow from keeping nothing per cookie:
  - A client whose protocol waits for the server to speak first (SMTP,
    SSH) sends only its ACK. If no record is in LISTEN when it arrives it is
    dropped, the client never sends again, and it is never seated. Such a
    server needs a socket in LISTEN when the ACK arrives: a pool of two or
    more listening sockets.
  - A copy of a cookie ACK that arrives within the cookie's life, after
    its connection is gone and while a record is in LISTEN, opens the
    connection again. This is the known replay property of SYN cookies. A
    record in TIME-WAIT for the pair takes the copy instead.
  - The port is kept while a connection it accepted is open, through
    TIME-WAIT. Once the last such record is CLOSED, released or aborted, a
    waiting client's next segment draws the CLOSED reset unless a record is
    in LISTEN; that includes a probe in the same poll in which the last
    connection ended, before the application's `listen`.
  - A client that ignores window 0 and sends more than one segment before
    it is seated has the later ones reset: only a segment at IRS+1 can be
    checked against the cookie.
- **RFC 4987 section 3.6:** "Another problem with SYN cookies is for
  applications where the first application data is sent by the passive
  host."
- **Kind:** Chooses.
- **Why:** the alternative is a record per waiting client, which is the
  backlog the cookie exists to avoid.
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

## Text the layer below puts off begins transmission when it is first given

- **Does:** new text after an idle time longer than the RTO lowers cwnd to the
  initial window when it is first given to the layer below
  (`restart_after_idle`). If that layer answers `Sending::Later`, cwnd is not
  lowered again when the same text is given again, even when it goes
  more than an RTO after the last text on the wire.
- **RFC 5681 4.1:** "a TCP SHOULD set cwnd to no more than RW before beginning
  transmission if the TCP has not sent data in an interval exceeding the
  retransmission timeout."
- **Kind:** Departs (from a SHOULD). `IdleRestartOk`, a part of
  `EndpointRecommended`, reads the rule at the moment text goes on the wire;
  `EndpointRecommended` is not proved.
- **Why:** a device that is full for longer than the RTO says nothing about
  the path. Linux checks when the program writes
  (`tcp_slow_start_after_idle_check`), not when a full queue takes the text.
  Shown by `a_poll_of_a_full_device_does_not_lower_the_congestion_window`
  (`crates/net/tests/suite/tcp_full_polls.rs`).
- **Goes away:** no.

## ECN hold: a FIN waits too

- **Does:** after an ECN-Echo with a congestion window of one, new data and
  a FIN wait for the retransmit timer. The probe of a closed window does not
  wait: it is an empty segment at SND.UNA - 1 and carries nothing new (see "A
  closed window is probed with an empty segment").
- **RFC 3168 6.1.2:** "the sending TCP MUST reset the retransmit timer on
  receiving the ECN-Echo packet when the congestion window is one. The sending
  TCP will then be able to send a new packet only when the retransmit timer
  expires."
- **Kind:** Reads ("a new packet" taken to include a FIN, and not an empty
  segment).
- **Why:** a FIN is a new packet; letting it through would send during the
  hold. An empty segment (an acknowledgment, a keep-alive or the probe) takes
  no sequence number and carries no data.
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
  SYN. If it means the peer's SYN, this entry is a
  departure, and should be reviewed with that in mind.
- **Goes away:** no.

## Window Scale on a crossed SYN,ACK is not taken

- **Does:** in a simultaneous open, a Window Scale option on the peer's
  crossed SYN,ACK is not taken. The peer's initial SYN decides scaling, as it
  decides Timestamps. A SYN,ACK this end sends carries Window Scale only if
  the peer's initial SYN did.
- **RFC 7323 2.2:** "both sides MUST send Window Scale options in their <SYN>
  segments to enable window scaling". RFC 7323 counts a <SYN,ACK> as a <SYN>
  segment, and in a simultaneous open each side sends two.
- **Kind:** Chooses. Where one side's SYN segments disagree about the option,
  the RFC leaves open which one the other side acts on. The spec's `AgreedOk`
  takes the peer's initial SYN: when only the crossed SYN,ACK carried Window
  Scale, both shifts are zero.
- **Why:** Linux `tcp_parse_options` reads Window Scale only from a SYN taken
  before the connection is synchronized (tcp_input.c, `th->syn && !estab`);
  the crossed SYN,ACK reaches it in SYN_RECV through `tcp_fast_parse_options`.
  One rule for Timestamps and Window Scale.
- **Goes away:** no.

## Recovery deflation counts SACK recovery

- **Does:** the spec's `isRecoveryDeflation` treats a window reduction inside
  SACK-based recovery like one inside NewReno recovery.
- **RFC 6675 / RFC 6937:** describe SACK recovery and its window reduction
  separately from NewReno's deflation.
- **Kind:** Reads.
- **Goes away:** no.

## Slow start grows by at most one segment for each ACK

- **Does:** HyStart++'s limit L is 1: an ACK of N new octets adds min(N, SMSS)
  to cwnd in slow start, and a quarter of that in Conservative Slow Start
  (`SlowStartOk`, `cssIncrease`).
- **RFC 9406 4.3:** "L = infinity if paced, L = 8 if non-paced", and "An
  implementation MAY tune them for different network characteristics." We do not
  pace. **RFC 5681 3.1:** "During slow start, a TCP increments cwnd by at most
  SMSS bytes for each ACK received that cumulatively acknowledges new data."
- **Linux:** adds all that the ACK covers, up to ssthresh (`tcp_slow_start`).
- **Kind:** Chooses.
- **Why:** with L = 8, a CUBIC transfer at 1 Gbit/s with a round trip of 1 ms and
  a queue of 84 packets fell from 849 to 12 Mbit/s in our benchmark, in stalls
  that each ended with the retransmission timer. On most clean paths we measured,
  L = 8 is the faster one.
- **Goes away:** yes, once a faster growth no longer brings such stalls. Not yet
  done.

## CUBIC updates its Reno-friendly estimate on advancing ACKs

- **Does** In congestion avoidance, CUBIC updates its Reno-friendly
  estimate, `W_est`, using the number of newly acknowledged octets. When
  the estimate is larger than the CUBIC curve, the congestion window can
  grow to that estimate.
- **RFC 9438 section 4.3** Describes updating the Reno-friendly estimate
  from each advancing ACK and using it as the window in that region.
- **Kind** Reads.
- **Why** A cumulative ACK contributes all the octets it acknowledges,
  including when the peer sends fewer ACKs.
- **Goes away** No.

## CUBIC's application-limited time begins at the first limited ACK

- **Does:** CUBIC leaves the time from the first application-limited ACK to the
  next ACK that is not application-limited out of `t`, also while data is in
  flight (the next entry has the one exception). The time before that first
  ACK, up to a round trip after the last ACK that was not application-limited
  in a steady flow, counts.
- **RFC 9438 section 4.2:** "The elapsed time _t_ in Figure 1 MUST NOT include
  periods during which _cwnd_ has not been updated due to application-limited
  behavior". It does not say when such a period begins.
- **Kind:** Reads.
- **Why:** that ACK is the first sign the sender has of the limit. Linux 6.12
  (`cubictcp_cwnd_event` in `net/ipv4/tcp_cubic.c`; read, not run) moves
  `epoch_start` only when it sends with nothing in flight, by the time since
  its last send, so it counts limited time with data in flight in `t`. The
  RFC's MUST leaves that time out too.
- **Goes away:** no.

## Initial window counts toward MAX.SND.WND on a passive open

- **Does:** a listener accepting a SYN records the SYN's window in
  MAX.SND.WND, as an active open does.
- **RFC 9293 3.8.6.2.1:** uses Max(SND.WND) for sender silly-window avoidance
  and does not say when it starts.
- **Kind:** Chooses.
- **Why:** Linux `tcp_create_openreq_child`; makes both open paths agree.
- **Goes away:** no.

## An ACK below the first octet sent is not acceptable

- **Does:** once our SYN is acknowledged, the lower bound for an incoming ACK
  is SND.UNA minus the smaller of MAX.SND.WND and the sequence positions
  acknowledged after the SYN, so never below ISS + 1. An ACK below it is
  answered with an ACK and the segment dropped. Duplicate ACKs for data that
  was sent and acknowledged are still accepted. In SYN-RECEIVED the bound is
  SND.UNA - MAX.SND.WND: an ACK from there up to SND.UNA is answered with a
  reset, and one below the bound or above SND.NXT with an ACK (`ackAction`).
  The states after a CLOSE in SYN-RECEIVED have the next entry.
- **RFC 5961 5.2:** uses `SND.UNA - MAX.SND.WND` as the lower bound.
- **Kind:** Adds a limit.
- **Why:** Linux `tcp_ack` caps the backward ACK window by the octets already
  acknowledged ("do not accept ACK for bytes we never sent"), so the initial
  window cannot admit an ACK of octets this end never sent.
- **Goes away:** no, but for the ACK that answers in SYN-RECEIVED. RFC 9293
  3.5.2 asks for a reset there when "the incoming segment acknowledges something
  not yet sent", and Linux sends one (`tcp_check_req`). Every ACK that does not
  cover our SYN, or is above SND.NXT, is to be answered with a reset. Not yet
  done.

## After a CLOSE in SYN-RECEIVED, an ACK that does not cover our SYN is refused

- **Does:** a CLOSE in SYN-RECEIVED sends the FIN before our SYN is
  acknowledged (RFC 9293 3.10.4). In the states after it, until the SYN is
  acknowledged, the lower bound for an incoming ACK is ISS + 1. An ACK below
  it, SEG.ACK = ISS included, is answered with an ACK and the segment dropped.
- **RFC 9293 3.10.7.4 and RFC 5961 5.2:** SEG.ACK = SND.UNA = ISS is inside
  the acceptable range, and FIN-WAIT-1 takes the text of the segment.
- **Linux:** `tcp_ack` accepts SEG.ACK = SND.UNA there too.
- **Kind:** Adds a limit. It is our own, stricter than the RFC and than Linux.
- **Why:** otherwise a program can read two connections as one stream. The
  peer's end of this connection has had our SYN and acknowledges at least
  ISS + 1, so a segment with SEG.ACK = ISS is of another connection. In a run
  300 octets of an earlier connection were read that way. Our SYN,ACK then
  went again with the new RCV.NXT, a later connection of the peer took it as
  the answer to its own SYN, and 5 octets of that connection were read as the
  next ones of the same stream.
- **Goes away:** no.

## A listener discards a SYN that also carries FIN

- **Does:** when `LocalConfig.dropListenSynFin` is enabled, a segment in
  LISTEN carrying both SYN and FIN that reaches the SYN check (no RST and no
  ACK) is silently discarded without opening a connection or sending a reset,
  including when its MSS leaves no send room. Earlier RST and ACK checks
  still run first.
- **RFC 9293 3.10.7.2:** describes processing of a SYN in LISTEN without
  excluding segments that also carry FIN.
- **Kind:** Adds a limit.
- **Why:** matches the Linux LISTEN input check (`tcp_rcv_state_process`,
  `TCP_LISTEN`).
- **Goes away:** no.

## After a CLOSE, SYN-RECEIVED does not go back to LISTEN

- **Does:** when a reset, the R2 timeout or a hard ICMP error ends a connection
  in SYN-RECEIVED that came from a passive OPEN, it goes back to LISTEN only if
  the user has not called CLOSE (`relistens`). After a CLOSE it is ended like an
  actively opened one: CLOSED, and the user is told. A SYN in its window gets a
  challenge ACK.
- **RFC 9293 3.10.7.4:** "If this connection was initiated with a passive OPEN
  (i.e., came from the LISTEN state), then return this connection to LISTEN state
  and return."
- **Linux:** has no such case. The listener is a socket of its own, and a program
  is given a connection only when its handshake is done.
- **Kind:** Departs.
- **Why:** after the CLOSE no user is left to take a connection on the port. In a
  run the peer's next SYN made a connection on the closed socket, which stayed in
  CLOSE-WAIT for good. Shown by
  `passive_syn_received_reset_after_close_closes`,
  `passive_syn_received_syn_after_close_is_challenged` and
  `passive_syn_received_r2_after_close_closes`
  (`crates/layers/tcp/tests/suite/connection_setup.rs`).
- **Goes away:** no.

## Send MSS floor of 48

- **Does:** a peer's MSS option below 48 is taken as 48 (`MIN_SEND_MSS`,
  `floored_send_mss`; spec `minSendMss`, `flooredMss`, `SendMss`), on a
  SYN, a SYN,ACK, a crossing SYN, a SYN to a listener and a cookie
  confirmation alike. The Timestamps option, when used, comes out of the
  48 (36 octets of data), as Linux subtracts it after the floor. So a
  segment may carry up to 48 octets (with its options counted as RFC 9293
  section 3.7.1 counts them) to a peer that offered less. A path never
  sets so small an MSS: an IPv4 MTU reported below 552 is taken as 552,
  as IP keeps the path (Linux `net.ipv4.route.min_pmtu`;
  `icmp::floored_path_mss`, a path MSS of at least 512; the spec records
  each reduction of MMS_S no lower than 532, `flooredLimit` in
  `IcmpError.pathMtuFeedback` and `IcmpPathMtuOk`; rfc/ip/DEVIATIONS.md,
  "IPv4 path MTU floor of 552"), and IPv6's minimum link MTU of 1280 (RFC
  8200 section 5) leaves 1220. Only this end's own device MTU can set a
  smaller send MSS: a limit that IP names when it refuses a segment as too
  long for the device is followed down to 48 octets of segment with its
  header (a send MSS of 28 before options, what the smallest IPv4 device,
  68 octets, leaves; `MIN_DEVICE_MSS`, `leastDeviceMss`, `lowersPath`). A
  smaller limit is not followed, and the segment stays refused: IP names
  none, but a transport carried in UDP over a device of 68 to 75 octets is
  told 40 to 47.
- **RFC 9293 section 3.7.1:** "The maximum size of a segment that a TCP
  endpoint really sends, the "effective send MSS", MUST be the smaller
  (MUST-16) of the send MSS ... and the largest transmission size
  permitted by the IP layer", `Eff.snd.MSS = min(SendMSS+20, MMS_S) -
  TCPhdrsize - IPoptionsize`, with SendMSS "the MSS value received from
  the remote host". No floor.
- **Kind:** Departs (sends larger segments than MUST-16 allows when a
  peer or a path asks for fewer than 48 octets).
- **Why:** a peer offering an MSS of 1 makes every octet a segment: the
  sender's CPU and memory per byte sent rise forty-fold or more, and the
  bound on moves at one time grows with the octets in flight rather than
  the segments. Linux applies `tcp_min_snd_mss`, default 48, to limit
  this resource use. Its `__tcp_mtu_to_mss` leaves room for every TCP
  option and eight bytes of data.
- **Goes away:** no.

## A SYN or SYN,ACK with no room to send data is reset

- **Does:** if the connection would have no room for any data, it is reset.
  With the send MSS floor (above) a peer's MSS option always leaves room;
  only this end's own device MTU can leave none (a local MSS at or below
  the options every segment carries). A TIME-WAIT connection keeps its
  tuple when the selected listener has no send room. The SYN retains the
  freshness decision made with the listener's Timestamp offer. The donor
  applies its own receive checks and sends its ordinary TIME-WAIT ACK when
  those checks allow it.
- **RFC 9293 MUST-16 / RFC 1191:** set the limits on MSS and path MTU; neither
  says what to do when nothing fits.
- **Kind:** Chooses.
- **Goes away:** no.

## A TIME-WAIT donor checks for negotiated Timestamps before answering a SYN

- **Does:** on the TIME-WAIT receive path for a bare SYN eligible for
  handoff, a donor that negotiated Timestamps discards a SYN missing that
  option. This applies whenever the donor keeps the connection.
- **RFC 7323 section 3.2:** a connection that negotiated Timestamps should
  silently discard segments missing the option, aside from RST.
- **Kind:** Chooses.
- **Goes away:** no.

## Octets past a kept FIN are not held and not reported

- **Does:** after an out-of-order FIN is kept, text at or past the FIN's
  sequence number is not held, and the first SACK block of the ACK it draws
  need not report it. `sackTrigger` counts only the octets the receive rule
  accepts: in the window and before the kept FIN.
- **RFC 2018 4:** "The first SACK block (i.e., the one immediately following
  the kind and length fields in the option) MUST specify the contiguous block
  of data containing the segment which triggered this ACK". **RFC 2018 8:**
  "The first SACK block MUST reflect the newest segment.  Even if the newest
  segment is going to be discarded". **RFC 9293 3.10.7.4:** after a FIN, subsequent text cannot
  extend the stream.
- **Kind:** Reads ("the segment which triggered this ACK" taken as the octets
  the receive rule accepts). If section 8 is read to cover octets past a kept
  FIN, this entry is a departure, and should be reviewed with that in mind.
- **Why:** no conforming peer sends text past its own FIN; Linux holds such
  text and then drops it when the FIN is taken (`tcp_fin`, tcp_input.c
  5017-5022).
- **Goes away:** no.

## SACK blocks are sent once the peer's SYN is processed

- **Does:** a non-SYN ACK carries SACK blocks whenever SACK was permitted and
  a run is held, including FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED while
  our SYN is unacknowledged. `SendRules` and `SackFullOk` read `synced` (the
  peer's SYN processed) where they read `established`
  (`crates/layers/tcp/tests/suite/sack_blocks_before_established.rs`).
- **RFC 2018 2:** "The other is the SACK option itself, which may be sent over
  an established connection once permission has been given by
  SACK-permitted." **RFC 2018 3:** "The SACK option is to be used to convey
  extended acknowledgment information from the receiver to the sender over
  an established TCP connection."
- **Kind:** Reads ("established connection" taken as: the SYN exchange has
  given the permission). If the word is read as "our SYN acknowledged", this
  entry is a departure, and should be reviewed with that in mind.
- **Why:** Linux `tcp_established_options` (tcp_output.c 973, 1017-1018) adds
  blocks to every non-SYN segment in every state; the block tells the peer
  which part of its text arrived, so it resends the hole and not the run.
- **Goes away:** no.

## Non-RST segments missing TSopt are accepted without updating TS.Recent

- **Does:** once Timestamps are negotiated, a non-RST segment arriving without
  a TSopt is processed through the normal sequence and window acceptability
  checks without updating `TS.Recent` or its recording clock. PAWS continues
  to check every segment carrying a Timestamps option, and this side continues
  to send TSopt on every non-RST segment.
- **RFC 7323 3.2:** "If a non-<RST> segment is received without a TSopt, a TCP
  SHOULD silently drop the segment. A TCP MUST NOT abort a TCP connection
  because any segment lacks an expected TSopt." Section 3.2 notes the
  integrity tradeoff: accepting a non-RST segment without TSopt foregoes PAWS
  protection for that segment, so a delayed old duplicate stripped of its
  TSopt could pass the sequence check on high-speed paths where sequence
  numbers wrap quickly.
- **Kind:** Departs (SHOULD; `ValidTrace` and `EndpointTrace` permit accepting
  a missing-TSopt segment through `rxEffect`/`paws` without updating
  `TS.Recent`, while canonical `RecommendedTrace` retains `MissingTsDropOk`).
- **Why:** middleboxes and proxies that strip TSopt from non-SYN segments
  cause stalls and FIN-WAIT-1 hangs when every stripped segment is silently
  dropped; Linux accepts segments missing TSopt without updating `TS.Recent`.
- **Goes away:** no.

## RTT measured from this end's clock for data sent once even with Timestamps agreed

- **Does:** when Timestamps were agreed, an advancing ACK of the segment
  Karn's measurement times (sent once) takes the RTT sample from this end's own
  clock instead of the echoed TSecr; only otherwise does the echoed TSecr supply
  the sample (`arrive::Conn::sample_from_ack`, `output::Conn::sent_karn`).
- **RFC 7323 4.1:** "A TSecr value received in a segment MAY be used to update
  the averaged RTT measurement only if the segment advances the left edge of the
  send window, i.e., SND.UNA is increased." **RFC 6298 3:** "A TCP
  implementation MUST take at least one RTT measurement per RTT (unless that is
  not possible per Karn's algorithm)."
- **Kind:** Chooses (RFC 7323 permits using TSecr and RFC 6298 requires one RTT
  measurement per RTT from either Karn's timer or TSecr; `RttSamplesOk` accepts
  either an own-clock Karn sample or the TSecr sample).
- **Why:** broken middleboxes or peers may set TSecr to arbitrary stale values;
  Linux `tcp_ack_update_rtt` prefers its own clock over TSecr for data sent
  once so one stale echo cannot inflate the RTO to its 60 s ceiling.
- **Goes away:** no.

## After a retransmission some small packets give no RTT measurement

- **Does:** after a retransmission the host measures the RTT of data sent once
  from a table of the packets in flight, which has one place for each group of
  adjacent packets of one length sent in the same millisecond, and
  SND.BUF / 17 + 2 places (`flight::flight_runs_for` gives two runs for each).
  When packets of 16 octets or less need more places than there are, one of
  them without a place gives no measurement when its ACK comes. A longer packet
  takes the place of a small one. A row made by `Conn::closed` has no table and
  measures nothing from its own clock after a retransmission; `Net` always
  gives one. With Timestamps agreed the echoed time is used where the table
  gives none.
- **RFC 6298 3:** "A TCP implementation MUST take at least one RTT measurement
  per RTT (unless that is not possible per Karn's algorithm)."
- **Kind:** Adds a limit. `RttPerRttOk` does not ask for these measurements: it
  owes none for a segment when a retransmission came between it and its ACK
  (`RttSamplingPossible`). Without a retransmission every measurement is taken
  as before, whatever the table holds.
- **Why:** ours. The table is fixed memory, and its size is enough for every
  packet that a smaller path MTU can make too large. Linux keeps the send time
  with each packet in its queue (`tcp_clean_rtx_queue`) and has no such limit.
- **Goes away:** no.

## A segment that overlaps the receive window is acceptable

- **Does:** a nonempty segment is acceptable when any octet of it falls in the
  receive window, including one that starts before RCV.NXT and ends at or past
  RCV.NXT + RCV.WND; the octets outside the window are trimmed and the new text
  kept (`LocalConfig.acceptWindowOverlap`).
- **RFC 9293 3.10.7.4, Table 6:** a nonempty segment is acceptable if
  "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND or RCV.NXT =< SEG.SEQ+SEG.LEN-1 <
  RCV.NXT+RCV.WND". A segment spanning the whole receive window has neither end
  in it. The same section processes "the idealized segment that begins at
  RCV.NXT and does not exceed the window".
- **Kind:** Departs.
- **Why:** Linux 6.12 `tcp_sequence` drops only a segment that ends before
  RCV.WUP or starts past the window limit. Linux 7.3 also drops one whose text
  ends past the limit while octets wait unread (both by their source, not run);
  we take what fits, whether octets wait or not. Fictionet requires nonempty
  text to reach RCV.NXT and start before the right edge. A sender that repacketizes a retransmission
  across the window otherwise stalls until its next retransmission timeout.
- **Goes away:** no.

## An empty segment at the right window edge is acceptable

- **Does:** a zero-length segment with RCV.NXT =< SEG.SEQ =< RCV.NXT + RCV.WND
  is acceptable even when RCV.WND > 0, the right edge included
  (`LocalConfig.acceptRightEdgeEmpty`). At RCV.WND = 0 only SEG.SEQ = RCV.NXT
  is acceptable.
- **RFC 9293 3.10.7.4, Table 6:** for SEG.LEN = 0 and RCV.WND > 0,
  "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND".
- **Kind:** Departs.
- **Why:** Linux `tcp_sequence` drops only a segment whose start is after
  RCV.NXT plus the window, so a bare ACK from a peer that has filled our
  receive window is processed rather than dropped.
- **Goes away:** no.

## An ACK one past a closed window has its ACK field read

- **Does:** while RCV.WND is 0, a segment without SYN or RST that carries an
  ACK at SEG.SEQ = RCV.NXT + 1 is not acceptable, but its ACK field is
  processed, as at RCV.NXT (`zeroWindowAllowed`). Its text and FIN are not
  taken, and an ACK answers it.
- **RFC 9293 3.10.7.4:** "If the RCV.WND is zero, no segments will be
  acceptable, but special allowance should be made to accept valid ACKs, URGs,
  and RSTs."
- **Kind:** Reads (the text does not say at which SEG.SEQ an ACK is valid).
- **Why:** a peer whose window probe of one octet we refused has SND.NXT =
  RCV.NXT + 1 and sends its ACKs there. Without them we would send again text
  the peer has. Linux does not read them: `tcp_sequence` drops the segment and
  an ACK answers it (6.12, by its source, not run). Shown by
  `zero_length_ack_outside_a_zero_window_owes_ack`
  (`crates/layers/tcp/tests/suite/cold_path_regressions.rs`).
- **Goes away:** no.

## An empty segment into a closed window goes at SND.UNA

- **Does:** while the peer's window is 0, an acknowledgment alone and the
  reset of an ABORT carry SEG.SEQ = SND.UNA (`emptySeq`), also with a FIN or
  text sent before the window closed still outstanding. With the window open
  they carry SND.NXT. The probe of the closed window and a keep-alive go at
  SND.UNA - 1 instead (`keepAliveForm`; see "A closed window is probed with an
  empty segment").
- **RFC 9293 3.10.7.4 and 3.10.5:** "<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>" and
  "<SEQ=SND.NXT><CTL=RST>".
- **Kind:** Departs (neither form is a MUST).
- **Why:** RFC 9293 3.4 accepts a segment of length 0 in a window of 0 only at
  "SEG.SEQ = RCV.NXT". The peer that refused a probe has RCV.NXT = SND.UNA, so
  at SND.NXT it would drop our acknowledgment and send again text we hold.
  Linux `tcp_acceptable_seq` avoids the same drop in another way: SND.NXT when
  it is in the window or less than one unit of the window scale past it, and
  otherwise the window's right edge.
- **Goes away:** no.

## A closed window is probed with an empty segment

- **Does:** while text or the FIN waits on a closed send window and nothing
  is outstanding, the probe is an empty segment at SND.UNA - 1
  (`isWindowProbe`). It takes no octet, so nothing new becomes outstanding and
  no octet the peer refused is left to send again. Its timer (`probeExpired`)
  first runs one RTO and doubles up to the RTO's ceiling (SHLD-29, SHLD-30).
  R1, R2 and the user timeout count the unanswered probes as they count
  retransmissions, from the time the first one went or was put off by the
  layer below (`windowProbes`); while the peer answers them the connection
  stays open (MUST-37). Text or a FIN sent before the window closed is still
  sent again by the retransmission timer. Keep-alives wait while text or a
  FIN waits on the closed window, and the first FIN waits for an open window.
- **RFC 9293 3.8.6.1:** "The sending TCP peer must regularly transmit at least
  one octet of new data (if available), or retransmit to the receiving TCP
  peer even if the send window is zero, in order to "probe" the window."
- **Kind:** Departs.
- **Why:** the empty segment lies below the peer's window, so the peer answers
  it with an ACK that carries its window (RFC 9293 3.10.7.4: "If an incoming
  segment is not acceptable, an acknowledgment should be sent in reply"), as
  it would answer an octet it refuses. Linux sends the same empty probe
  (`tcp_xmit_probe_skb`, SEG.SEQ = SND.UNA - 1). Our receivers, Linux, smoltcp
  and lwIP answer it with their window, and a lost window update is recovered
  by the next probe.
- **Goes away:** no.

## SYN-SENT rejects acknowledgments with an unsent timestamp echo

- **Does:** in SYN-SENT, an ACK carrying a nonzero timestamp echo outside the
  timestamps sent since the opening SYN is answered with a reset (or silently
  dropped when RST is set), leaving the connection in SYN-SENT. Enabled in the
  specification via `LocalConfig.checkSynSentTsEcho`.
- **RFC 7323 4.1:** specifies the timestamp echo. **RFC 9293 3.10.7.3:** gives
  the SYN-SENT acknowledgment checks.
- **Kind:** Adds a limit.
- **Why:** follows Linux `tcp_rcv_synsent_state_process` and prevents an unsent
  echo from opening the connection or seeding the RTT estimate.

## SYN-RECEIVED accepts an acknowledgment whatever timestamp it echoes

- **Does:** in SYN-RECEIVED, an ACK that is acceptable by its numbers opens the
  connection, also when it echoes a timestamp that no SYN,ACK of this end
  carried. Its text is taken too, except when a SYN cookie opens the
  connection: that SYN,ACK offered a window of 0.
- **RFC 9293 3.10.7.4:** "If SND.UNA < SEG.ACK =< SND.NXT, then enter
  ESTABLISHED state".
- **Kind:** Chooses (matches the RFC text literally; noted because Linux
  differs).
- **Why:** no RFC asks for the check. Linux 7.3.9 and 6.18.68 answer such an
  ACK with an ACK and drop it (`tcp_check_req`, `tsecr_reject`). Linux 6.12.122
  takes it, and so does Linux 7.3.9 for a connection that a SYN cookie opens.
- **Goes away:** no.

## Keep-alive probe count, repeat interval, active reset, and user-timeout precedence

- **Does:**
  - Setting the keep-alive probe limit clamps values into `[2, 127]` (`set_keep_alive_probes`), and setting the repeat interval clamps finite values into `[1, MAX_IDLE_MS]` (`set_keep_alive_intvl`). Both are local connection settings; `KeepAliveMs` remains the RFC 9293 §3.8.4 MUST-27 initial idle-interval setting.
  - Under `LocalConfig.keepAliveAbortRst` (disabled by default in the canonical spec and enabled for the native TCP host reading), reaching the configured keep-alive probe limit (at least two unanswered probes) with nothing outstanding, keep-alives enabled, an RTO elapsed since the last unanswered probe, and no user timeout in force (`user_timeout_ms = FAR`) queues `<SEQ=SND.NXT><CTL=RST>` and aborts (`CloseCause.abort`).
  - When a finite `user_timeout_ms` is set alongside keep-alives on an idle connection, user timeout governs and suppresses the keep-alive probe-limit abort, so probes continue past `keep_alive_probes` until `user_timeout_ms` expires. On idle user-timeout expiry, the endpoint requires at least two unanswered keep-alive probes (per MUST-29) and closes silently (`CloseCause.timeout`), leaving the silent user-timeout and orphan FIN-WAIT-2 branches silent.
- **RFC 9293 3.8.4 (MUST-29) & 3.9.1.1:** MUST-29 forbids treating failure to respond to a single keep-alive probe as a dead connection and leaves the exact probe threshold and repeat cadence open; §3.10.8 describes closing on user timeout without specifying interaction with idle keep-alives or requiring an active `<RST>`.
- **Kind:** Chooses (probe limit `[2, 127]`, repeat interval clamp `[1, MAX_IDLE_MS]`, and active `<RST>` on keep-alive probe-limit abort vs silent close when `user_timeout_ms` is set).
- **Why:** Matches Linux `tcp_keepalive_timer` (`net/ipv4/tcp_timer.c`): `MAX_TCP_KEEPCNT = 127`, repeat probes use `keepalive_intvl`, finite `user_timeout` suppresses probe-count abort and sends `<RST>` on probe-limit abort. Differs from Linux in requiring at least two unanswered probes (rather than `probes_out != 0`) and keeping the idle user-timeout close silent (whereas Linux calls `tcp_send_active_reset` in its idle user-timeout branch as well).
- **Goes away:** no.

## Answers to unacceptable segments are paced per connection

- **Does:** under `LocalConfig.invalidAckPaceMs` (set to 500 ms by the TCP
  layer), ACKs owed for PAWS-rejected, out-of-window, or unacceptable-ACK
  segments that occupy no sequence space go at most once per 500 ms per
  connection incarnation (`ActionOk`, `SyncedActionOk`, `invalidAckPaced`).
  A SYN outside TIME-WAIT counts as occupying no sequence space even if it
  carries text or FIN (Linux `tcp_check_req` in SYN-RECEIVED, `syn_challenge`
  on a synchronized connection). That holds for the SYN,ACK crossing our SYN
  in a simultaneous open too: it counts (`crossingSynAck`) when it is
  answered, and one that the pace holds back is answered when the peer sends
  it again. Linux takes the exact one (SEG.SEQ = IRS, SEG.ACK = SND.NXT, no
  text) without the pace (`tcp_validate_incoming`, 6.12).
  Ordinary unacceptable segments that carry payload text or FIN are always
  answered. Every rejected segment is still discarded. The same pace holds
  for an empty segment whose ACK field a closed window lets through (RFC 9293
  3.10.7.4; `zeroWindowEmptyAck`): two hosts with full windows whose window
  probes were refused would answer each other's ACKs without end. The probe of
  a closed window, an empty segment at SND.UNA - 1, is an unacceptable segment
  too: a probe that comes within 500 ms of another answered unacceptable
  segment goes unanswered, and a later probe draws the answer.
- **RFC 9293 3.10.7.4:** for a segment outside the window, "an acknowledgment
  should be sent in reply (unless the RST bit is set, if so drop the segment and
  return)", with a "should" in small letters. **RFC 5961 5.2:** a segment with an
  ACK number out of range "MUST be discarded and an ACK sent back". **RFC 7323
  5.3:** for one that PAWS rejects, "Send an acknowledgment in reply". None of
  them speaks of a pace. **RFC 5961 7** recommends one.
- **Kind:** Departs.
- **Why:** follows Linux `tcp_invalid_ratelimit` (`__tcp_oow_rate_limited`,
  500 ms) so two endpoints that disagree on sequence or acknowledgment numbers
  cannot answer each other in an unbounded ACK loop while retransmitted data
  and FIN segments still draw immediate feedback. For an ACK number out of range
  Linux keeps the pace for a segment with text or FIN too
  (`tcp_send_challenge_ack`, 6.12, by its source, not run); we answer each at
  once.
  For the empty segment past a closed window Linux paces the same answer: it
  drops the segment as out of window and answers through `tcp_oow_rate_limited`
  (6.12, by its source, not run). We still read that segment's ACK field, which
  Linux does not.
- **Goes away:** no.

## Only a segment that is processed gives a return route

- **Does:** the rules take a return route from a segment that is processed and
  has no RST (`returnRoutes`), not from one that is dropped or rejected. The
  stack never has one: its IP discards a datagram with a source route
  (`rfc/ip/DEVIATIONS.md`, "IPv4 source routes are discarded on ingress").
- **RFC 9293 3.9.2.1:** "When a TCP connection is OPENed passively and a packet
  arrives with a completed IP Source Route Option (containing a return route),
  TCP implementations MUST save the return route and use it for all segments sent
  on this connection (MUST-53)."
- **Linux:** takes the route from the SYN (`tcp_v4_save_options`, 6.12, by its
  source, not run).
- **Kind:** Reads ("a packet arrives" taken as one that TCP accepts).
- **Why:** otherwise a forged segment that TCP drops could turn the connection's
  segments to another way.
- **Goes away:** no.

## Octets received in order outlive a reset or a timeout

- **Does:** a reset, a timeout or a hard ICMP error leaves the octets
  received in order for RECEIVE; only the other queues are flushed. RECEIVE
  in CLOSED gives them, then the end, the same each time (`heldAfterEnd`,
  `EndReportOk`). The user's own ABORT, or giving the connection up, discards
  them at once.
- **RFC 9293 3.10.7.4, 3.10.8:** "All segment queues should be flushed";
  "flush all queues".
- **Kind:** Departs.
- **Why:** they were acknowledged, so the peer takes them as delivered; Linux
  gives them before the error too.
- **Goes away:** no.

## RECEIVE gives the octets left while the connection closes

- **Does:** in CLOSING, LAST-ACK and TIME-WAIT a RECEIVE gives the octets
  received in order and not yet read, and only then "connection closing"
  (`UserCallsStateOk`, `RefusedOk`).
- **RFC 9293 3.10.3, CLOSING, LAST-ACK and TIME-WAIT STATE:** "Return "error:
  connection closing"."
- **Kind:** Departs.
- **Why:** they were acknowledged, so the peer takes them as delivered, and
  refusing would lose them. Linux `tcp_recvmsg_locked` reads the receive queue
  first and looks at the end of the connection only when nothing is left there
  (6.12, by its source, not run). Tests: `octets_left_in_closing`,
  `octets_left_in_last_ack` and `octets_left_in_time_wait`
  (`crates/net/tests/suite/tcp_read_after_end.rs`).
- **Goes away:** no.

## RECEIVE in CLOSED says how the connection ended

- **Does:** after the last octet a RECEIVE gets "connection closing" if the
  peer's FIN was received, whatever came after it, else "connection reset",
  "connection refused" (ended before our SYN was acknowledged, in SYN-SENT as
  in SYN-RECEIVED) or the timeout.
- **RFC 9293 3.10.3, CLOSED STATE:** "return "error: connection does not
  exist"". 3.10.7.3, SYN-SENT, a reset: "error: connection reset".
- **Kind:** Departs for the first, chooses for the second.
- **Why:** MUST-12 has the application told whether the connection closed
  normally or was aborted, and 3.6 has it read "until the TCP implementation
  indicates there is no more data". Linux calls a reset in SYN-SENT
  `ECONNREFUSED`.
- **Goes away:** no.

## A failed IPv6 address resolution is reported as an ICMPv6 error

- **Does:** when the link gives up resolving the IPv6 address of the next hop,
  each connection with a segment waiting for it is given the error of an
  ICMPv6 Destination Unreachable, code 3, though no message arrived
  (`recordResolutionReports`). The connection goes on.
- **RFC 4861 7.2.2:** "The sender MUST return ICMP destination unreachable
  indications with code 3 (Address Unreachable) for each packet queued
  awaiting address resolution."
- **Kind:** Chooses (the sender is this host, so the error goes to the
  connection without a message being built).
- **Why:** Linux builds the message for its own packet (`ndisc_error_report`,
  `ip6_link_failure`) and TCP reads it as any other; it ends a connection in
  SYN-SENT, where we go on as RFC 9293 3.9.2.2 (MUST-56) asks (6.12, by its
  source, not run). Shown by
  `failed_ipv6_resolution_is_reported_as_address_unreachable`
  (`crates/layers/tcp/tests/suite/unread_reports.rs`).
- **Goes away:** no.

## An unread report is replaced by the next of its kind

- **Does:** a connection holds one report of each kind that the application
  has not read: urgent data, an ICMP error, R1 reached, and octets dropped on
  a return to LISTEN. The next of the same kind takes its place
  (`upsertReport`), so of several ICMP errors the application reads the last;
  the one of dropped octets then counts them all.
  A report of the connection's end is not replaced.
- **RFC 9293 3.9.1.8:** "the conditions that are reported asynchronously to
  the application MUST include:" and "ICMP error message arrived".
- **Kind:** Departs: an ICMP error that another follows before the application
  reads is never told, and the text says each MUST be. (The RFC assumes a
  routine TCP calls at once; here the application reads the reports when it
  wants.)
- **Why:** the peer and the network decide how many come, so a list of them
  would have no bound. Linux keeps one too: `tcp_v6_err` writes over
  `sk_err_soft` (6.12, by its source, not run). Shown by
  `an_unread_icmp_report_is_replaced_by_the_next_and_by_no_other_kind`
  (`crates/layers/tcp/tests/suite/unread_reports.rs`).
- **Goes away:** no.

## A connection given up in FIN-WAIT-2 is dropped after a timer

- **Does:** once the application has given the connection up (`release`) and
  the peer has acknowledged our FIN, the peer has 60 s to send its FIN, or the
  time the application set (at most 120 s), and never less than 3.5 times the
  RTO. Then the connection is CLOSED with no reset, no report and no TIME-WAIT
  (`OrphanCloseOk`). Text that arrives does not restart the timer. While the
  application still holds the connection there is no timer.
- **RFC 9293 3.3.2:** "represents waiting for a connection termination request
  from the remote TCP peer."
- **Kind:** Departs (the RFC gives this wait no end).
- **Why:** a peer that never sends its FIN would hold the connection's memory
  for good. Linux does the same (`tcp_fin_time`, `tcp_fin_timeout`,
  `TCP_LINGER2`). Shown by
  `fin_wait_2_silent_peer_is_deleted_after_tcp_fin_timeout`,
  `fin_wait_2_trickling_peer_is_deleted_after_tcp_fin_timeout`,
  `fin_timeout_far_is_clamped_to_tcp_fin_timeout_max` and
  `fin_wait_2_socket_with_a_reader_stays_open`
  (`crates/layers/tcp/tests/suite/timers_liveness.rs`).
- **Goes away:** no.

## Several segments go again at once after a smaller path

- **Does:** after a Datagram Too Big or Packet Too Big lowers the segment
  size, the octets on the way in segments now too large go again without a
  timer, and several segments may go before an ACK arrives: up to the smaller
  of the peer's window and the congestion window. Each octet goes again once
  (`PathMtuRetryCut`).
- **RFC 1191 6.4:** such a retransmission "should not change the congestion
  window. It should, however, trigger the slow-start mechanism (i.e., only one
  segment should be retransmitted until acknowledgements begin to arrive
  again)."
- **Kind:** Departs (from a "should").
- **Why:** follows Linux `tcp_simple_retransmit`, which marks the segments
  that are too large as lost and sends them again up to its congestion window
  (by its source, not run). In
  `a_smaller_path_sends_again_what_was_too_large`
  (`crates/layers/tcp/tests/suite/paws_and_retry.rs`) the path falls to 576 before
  any data is acknowledged: 4 segments go at once, which is the initial window
  at the new segment size, and 2 when the peer's window is 600 octets.
- **Goes away:** no.

## A path gets smaller only by an ICMP error or a refusal of IP

- **Does:** TCP takes a smaller size for a path only after an ICMP error, or after
  IP refused a segment as too large, and the spec allows no other cause
  (`IcmpPathMtuOk`). A sender that finds the smaller size by its own probes is
  not described.
- **RFC 9293 3.7.2:** "PLPMTUD [31] is a Standards Track improvement to PMTUD that
  relaxes the requirement for ICMP support across a path", and its mechanisms
  "are recommended to be included in TCP implementations" ([31] is RFC 4821).
- **Kind:** Adds a limit.
- **Why:** not built. Linux has it behind `net.ipv4.tcp_mtu_probing`, which is off
  by default.
- **Goes away:** when TCP finds sizes by probes.

## Challenge ACKs share the per-connection 500 ms pace

- **Does:** under `LocalConfig.invalidAckPaceMs` (500 ms), RFC 5961 challenge
  ACKs for non-exact in-window RSTs and for SYNs outside passive-open
  SYN-RECEIVED share the same per-connection 500 ms timestamp as other paced
  unacceptable-segment ACKs, alongside the independent RFC 5961 section 7
  per-interval count limit (`ChallengeThrottleOk`). The shared timestamp is
  checked and refreshed before the count limit is applied, so an unpaced
  challenge attempt advances the shared timestamp even if the count limit then
  withholds the challenge ACK.
- **RFC 5961 7:** recommends an ACK throttling mechanism and leaves its
  design and parameters to the implementation.
- **Kind:** Chooses.
- **Why:** follows Linux `tcp_send_challenge_ack`, which runs challenge ACKs
  through `__tcp_oow_rate_limited` before the per-interval challenge counter.

## A segment past the cap of held runs is not held and not reported

- **Does:** out-of-order text is held in at most `Config::early_runs` runs
  (`EARLY_RUNS`, 256, by default). A segment that would open one more run is
  not held: it draws the immediate duplicate ACK, is never selectively
  acknowledged, and nothing already held is dropped for it. A segment that
  touches a held run is still taken. The first SACK block of the ACK it
  draws is the latest run held. `sackTrigger` counts, for a segment that does
  not reach RCV.NXT, only the octets the arrival retained.
- **RFC 2018 4:** "The first SACK block (i.e., the one immediately following
  the kind and length fields in the option) MUST specify the contiguous block
  of data containing the segment which triggered this ACK, unless that
  segment advanced the Acknowledgment Number field in the header." **RFC 2018
  8:** "The first SACK block MUST reflect the newest segment. Even if the
  newest segment is going to be discarded and the receiver has already
  discarded adjacent segments, the first SACK block MUST report, at a
  minimum, the left and right edges of the newest segment."
- **Kind:** Adds a limit (the cap), and Departs from section 8: a segment
  refused at the cap is treated as one lost on the way, not as one received
  and then discarded.
- **Why:** A segment's cost is bounded by the
  cap, not by the receive buffer. Reporting a segment that is not held makes
  the sender take it as received and wait for its retransmission timer;
  the earlier rule (evict the highest run to hold the newest) reneged on
  data the peer had been told was held, and forgot a FIN kept at that run's
  end. smoltcp drops a segment its assembler has no room for
  (`TooManyHolesError`); Linux drops an out-of-order segment it cannot charge
  to the socket (`tcp_data_queue_ofo`, `TCPOFODrop`) before it records any
  SACK block for it.
- **Goes away:** no.

## Reported text a sender does not hold may go again

- **Does:** a connection holds the text its peer reported since the last
  retransmission timeout in at most as many runs as its row's run table has
  places (`rowRuns`), and never sends that text again (`SackedSkipOk`,
  `sackedRuns`). `Tcp::new` takes a run table of `Config::runs` places or
  more. Three cases leave reported text
  unheld, so that it may go again. A block that touches no held run when
  every place is taken is not held; a later block that finds a place is. A
  block that begins at or below the SND.UNA its own ACK sets marks nothing.
  When SND.UNA stops inside a held run, or at its first octet, that run is
  dropped at once and the others stay.
- **RFC 2018 5:** "After the SACKed bit is turned on (as the result of
  processing a received SACK option), the data sender will skip that segment
  during any later retransmission." "After a retransmit timeout the data
  sender SHOULD turn off all of the SACKed bits, since the timeout might
  indicate that the data receiver has reneged." **RFC 6675 4 (Update):**
  "each octet that is cumulatively ACKed or SACKed should be marked
  accordingly in the scoreboard data structure". Neither bounds the
  scoreboard, speaks of a block across SND.UNA, or names a way to meet
  reneging other than the timeout.
- **Kind:** Adds a limit (the places); Chooses (a block across the new
  SND.UNA, as Linux `tcp_is_sackblock_valid`); Departs (the run SND.UNA stops
  inside is resent before any timer).
- **Why:** the places bound a connection's memory. For the run SND.UNA stops
  inside, the peer's own ACK says it lacks an octet it reported, so the
  report is void (RFC 2018 8: "The data receiver MAY elect not to keep data
  which it has reported in a SACK option"). Linux keeps its
  marks then, arms a timer of max(RTT/2, 10 ms) (`tcp_check_sack_reneging`)
  and clears them when it fires (`tcp_timeout_mark_lost`). This stack has no
  such timer; keeping the run would leave the text to a full retransmission
  timeout.
- **Goes away:** no.

## A fresh SYN in TIME-WAIT is handed to a listener without restoration

- **Does:** a SYN that may reopen a connection in TIME-WAIT ends the
  TIME-WAIT record (`CloseCause.handOff`) and is handed to a record in
  LISTEN on the port as a new connection, whose ISS exceeds the prior
  incarnation's largest sequence number (`ReopenIsnOk`). If that handshake
  later receives a reset or times out at R2, the new connection returns to
  LISTEN and the ended TIME-WAIT record is not restored.
- **RFC 9293 3.6.1 MAY-2 condition (2) and RFC 1122 4.2.2.13:** require
  returning to TIME-WAIT if the reopening SYN turns out to be an old
  duplicate.
- **Kind:** Departs (drops MAY-2 condition (2); documented on `CloseOk` and
  `HostForm.HandOffsOk`).
- **Why:** the closed socket the user released does not reopen; the listener
  takes the incoming connection cleanly as a distinct incarnation, as Linux
  `tcp_timewait_state_process` (`TCP_TW_SYN`) does.
- **Goes away:** no.

## First-segment loss without SACK follows RFC 6582 section 3.2

- **Does:** when SACK was not agreed (`Sack::Off`), `recover` starts at ISS
  and entering fast retransmit on three duplicate ACKs requires
  `SND.UNA - 1 > recover` (`covers`). If the connection's very first data
  segment (`SND.UNA = ISS + 1`) is lost before any data octet is cumulatively
  acknowledged, three duplicate ACKs do not start fast retransmit; the
  retransmission timer resends it. When SACK was agreed (`Sack::On`),
  RFC 6675 section 2 and section 5 `DupAcks` (counted on incoming ACKs carrying
  new SACK octets above `SND.UNA`) starts fast recovery on the third such ACK
  whenever `SND.UNA - 1 >= recover` (including `SND.UNA = ISS + 1`).
- **RFC 6582 3.2:** initializes `recover` to the initial send sequence number
  and requires the cumulative acknowledgment to cover more than `recover`
  (`ack - 1 > recover`) to enter fast retransmit. **RFC 6675 5:** enters SACK
  loss recovery when `DupAcks >= DupThresh` or `IsLost(HighACK + 1)`, blocked
  after a timeout only while `HighACK < RecoveryPoint` (section 5.1).
- **Kind:** Chooses (matches the RFC text literally; noted because Linux 6.8
  with `tcp_sack=0` enters fast recovery from `TCP_CA_Open` on the third
  duplicate ACK for a passive-open sender and on the fourth for an active-open
  sender whose first duplicate ACK advances `snd_wl1` as a window update).
- **Goes away:** no.

## Bounded sender SACK scoreboard caps duplicate-ACK novelty below dropped ranges

- **Does:** the sender's SACK scoreboard holds at most `Config::runs` merged
  runs. When a discontiguous SACK block overflows the table, or a cumulative
  ACK prunes a run extending past `SND.UNA`, `dropped` rises to that range's
  end. A later SACK block with no octet strictly past `dropped` does not
  increment `sack_dups`, so losing scoreboard detail can delay SACK duplicate
  counting but never double-counts a previously reported block.
- **RFC 6675 2:** defines a SACK duplicate acknowledgment over the unbounded
  set of previously unacknowledged and un-SACKed octets between `HighACK` and
  `HighData`.
- **Kind:** Adds a limit (bounded scoreboard storage).
- **Why:** per-connection storage is fixed in `Config::runs`; refusing to count
  octets at or below `dropped` keeps `sack_dups <= sackDupAcks` sound against
  the unbounded specification.
- **Goes away:** no.

## RECEIVE does not wait inside TCP

- **Does:** a RECEIVE that finds no octet ready is not queued. In LISTEN,
  SYN-SENT and SYN-RECEIVED, and in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2, it
  answers that nothing was read (`Received` of 0 octets). The caller asks again
  after a poll.
- **RFC 9293 3.10.3:** in LISTEN, SYN-SENT and SYN-RECEIVED, "Queue for
  processing after entering ESTABLISHED state."; in ESTABLISHED, FIN-WAIT-1 and
  FIN-WAIT-2, "If insufficient incoming segments are queued to satisfy the
  request, queue the request."
- **Kind:** Chooses (the caller keeps the request). Tests:
  `crates/layers/tcp/tests/suite/receive_before_open.rs`.
- **Goes away:** no.

## An active OPEN does not take over a listener

- **Does:** an active OPEN in a row that is in LISTEN is answered "insufficient
  resources" and the row stays in LISTEN. The caller opens in another row.
- **RFC 9293 3.10.1:** in LISTEN, "If the OPEN call is active and the remote
  socket is specified, then change the connection from passive to active".
- **Kind:** Departs.
- **Why:** a listener and a connection are separate rows, as in Linux, where
  `connect` on a listening socket fails (`EISCONN`, `__inet_stream_connect`, Linux 6.12).
- **Goes away:** no.

## A passive OPEN names no remote socket

- **Does:** a passive OPEN takes the local port and address only and waits for
  any peer. A SEND on a listener is answered "error: remote socket unspecified"
  and the row stays in LISTEN; the stack tells its program `InvalidState`.
- **RFC 9293 3.9.1.1:** "A passive OPEN may have either a fully specified remote
  socket to wait for a particular connection or an unspecified remote socket to
  wait for any call. A fully specified passive call can be made active by the
  subsequent execution of a SEND."
- **RFC 9293 3.10.2:** in LISTEN, "If the remote socket was not specified, then
  return "error: remote socket unspecified"."
- **Kind:** Departs. The first form of passive OPEN is not offered, so no SEND
  makes a listener active. The answer to a SEND is the one RFC 9293 3.10.2 asks for.
- **Why:** Linux's `listen` takes no remote socket either, and a `send` on a
  listening socket fails there (`EPIPE`, `sk_stream_wait_connect`, Linux 6.12).
  Tests: `crates/layers/tcp/tests/suite/stack_calls.rs` and `call_answers.rs`.
- **Goes away:** no.

## An active OPEN from port 0 is refused

- **Does:** TCP refuses an active OPEN whose local port is 0 with "error:
  connection illegal for this process". It chooses no port itself: the stack
  above it takes an ephemeral one (RFC 6056) and hands it down.
- **RFC 9293 3.10.1:** "If the caller does not have access to the local
  socket specified, return "error: connection illegal for this process"."
- **Kind:** Chooses. The RFC does not name port 0. IANA reserves it, so no
  process has access to a socket with it.
- **Why:** Linux sends no SYN from port 0 either: `connect` on a socket with no
  port takes an ephemeral one first (`tcp_v4_connect`, `inet_hash_connect`).
- **Goes away:** no.

## A row is not opened again while it owes a report or a reset

- **Does:** an OPEN in a closed row is answered "insufficient resources" while
  a report of the row's last connection is not pulled, while the reset of its
  aborted connection is not sent and the host holds as many resets as it can,
  and, for an active OPEN, while a reply for the same pair of sockets waits in
  the host's queue of replies. A reset that another closed row still holds for
  that pair is not in the queue and does not refuse the OPEN; it can leave
  after the new SYN. A refused OPEN is taken after a poll.
- **RFC 9293 3.10.1:** "If there is no room to create a new connection, return
  "error: insufficient resources"."
- **Kind:** Chooses (what room is).
- **Why:** the row keeps the report and the reset until they are taken, and a
  reply in the queue has gone before the new SYN can.
- **Goes away:** no.

## A connection carries at most 2^62 octets

- **Does:** a SEND is answered "insufficient resources" once the octets
  acknowledged and the size of the send buffer come within three sequence
  cycles (3 x 2^32) of 2^62. Received octets can still be read.
- **RFC 9293 3.4:** sequence numbers wrap without end; no limit is given.
- **Kind:** Adds a limit (positions are counted in 64 bits).
- **Goes away:** no.

## An ACK the layer below puts off has no 0.5-second limit

- **Does:** when the layer below answers `Sending::Later` for a segment of the
  connection, whatever its reason, TCP keeps what that segment carries, an ACK
  too, and offers it again once time has moved on or that layer lets go
  (`Layer::unblocked`). If the answer comes less than 0.5 seconds after a
  segment arrived, the limit no longer holds for the ACK of that arrival
  (`AckDeferredBelow`), also after the layer below lets go. For arrivals with
  text or a FIN that moved RCV.NXT, on a connection that has not ended,
  `LetGo` limits it again from there: from the moment the layer below lets go,
  TCP wakes at once or before such an ACK is 0.5 seconds late, and once it has
  no segment left to send it owes none that late.
- **RFC 9293 3.8.6.3:** "an ACK should not be excessively delayed; in
  particular, the delay MUST be less than 0.5 seconds (MUST-40)."
- **Kind:** Departs.
- **Why:** a segment the layer below does not take cannot go, and the RFC does
  not speak of that case. Shown by
  `an_ack_put_off_goes_when_the_layer_below_lets_go`
  (`crates/layers/tcp/tests/suite/let_go.rs`).
- **Goes away:** no.
