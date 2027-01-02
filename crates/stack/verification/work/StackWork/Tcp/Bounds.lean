/-! # The work bounds of TCP's calls

Each bound is numerals over the sizes it names, and nothing else:

* `n`: the rows (the row table's `count`);
* `O`: the places of the owed ring;
* `R`, `E`: the places of a row's scoreboard and of its table of early runs;
* `E`: the places of a row's table of early runs (`R` names the scoreboard's);
* `F`: the places of a row's flight table;
* `S`, `V`: the octets of a row's send and receive buffers;
* `L`: the octets of the segment or buffer the call is given.

A call's work is counted by its counted twin (`cargo xtask counted`): one
step per translated call, per loop round and per caller callback, and one
per octet copied. -/

namespace StackWork.Tcp

/-! ## Arrive-row lane -/

/-- `arrive_row_with`, `arrive_row_with_mtu`: the row step of an arrival, on
a row of `R` scoreboard runs, `E` early runs and `F` flight groups and a
segment of `L` octets. The counted bound sums every branch of the step: the
state's eight arms that call `arrive_open_with`, a SYN-SENT arrival
(`arrive_syn_sent`), a listener's SYN (`listen`, `listen_with_mtu`, `1071`)
and the step's own steps; a call may add one early run (the text it holds)
and four scoreboard runs (its SACK blocks), so the calls read `E + 1` runs
and `R + 4`. Each term:
* `3272 * R`: in each of the eight arms the ACK walks the scoreboard (its
  SACK blocks ingested, SND.NXT moved past the runs there, the duplicate ACK
  and recovery checks, the runs below SND.UNA pruned), `409` a run;
* `1353 * E`: the text taken in order joins the held early runs and holds
  out-of-order text among them, `165` a run in each arm, `33` in a SYN-SENT
  arrival;
* `1599 * F`: the acknowledged flight groups discarded, `18` a group in each
  arm, and the flight table read for the time a segment went, once, `180` a
  group in each arm and `15` in a SYN-SENT arrival;
* `303 * L` and `82 * E * L`: the segment's text written into the receive
  buffer, around each early run it overlaps (one copy of at most `L` octets
  for each run, and one more);
* `73070`: the fixed steps, the sizes' growth (`E + 1`, `R + 4`) included,
  the floor a peer's MSS option is raised to (`conn::floored_send_mss`), the
  pacing of the reply to an empty segment past a closed window, CUBIC's
  one cut of a window of data and its application-limited time, the ECN
  setting of an old SYN,ACK, the persist timer started for text that waits,
  the user timeout of a listener's half-open connection, the millisecond
  more of the time limits (`seq::full_limit`), the microsecond an ISN is
  chosen at, the receive window kept over a crossing of active opens and up
  to the edge already advertised, and ECN turned off by a SYN repeated
  without it, CUBIC's time paused after an application-limited
  ECN echo, and the probes of a closed window counted and ended.

The buffers' sizes (`S`, `V`) do not enter: the step copies only the
segment's text. -/
def arriveRowBound (R E F _S _V L : Nat) : Nat :=
  73070 + 3272 * R + 1353 * E + 1599 * F + 303 * L + 82 * E * L

/-! ## Arrive-host lane -/

/-- SND.UNA's advance on a row (`arrive.Conn.advance_una`): walks of its `R`
scoreboard runs and its `F` flight groups. -/
def advanceUnaBound (R F : Nat) : Nat := 514 + 29 * R + 33 * F

/-- Each row-level step of an arrival: the row step (`arriveRowBound`),
SND.UNA's advance on the header-predicted path (`advanceUnaBound`), and a SYN
cookie's accept and ISS seat (at most `200`). -/
def arriveRowStepsBound (R E F S V L : Nat) : Nat :=
  arriveRowBound R E F S V L + advanceUnaBound R F + 200

/-- `arrive`: the segment decoded and checked (its `L` octets), its row found
(scans of the `n` rows, one of the owed ring's `O` places), at most four row-level steps (`arriveRowStepsBound`);
an ICMP error: a scan, the flight's `F` groups. -/
def arriveBound (n O R E F S V L : Nat) : Nat :=
  57 * n + 8 * O + 12 * L + 4 * arriveRowStepsBound R E F S V L + 18 * F + 6162

/-! ## Plan lane -/

/-- The calls that do nothing but answer: `header`, `want`, `wrap`, `release`,
`held`, `held_refused`, `refused`. -/
def answerBound : Nat := 1

/-- `deferred`: the clock stepped and the chosen row or owed reset marked
deferred, a fixed number of steps; at the last clock an owed reset is taken
from the ring's `O` places. -/
def deferredBound (O : Nat) : Nat := 104 + 6 * O

/-- `Tcp.idle_wake`: one walk over the `n` rows. -/
def idleWakeBound (n : Nat) : Nat := 2 * n + 2

/-- `unblocked`: every row's deferral mark cleared, one walk over the `n` rows. -/
def unblockedBound (n : Nat) : Nat := 28 * n + 4

/-- `pull`: the clock stepped, once more where a row is deferred, and one walk over the `n` rows for a report. -/
def pullBound (n : Nat) : Nat := 5 * n + 8

/-- One row's `output.Conn.plan`: a fixed number of steps, walks over its `R`
SACKed runs, and the path-retry walk: at most `S + 3` rounds (SND.NXT lies
within the send buffer's `S` octets, SYN and FIN of SND.UNA), each over the
`F` flight groups and the `R` runs. -/
def planBound (R F S : Nat) : Nat := 165 + 12 * R + (S + 3) * (13 + 15 * F + 2 * R)

/-- `wake`: one walk over the `n` rows, a row's deadline read and a row that owes a
segment planned once (`planBound`), and one more walk at the clock's ceiling. -/
def wakeBound (n R F S : Nat) : Nat := 13 + n * (9 + planBound R F S) + 3 * n

/-! ## Calls lane -/

/-- `new`: the configuration checked, the arenas checked (one scan of the
`n` rows, the lengths of the buffers of each) and every row reset (a second scan). -/
def newBound (n : Nat) : Nat := 57 * n + 20

/-- `host_call`: the clock stepped, then one request;
the largest is an active open, which scans the `n` rows for a connection
with the same ends and the owed ring's `O` places for a SYN,ACK owed to them,
and the rows twice more for the resets that leave first,
or a setting that hashes the ends again. -/
def hostCallBound (n O : Nat) : Nat := 22 * n + 13 * O + 363

/-- `set_cookie_key`: the cookie codecs set. -/
def setCookieKeyBound : Nat := 3

/-- `send_room`: the row's send room read. -/
def sendRoomBound : Nat := 8

/-- `readable`: the row's received octets read. -/
def readableBound : Nat := 8

/-- `status`: the row's status read. -/
def statusBound : Nat := 11

/-- `close_at`: a CLOSE on one row. -/
def closeAtBound : Nat := 55

/-- `abort_at`: an ABORT on one row. -/
def abortAtBound : Nat := 248

/-- `row_ready`: one row read, by `row_unread`. -/
def rowReadyBound : Nat := 3

/-- `row_state`: one row read. -/
def rowStateBound : Nat := 3

/-- `row_may_send`: one row read. -/
def rowMaySendBound : Nat := 2

/-- `row_takes_send`: one row read. -/
def rowTakesSendBound : Nat := 6

/-- `row_may_recv`: one row read. -/
def rowMayRecvBound : Nat := 2

/-- `row_can_send`: one row read. -/
def rowCanSendBound : Nat := 4

/-- `write_send_at`: the row checked and the `L` octets of data written into
its send buffer, in at most two pieces. -/
def writeSendAtBound (L : Nat) : Nat := 2 * L + 62

/-- `read_recv_at`: the row checked and its received octets copied into the
caller's buffer of `L` octets, in at most two pieces, and consumed. -/
def readRecvAtBound (L : Nat) : Nat := 2 * L + 40

/-! ## Write lane -/

/-- `emit`: the segment `prepare` chose written into `out` (`L` octets): an owed
reset taken from the ring's `O` places, or the row's segment with its SACK blocks (the `E` early runs) and its
text copied from the send buffer, then the row updated as sent: a
retransmission or repair in the flight table (its `F` groups), a resend
checked against the scoreboard (its `R` runs), the new text recorded, and the
table moved where it grows. -/
def emitBound (O F R E L : Nat) : Nat := 21000 + 6 * O + 49 * F + 5 * R + 8 * E + 100 * L

/-- `unsent`: the segment `prepare` chose dropped: an owed reset taken from
the ring's `O` places, or the row updated as if sent (its `F` flight groups, its `R` SACKed runs) and
refused, and the table moved where it grows. -/
def unsentBound (O F R : Nat) : Nat := 10000 + 6 * O + 49 * F + 5 * R

/-- `Tcp.too_large_chosen`: the chosen row's segment size lowered to the
path's, then, unless that shrank it, the segment dropped as unsent. -/
def tooLargeChosenBound (O F R : Nat) : Nat := 10000 + 6 * O + 44 * F + 5 * R

/-! ## Prepare lane -/

/-- One row's `plan_row`: a first SYN's ISS seated (its SipHash over the
four-tuple at most `309` steps), one plan (`planBound`) and at most one
build, whose header writes each of the `E` early runs (`8 * E`); the rest of
its fixed steps, a wait resumed and the build included, at most `462`. -/
def planRowBound (R E F S : Nat) : Nat := 462 + planBound R F S + 8 * E

/-- One `Tcp.offer`: the row read, ticked unless it was put off below and its
user timeout is not reached (`230` steps), planned at most twice (a restart
after idle plans again) or its owed reset moved (`10`). -/
def offerBound (R E F S : Nat) : Nat := 245 + 2 * planRowBound R E F S

/-- `Tcp.next_owed`: each owed reset compared with those before it, on a ring of
`O` places. -/
def nextOwedBound (O : Nat) : Nat := 2 + 2 * O * (11 + 10 * O)

/-- `Tcp.row_waits`: the row read and one scan of the owed ring's `O` places. -/
def rowWaitsBound (O : Nat) : Nat := 3 + 12 * O

/-- `Tcp.choose_len`: the clock and the deferred rows cleared (a walk over
the `n` rows), then a walk over the `n` rows offering each at most twice (a
row offered once to move its owed reset, then again for its own segment, unless it
waits for a reply), and the
owed reset chosen before and after it. -/
def chooseLenBound (n O R E F S : Nat) : Nat :=
  12 + 28 * n + n * (1 + rowWaitsBound O + 2 * offerBound R E F S) + 2 * nextOwedBound O

/-- `prepare`: one step, `Tcp.choose_len`, and the request of the reset or
the row chosen. -/
def prepareBound (n O R E F S : Nat) : Nat := 11 + chooseLenBound n O R E F S

end StackWork.Tcp
