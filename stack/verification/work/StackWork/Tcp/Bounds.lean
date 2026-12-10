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

/-! ## Plan lane -/

/-- The calls that do nothing but answer: `header`, `want`, `wrap`, `release`,
`held`, `held_refused`, `refused`. -/
def answerBound : Nat := 1

/-- `deferred`: the clock stepped and the chosen row marked deferred, a fixed
number of steps. -/
def deferredBound : Nat := 15

/-- `Tcp.single_row_idle_wake`: the count and the one row read. -/
def singleRowIdleWakeBound : Nat := 3

/-- `unblocked`: every row's deferral mark cleared, one walk over the `n` rows. -/
def unblockedBound (n : Nat) : Nat := 2 * n + 4

/-- `pull`: the clock stepped and one walk over the `n` rows for a report. -/
def pullBound (n : Nat) : Nat := 5 * n + 6

/-- One row's `output.Conn.plan`: a fixed number of steps, walks over its `R`
SACKed runs, and the path-retry walk: at most `S + 3` rounds (SND.MAX lies
within the send buffer's `S` octets, SYN and FIN of SND.UNA), each over the
`F` flight groups and the `R` runs. -/
def planBound (R F S : Nat) : Nat := 110 + 3 * R + (S + 3) * (13 + 15 * F + 2 * R)

/-- `wake`: one walk over the `n` rows, a row that owes a segment planned once
(`planBound`), and one more walk at the clock's ceiling. -/
def wakeBound (n R F S : Nat) : Nat := 12 + n * (2 + planBound R F S) + 3 * n

/-- One row's `plan_row`: a first SYN's ISS seated (its SipHash over the
four-tuple at most `309` steps), one plan (`planBound`) and at most one
build, whose header writes each of the `E` early runs (`8 * E`); the rest of
its fixed steps, the build's included, at most `436`. -/
def planRowBound (R E F S : Nat) : Nat := 436 + planBound R F S + 8 * E

/-- One `Tcp.offer`: the row read, ticked unless deferred (`121` steps),
planned at most twice (a restart after idle plans again) or its owed reset
moved (`10`). -/
def offerBound (R E F S : Nat) : Nat := 137 + 2 * planRowBound R E F S

/-- `Tcp.choose_len`: the clock and the deferred rows cleared (a walk over
the `n` rows), then a walk over the `n` rows offering each at most twice (a
row offered once to move its owed reset, then again for its own segment). -/
def chooseLenBound (n R E F S : Nat) : Nat := 12 + 2 * n + n * (1 + 2 * offerBound R E F S)

/-- `prepare`: one step, `Tcp.choose_len`, and the request of the reset or
the row chosen. -/
def prepareBound (n R E F S : Nat) : Nat := 9 + chooseLenBound n R E F S

end StackWork.Tcp
