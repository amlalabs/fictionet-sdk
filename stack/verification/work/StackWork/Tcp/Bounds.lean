/-! # The work bounds of TCP's calls

Each bound is numerals over the sizes it names, and nothing else:

* `n`: the rows (the row table's `count`);
* `O`: the places of the owed ring;
* `R`, `E`: the places of a row's scoreboard and of its table of early runs;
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

/-! ## Write lane -/

/-- `emit`: the segment `prepare` chose written into `out` (`L` octets): an owed
reset, or the row's segment with its SACK blocks (the `E` early runs) and its
text copied from the send buffer, then the row updated as sent: a
retransmission or repair in the flight table (its `F` groups), a resend
checked against the scoreboard (its `R` runs), the new text recorded. -/
def emitBound (F R E L : Nat) : Nat := 21000 + 30 * F + 3 * R + 8 * E + 100 * L

/-- `unsent`: the segment `prepare` chose dropped: an owed reset, or the row
updated as if sent (its `F` flight groups, its `R` SACKed runs) and refused. -/
def unsentBound (F R : Nat) : Nat := 10000 + 30 * F + 3 * R

/-- `Tcp.too_large_chosen`: the chosen row's segment size lowered to the
path's, then, unless that shrank it, the segment dropped as unsent. -/
def tooLargeChosenBound (F R : Nat) : Nat := 10000 + 30 * F + 3 * R

end StackWork.Tcp
