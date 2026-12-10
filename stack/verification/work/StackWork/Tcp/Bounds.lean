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

/-! ## Arrive-host lane -/

/-- `arrive`: the segment decoded (`L` octets), its row found (three scans of the `n` rows), the
row-level steps (`K` each, four at most); an ICMP error: a scan, the flight's `F` groups. -/
def arriveBound (n F L K : Nat) : Nat := 20 * n + 12 * L + 4 * K + 18 * F + 4000

/-- `arrive_with_mtu`: `arrive` with the device's MTU for the MSS of a passive open. -/
def arriveWithMtuBound (n F L K : Nat) : Nat := 20 * n + 12 * L + 4 * K + 18 * F + 4000
/-! ## Calls lane -/

/-- `new`: the configuration checked, the arenas checked (one scan of the
`n` rows, two window shifts a row) and every row reset (a second scan). -/
def newBound (n : Nat) : Nat := 57 * n + 20

/-- `host_call`, `host_call_with_mtu`: the clock stepped, then one request;
the largest is an active open, which scans the `n` rows for a connection
with the same ends and the owed ring's `O` places for a reset owed to them,
or a setting that hashes the ends again. -/
def hostCallBound (n O : Nat) : Nat := 3 * n + 3 * O + 350

/-- `seat`: the row's buffers checked, the row reset and put in its place. -/
def seatBound : Nat := 20

/-- `unseat`: the row taken out of its place. -/
def unseatBound : Nat := 9

/-- `set_cookie_key`: the cookie codecs set. -/
def setCookieKeyBound : Nat := 3

/-- `send_room`: the row's send room read. -/
def sendRoomBound : Nat := 8

/-- `readable`: the row's received octets read. -/
def readableBound : Nat := 8

/-- `status`: the row's status read. -/
def statusBound : Nat := 10

/-- `close_at`: a CLOSE on one row. -/
def closeAtBound : Nat := 30

/-- `abort_at`: an ABORT on one row. -/
def abortAtBound : Nat := 139

/-- `row_ready`: one row read. -/
def rowReadyBound : Nat := 2

/-- `row_state`: one row read. -/
def rowStateBound : Nat := 3

/-- `row_may_send`: one row read. -/
def rowMaySendBound : Nat := 2

/-- `row_may_recv`: one row read. -/
def rowMayRecvBound : Nat := 2

/-- `row_can_send`: one row read. -/
def rowCanSendBound : Nat := 4

/-- `write_send_at`: the row checked and the `L` octets of data written into
its send buffer, in at most two pieces. -/
def writeSendAtBound (L : Nat) : Nat := 2 * L + 20

/-- `read_recv_at`: the row checked and its received octets copied into the
caller's buffer of `L` octets, in at most two pieces, and consumed. -/
def readRecvAtBound (L : Nat) : Nat := 2 * L + 40

end StackWork.Tcp
