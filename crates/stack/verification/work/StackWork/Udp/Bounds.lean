/-! # The work bounds of UDP's calls

Each bound is numerals over the sizes it names: `n` the socket rows, `A` the
longest of the host's address lists, `E` the longest socket queue, `T` the
octets one send queue can hold, `L` the octets of the packet or buffer the call is given. A call's work is counted
by its counted twin (`cargo xtask counted`): one step per translated call,
per loop round and per caller callback, and one per octet copied. -/

namespace StackWork.Udp

/-- `unblocked`: clears every row's deferral mark. -/
def unblockedBound (n : Nat) : Nat := 2 * n + 3

/-- `wake`: up to two scans of the rows. -/
def wakeBound (n : Nat) : Nat := 4 * n + 5

/-- `deferred`: a fixed number of steps. -/
def deferredBound : Nat := 4

/-- `unsent`: the chosen datagram taken out of its send queue, whose octets and
entries move up. -/
def unsentBound (E T : Nat) : Nat := 4 * T + 5 * E + 24

/-- The calls that do nothing but answer: `refused`, `held`, `held_refused`,
`header`, `want`, `wrap`, `release`. -/
def answerBound : Nat := 1

/-- `arrive`: a datagram is checked (one pass over its octets), its socket found
(one scan of the rows) and its options and payload queued (one copy of
each, moving the row's waiting runs, `T` octets and `E` entries, at most once);
an ICMP error is matched to the socket that sent the quoted datagram
(one scan of the rows, one look-up of the source address). -/
def arriveBound (n A T E L : Nat) : Nat := 6 * n + 3 * L + A + T * 4 + E * 8 + 300

/-- `prepare`: up to three scans of the rows (deferral marks cleared, the next
sender found, whether its datagram bootstraps). -/
def prepareBound (n : Nat) : Nat := 8 * n + 60

/-- `emit`: the chosen datagram copied (and summed) into `out`, `L` octets,
its header sealed, at most 40 octets of IP options copied and read in front of it; one scan of the rows
(whether it bootstraps); the datagram taken out of its send queue, whose octets and entries move up. -/
def emitBound (n L E T : Nat) : Nat := 2 * n + 2 * L + 4 * T + 5 * E + 680

/-- `check_sources`: the host's source looked up again, then each row's sources
checked: its own address and each of its send queue's `E` entries looked up
in the host's address lists (`A`). -/
def checkSourcesBound (n A E : Nat) : Nat := n * (2 * A + 22 + E * (A + 12)) + 2 * A + 4

/-- `new`: the configuration and the host's addresses checked, the arenas
checked (one scan of the rows, the sizes of each row's two queues read), every
row closed (a second scan). -/
def newBound (n A : Nat) : Nat := 16 * n + 6 * A + 60

/-- `permit_bootstrap`: one scan of the rows for a shared port, then, when the
socket held no permission, each row's send queue of `E` entries walked once. -/
def permitBootstrapBound (n E : Nat) : Nat := n * (E * 8 + 8) + 32

/-- `end_bootstrap`: a fixed number of steps. -/
def endBootstrapBound : Nat := 2

/-- `pull`: a pending IP SEND error handed up and the next datagram whose
lookup failed looked for (each queued datagram read once), or the next sender
found (one or two scans) and, when its datagram may not go, refused and its
socket's sources checked again (`A` the host's address lists, `E` its send
queue). At most one datagram is taken out of its queue. -/
def pullBound (n A E T : Nat) : Nat := n * (4 * E + 15) + 4 * T + 3 * A + 220 + E * (A + 17)

/-- `call`, one request of the socket API: a bind (with an ephemeral port, up to
64512 tries, each a scan of the rows), a send (a try at each row, each
copying the `L` octets of data and at most 40 of IP options, and moving the
row's waiting runs, `T` octets and `E` entries, at most once), a receive (one copy into the caller's
buffer of `O` octets), a close, a query or a bootstrap request. -/
def callBound (n A T E L O : Nat) : Nat :=
  64512 * (8 * n + 3) + 7 * n + 3 * A + 500 + E * (A + 12) + n * (T * 4 + E * 8 + 68 + L) + T * 4 + E * 8 + L + 2 * O +
    n * (E * 8 + 8)

end StackWork.Udp
