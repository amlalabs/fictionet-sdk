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

/-- `arrive`: a segment checked and decoded (a pass over its `L` octets and its options), its row
found (at most three scans of the `n` rows, a bucket of the flow table), the row ticked and the
segment taken by the row step (`K`, at most four row-level steps: the row step, the SYN cookie's
accept and seat, SND.UNA's advance); an ICMP error matched to its connection (a scan of the rows)
and, for a smaller MTU, the flight's `F` groups walked again. -/
def arriveBound (n F L K : Nat) : Nat := 20 * n + 12 * L + 4 * K + 18 * F + 4000

/-- `arrive_with_mtu`: `arrive` with the device's MTU for the MSS of a passive open. -/
def arriveWithMtuBound (n F L K : Nat) : Nat := 20 * n + 12 * L + 4 * K + 18 * F + 4000

end StackWork.Tcp
