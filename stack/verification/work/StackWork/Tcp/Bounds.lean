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

end StackWork.Tcp
