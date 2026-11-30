import Udp.Spec.ProtoSpec

section

/-! Work is counted in list-cell visits and fixed-width field operations.
The checksum evaluator below executes the same word and carry recursions
as the protocol specification. This is a mathematical operation count,
not a statement about generated instruction counts or allocator latency.
-/

namespace Udp.Work

/-- The word sum and the number of byte cells inspected. -/
def sumWords : Wire.Bytes → Nat × Nat
  | [] => (0, 0)
  | [a] => (a.val * 256, 1)
  | a :: b :: rest =>
      let r := sumWords rest
      (a.val * 256 + b.val + r.1, 2 + r.2)

/-- One unit for each carry-fold test, including the final test. -/
def foldCount (n : Nat) : Nat :=
  if h : n < 65536 then 1 else 1 + foldCount (n % 65536 + n / 65536)
termination_by n
decreasing_by omega

/-- A counted evaluation of the protocol's Internet checksum. -/
def checksum (b : Wire.Bytes) : Nat × Nat :=
  let r := sumWords b
  (65535 - Wire.foldCarries r.1, r.2 + foldCount r.1)

/-- Count constructing, converting and summing the checksum input. All
three traversals are charged, even when an implementation can fuse them.
IP addresses have their RFC widths; no packet-size cap is used. -/
def computed (a : IpAddrs) (b : Bytes) : Nat × Nat :=
  let input := pseudoHeader a b.length ++ zeroChecksumField b
  let r := checksum (toWire input)
  (r.1, 64 + 4 * b.length + 2 * input.length + r.2)

/-- Header matching examines at most eight cells, independent of the
payload. The returned value is the actual protocol header decoder. -/
def decode (b : Bytes) : Except RecvError Header × Nat :=
  (decodeHeader b, min b.length headerLen + 1)

end Udp.Work

end
