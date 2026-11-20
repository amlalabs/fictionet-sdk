import UdpProtoSpec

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

theorem sumWords_eq (b : Wire.Bytes) :
    (sumWords b).1 = (Wire.words16 b).sum ∧ (sumWords b).2 = b.length := by
  fun_induction sumWords b with
  | case1 => simp [Wire.words16]
  | case2 a => simp [Wire.words16]
  | case3 a b rest r ih =>
    change a.val * 256 + b.val + (sumWords rest).1 = _ ∧
      2 + (sumWords rest).2 = _
    rw [ih.1, ih.2]
    constructor
    · simp [Wire.words16]
    · simp only [List.length_cons]; omega

theorem wordSum_bound (b : Wire.Bytes) : (sumWords b).1 ≤ 65535 * b.length := by
  fun_induction sumWords b with
  | case1 => simp
  | case2 a =>
    have : a.val < 256 := by have := a.hmax; scalar_tac
    simp only [List.length_cons, List.length_nil]
    omega
  | case3 a b rest r ih =>
    have : a.val < 256 := by have := a.hmax; scalar_tac
    have : b.val < 256 := by have := b.hmax; scalar_tac
    change a.val * 256 + b.val + (sumWords rest).1 ≤ _
    simp only [List.length_cons]
    omega

/-- One unit for each carry-fold test, including the final test. -/
def foldCount (n : Nat) : Nat :=
  if h : n < 65536 then 1 else 1 + foldCount (n % 65536 + n / 65536)
termination_by n
decreasing_by omega

theorem foldCount_bound (n : Nat) : foldCount n ≤ n / 65535 + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [foldCount]
    split
    · omega
    · rename_i hn
      have dec : n % 65536 + n / 65536 < n := by omega
      have := ih _ dec
      omega

/-- A counted evaluation of the protocol's Internet checksum. -/
def checksum (b : Wire.Bytes) : Nat × Nat :=
  let r := sumWords b
  (65535 - Wire.foldCarries r.1, r.2 + foldCount r.1)

theorem checksum_eq (b : Wire.Bytes) : (checksum b).1 = Wire.internetChecksum b := by
  simp [checksum, (sumWords_eq b).1, Wire.internetChecksum, Wire.onesSum]

theorem checksum_bound (b : Wire.Bytes) : (checksum b).2 ≤ 2 * b.length + 2 := by
  have hf := foldCount_bound (sumWords b).1
  have hs := wordSum_bound b
  simp only [checksum, (sumWords_eq b).2]
  omega

theorem pseudoHeader_length (a : IpAddrs) (n : Nat) : (pseudoHeader a n).length ≤ 40 := by
  cases a <;> simp_all [pseudoHeader]

theorem zeroChecksumField_length (b : Bytes) : (zeroChecksumField b).length ≤ b.length + 2 := by
  simp only [zeroChecksumField, List.length_append, List.length_cons, List.length_nil,
    List.length_take, List.length_drop]
  omega

/-- Count constructing, converting and summing the checksum input. All
three traversals are charged, even when an implementation can fuse them.
IP addresses have their RFC widths; no packet-size cap is used. -/
def computed (a : IpAddrs) (b : Bytes) : Nat × Nat :=
  let input := pseudoHeader a b.length ++ zeroChecksumField b
  let r := checksum (toWire input)
  (r.1, 64 + 4 * b.length + 2 * input.length + r.2)

theorem computed_eq (a : IpAddrs) (b : Bytes) : (computed a b).1 = computedChecksum a b :=
  checksum_eq _

theorem computed_bound (a : IpAddrs) (b : Bytes) :
    (computed a b).2 ≤ 8 * b.length + 234 := by
  have hp := pseudoHeader_length a b.length
  have hz := zeroChecksumField_length b
  have hc := checksum_bound (toWire (pseudoHeader a b.length ++ zeroChecksumField b))
  have len : (toWire (pseudoHeader a b.length ++ zeroChecksumField b)).length =
      (pseudoHeader a b.length).length + (zeroChecksumField b).length := by
    simp [toWire]
  rw [len] at hc
  simp only [computed, List.length_append]
  omega

/-- Header matching examines at most eight cells, independent of the
payload. The returned value is the actual protocol header decoder. -/
def decode (b : Bytes) : Except RecvError Header × Nat :=
  (decodeHeader b, min b.length headerLen + 1)

theorem decode_bound (b : Bytes) : (decode b).1 = decodeHeader b ∧ (decode b).2 ≤ 9 := by
  exact ⟨rfl, by simp only [decode, headerLen]; omega⟩

#print axioms computed_eq
#print axioms computed_bound
#print axioms decode_bound

end Udp.Work
