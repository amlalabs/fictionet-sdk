import IpLayer.Lemmas.Host.AddrsValid

/-! # Which addresses `Ip::addrs_valid` refuses

`addrs_valid_answers` states the answer in the numbers of the addresses: which networks they are
in, and the broadcast address of each network in the list. `broadcastOf4_iff`, `addr4Ok_iff` and
`same_network4_iff` say in the same numbers what the proofs of the host say of bits. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `a` is the broadcast address of the network of `c`: its network number, and ones for the host
number (RFC 1122 3.2.1.3 (d)). A prefix of 31 or 32 has none (RFC 3021). -/
def BroadcastOf4 (c : Cidr4) (a : Nat) : Prop :=
  let size := 2 ^ (32 - c.«prefix».val)
  c.«prefix».val < 31 ∧ a = c.address.val / size * size + (size - 1)

/-- No host may hold the IPv4 address `c` in the list `all`: a prefix over 32, an address of 0/8 or
127/8, a group or a reserved one, on a network whose broadcast address is 255.255.255.255, the
broadcast address of a network in the list (RFC 1122 3.2.1.3), or that of the Link-Local prefix (RFC 3927 2.6.2). -/
def NotForHosts4 (all : List Cidr4) (c : Cidr4) : Prop :=
  32 < c.«prefix».val ∨ c.address.val / 2 ^ 24 = 0 ∨ c.address.val / 2 ^ 24 = 127 ∨ 224 ≤ c.address.val / 2 ^ 24 ∨
    BroadcastOf4 c (2 ^ 32 - 1) ∨ c.address.val = 0xA9FEFFFF ∨ ∃ other ∈ all, BroadcastOf4 other c.address.val

/-- No host may hold the IPv6 address `c`: a prefix over 128, `::`, `::1`, or a group (RFC 4291 2.5.2,
2.5.3, 2.7). -/
def NotForHosts6 (c : Cidr6) : Prop :=
  128 < c.«prefix».val ∨ c.address.val ≤ 1 ∨ c.address.val / 2 ^ 120 = 255

/-- The broadcast address as a number. -/
private theorem directed_val {c : Cidr4} (short : c.«prefix».val < 31) :
    (directed c).toNat =
      c.address.val / 2 ^ (32 - c.«prefix».val) * 2 ^ (32 - c.«prefix».val) + (2 ^ (32 - c.«prefix».val) - 1) := by
  generalize free : 32 - c.«prefix».val = n
  have ones : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have mask (i : Nat) (inside : i < 32) : (maskOf c.«prefix».val).getLsbD i = decide (n ≤ i) := by
    unfold maskOf RfcFormIpReading.ipMask4
    split
    · have : ¬ n ≤ i := by omega
      simp [this]
    · have : i - n < 32 := by omega
      rw [ite_eq_right (by omega), free, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      simp [inside, this]
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt ones]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  show (directed c).getLsbD i = _
  unfold directed RfcFormIpReading.ipDirected
  by_cases inside : i < 32
  · have bit : c.address.bv.getLsbD i = c.address.val.testBit i := rfl
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask i inside, bit]
    by_cases high : n ≤ i
    · have low : ¬ i < n := by omega
      simp [high, low, inside, Nat.add_sub_cancel' high]
    · have low : i < n := by omega
      simp [high, low, inside]
  · have big : c.address.val < 2 ^ i :=
      Nat.lt_of_lt_of_le c.address.hBounds (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt inside))
    have high : n ≤ i := by omega
    have low : ¬ i < n := by omega
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt inside)]
    simp [high, low, Nat.add_sub_cancel' high, Nat.testBit_lt_two_pow big]

/-- The same address as IP's host rules have it. -/
theorem broadcastOf4_iff (c : Cidr4) (a : Nat) :
    BroadcastOf4 c a ↔ c.«prefix».val < 31 ∧ a = (directed c).toNat :=
  and_congr_right fun short => by rw [directed_val short]

/-- The addresses the proofs call good are those a host may hold. -/
theorem addr4Ok_iff (all : List Cidr4) (c : Cidr4) : Addr4Ok all c ↔ ¬ NotForHosts4 all c := by
  simp only [NotForHosts4, broadcastOf4_iff, not_or, not_and, not_exists, not_lt, not_le]
  constructor
  · rintro ⟨size, zero, loop, below, linkLocal, limited, others⟩
    exact ⟨size, zero, loop, below, fun short same => limited short same.symm, linkLocal, others⟩
  · rintro ⟨size, zero, loop, below, limited, linkLocal, others⟩
    exact ⟨size, zero, loop, below, linkLocal, fun short same => limited short same.symm, others⟩

/-- Two addresses agree under the mask of a prefix exactly when their network numbers are the same. -/
theorem same_network4_iff (a b : BitVec 32) (length : Nat) (fits : length ≤ 32) :
    a &&& maskOf length = b &&& maskOf length ↔ a.toNat / 2 ^ (32 - length) = b.toNat / 2 ^ (32 - length) := by
  have shape : ∀ k : Fin 33, RfcFormIpReading.ipMask4 k.val = BitVec.allOnes 32 <<< (32 - k.val) := by decide
  have mask : maskOf length = BitVec.allOnes 32 <<< (32 - length) := shape ⟨length, by omega⟩
  have shifted (x : BitVec 32) : x &&& maskOf length = (x >>> (32 - length)) <<< (32 - length) := by
    rw [mask]; ext i h; simp [BitVec.getElem_shiftLeft]; grind
  have back (x : BitVec 32) : (x &&& maskOf length) >>> (32 - length) = x >>> (32 - length) := by
    rw [mask]; ext i h; simp [BitVec.getElem_ushiftRight]; grind
  have value (x : BitVec 32) : (x >>> (32 - length) : BitVec 32).toNat = x.toNat / 2 ^ (32 - length) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro same
    have := congrArg (fun x : BitVec 32 => (x >>> (32 - length) : BitVec 32).toNat) same
    simpa only [back, value] using this
  · intro same
    rw [shifted, shifted, BitVec.eq_of_toNat_eq ((value a).trans (same.trans (value b).symm))]

private theorem addr6Ok_iff (c : Cidr6) : Addr6Ok c ↔ ¬ NotForHosts6 c := by
  unfold Addr6Ok NotForHosts6; omega

/-- `Ip::addrs_valid` always answers, and false exactly when one of the addresses is one no host may
hold in that list. -/
theorem addrs_valid_answers (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) :
    ∃ answer, Ip.addrs_valid mem addrs4 addrs6 = ok answer ∧
      (answer = false ↔ (∃ c ∈ addrs4.val, NotForHosts4 addrs4.val c) ∨ ∃ c ∈ addrs6.val, NotForHosts6 c) := by
  obtain ⟨answer, run, reads⟩ := Library.ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  refine ⟨answer, run, ?_⟩
  rw [← Bool.not_eq_true, reads]
  simp only [addr4Ok_iff, addr6Ok_iff, not_and_or, not_forall, not_not, exists_prop]


end IpLayerTop
