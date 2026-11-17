import SshProtoSpec

/-! # The binary packet protocol: facts about the spec

Spec-only facts used by the proofs of `protocols/ssh/src/packet.rs`
(`SshPacket.lean`). This file imports no translation.

`Fits` restates the length rules of `SendPacket` (RFC 4253 section 6) on a
padding length. `leastTotal` is the shortest packet the rules allow for a
payload length; `fits_iff_least` says a payload is carried by some packet
exactly when it is carried by the one of that length, so a sender that pads
as little as allowed frames every payload some packet carries. -/

namespace SshPacketFacts

open Ssh

/-- The length rules of `SendPacket` on the padding length `p` of a packet
carrying `L` payload bytes: block size `bs`, MAC length `ml`, the peer's
size `pm`. -/
def Fits (bs ml pm L p : Nat) : Prop :=
  4 ≤ p ∧ p ≤ 255 ∧ (5 + L + p) % max bs 8 = 0 ∧ max 16 bs ≤ 5 + L + p ∧
    1 + L + p < 2 ^ 32 ∧ 5 + L + p + ml ≤ pm

theorem beNat_length (k n : Nat) : (beNat k n).length = k := by
  unfold beNat
  rw [List.length_map]
  induction k with
  | zero => rfl
  | succ k ih => simp [Wire.beBytes, ih]

theorem unencryptedPacket_length (payload padding : Bytes) :
    (unencryptedPacket payload padding).length = 5 + payload.length + padding.length := by
  simp only [unencryptedPacket, List.length_append, beNat_length, List.length_singleton]

/-- `SendPacket` is `Fits` on the padding, the packet's bytes and its MAC. -/
theorem sendPacket_iff (f : Framing) (pm seq : Nat) (payload u m : Bytes) :
    SendPacket f pm seq payload u m ↔
      ∃ padding : Bytes, Fits f.blockSize f.macLen pm payload.length padding.length ∧
        u = unencryptedPacket payload padding ∧ m = f.mac seq u ∧ m.length = f.macLen := by
  constructor
  · rintro ⟨padding, h4, h255, halign, hmin, hfit, hu, hm, hml, hmax⟩
    refine ⟨padding, ⟨h4, h255, halign, hmin, hfit, ?_⟩, hu, hm, hml⟩
    rw [hu, unencryptedPacket_length] at hmax
    omega
  · rintro ⟨padding, ⟨h4, h255, halign, hmin, hfit, hmax⟩, hu, hm, hml⟩
    refine ⟨padding, h4, h255, halign, hmin, hfit, hu, hm, hml, ?_⟩
    rw [hu, unencryptedPacket_length, hml]
    omega

/-- The least multiple of `a` that is at least `t`. -/
def roundUp (a t : Nat) : Nat := if t % a = 0 then t else t + (a - t % a)

theorem roundUp_spec (a t : Nat) (ha : 0 < a) :
    roundUp a t % a = 0 ∧ t ≤ roundUp a t ∧ roundUp a t < t + a ∧
      ∀ T, T % a = 0 → t ≤ T → roundUp a t ≤ T := by
  have hd := Nat.div_add_mod t a
  have hr := Nat.mod_lt t ha
  unfold roundUp
  split
  · rename_i h0
    exact ⟨h0, Nat.le_refl _, by omega, fun _ _ h => h⟩
  · rename_i h0
    have ht : t + (a - t % a) = a * (t / a + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨?_, by omega, by omega, ?_⟩
    · rw [ht]; exact Nat.mul_mod_right _ _
    · intro T hT hle
      have hT' := Nat.div_add_mod T a
      rw [hT, Nat.add_zero] at hT'
      have hlt : a * (t / a) < a * (T / a) := by omega
      have hq : t / a < T / a := Nat.lt_of_mul_lt_mul_left hlt
      have hm : a * (t / a + 1) ≤ a * (T / a) := Nat.mul_le_mul_left _ hq
      omega

/-- The shortest packet for `L` payload bytes under block size `bs`: at
least four bytes of padding, at least `max 16 bs` bytes, aligned. -/
def leastTotal (bs L : Nat) : Nat := roundUp (max bs 8) (max (L + 9) (max 16 bs))

theorem leastTotal_spec (bs L : Nat) :
    leastTotal bs L % max bs 8 = 0 ∧ max (L + 9) (max 16 bs) ≤ leastTotal bs L ∧
      ∀ T, T % max bs 8 = 0 → max (L + 9) (max 16 bs) ≤ T → leastTotal bs L ≤ T := by
  obtain ⟨h1, h2, _, h4⟩ := roundUp_spec (max bs 8) (max (L + 9) (max 16 bs)) (by omega)
  exact ⟨h1, h2, h4⟩

/-- Some padding fits exactly when the least one does. -/
theorem fits_iff_least (bs ml pm L : Nat) :
    (∃ p, Fits bs ml pm L p) ↔
      (leastTotal bs L - L - 5 ≤ 255 ∧ leastTotal bs L - 4 < 2 ^ 32 ∧ leastTotal bs L + ml ≤ pm) := by
  obtain ⟨halign, hlow, hmin⟩ := leastTotal_spec bs L
  constructor
  · rintro ⟨p, h4, h255, ha, hm, hf, hpm⟩
    have hle := hmin (5 + L + p) ha (by omega)
    omega
  · rintro ⟨h255, hf, hpm⟩
    refine ⟨leastTotal bs L - L - 5, by omega, h255, ?_, by omega, by omega, by omega⟩
    have : 5 + L + (leastTotal bs L - L - 5) = leastTotal bs L := by omega
    rw [this]
    exact halign

/-- A packet with the least padding is one `SendPacket` allows when some
packet carries the payload. -/
theorem fits_least (bs ml pm L : Nat) (h : ∃ p, Fits bs ml pm L p) :
    Fits bs ml pm L (leastTotal bs L - L - 5) := by
  obtain ⟨h255, hf, hpm⟩ := (fits_iff_least bs ml pm L).mp h
  obtain ⟨halign, hlow, _⟩ := leastTotal_spec bs L
  refine ⟨by omega, h255, ?_, by omega, by omega, by omega⟩
  have : 5 + L + (leastTotal bs L - L - 5) = leastTotal bs L := by omega
  rw [this]
  exact halign

/-- `RecvPacketForm` on the bytes of the packet: a header whose packet_length
is the rest of the packet and whose padding length leaves the payload, an
aligned length, and a matching MAC within the limit. -/
theorem recvPacketForm_iff (f : Framing) (limit seq : Nat) (payload unenc mac : Bytes) :
    RecvPacketForm f limit seq payload unenc mac ↔
      ∃ padding : Bytes, padding.length ≤ 255 ∧
        (5 + payload.length + padding.length) % f.align = 0 ∧
        1 + payload.length + padding.length < 2 ^ 32 ∧
        unenc = unencryptedPacket payload padding ∧
        mac = f.mac seq unenc ∧ mac.length = f.macLen ∧
        5 + payload.length + padding.length + f.macLen ≤ limit := by
  constructor
  · rintro ⟨padding, h255, ha, hf, hu, hm, hml, hl⟩
    refine ⟨padding, h255, ha, hf, hu, hm, hml, ?_⟩
    rw [hu, unencryptedPacket_length, hml] at hl
    exact hl
  · rintro ⟨padding, h255, ha, hf, hu, hm, hml, hl⟩
    refine ⟨padding, h255, ha, hf, hu, hm, hml, ?_⟩
    rw [hu, unencryptedPacket_length, hml]
    exact hl

end SshPacketFacts
