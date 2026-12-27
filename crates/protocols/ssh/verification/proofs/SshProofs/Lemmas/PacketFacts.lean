import SshProtoSpec
import SshProtoSpec.Tail6

/-! # The binary packet protocol: facts about the spec

Spec-only facts used by the proofs of `crates/protocols/ssh/src/packet.rs`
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
structure Fits (bs ml pm L p : Nat) : Prop where
  pad_min : 4 ≤ p
  pad_max : p ≤ 255
  aligned : (5 + L + p) % max bs 8 = 0
  packet_min : max 16 bs ≤ 5 + L + p
  len_u32 : 1 + L + p < 2 ^ 32
  fits_pm : 5 + L + p + ml ≤ pm

theorem beNat_length (k n : Nat) : (beNat k n).length = k := by
  unfold beNat
  rw [List.length_map]
  induction k with
  | zero => rfl
  | succ k ih => simp [Wire.beBytes, ih]

theorem unencryptedPacket_length (payload padding : Bytes) :
    (unencryptedPacket payload padding).length = 5 + payload.length + padding.length := by
  simp only [unencryptedPacket, List.length_append, beNat_length, List.length_singleton]

/-- Named fields of `SendPacket`, factored through `Fits`. -/
structure SendPacketFields (f : Framing) (pm seq : Nat) (payload u m padding : Bytes) : Prop where
  fits : Fits f.blockSize f.macLen pm payload.length padding.length
  unenc_eq : u = unencryptedPacket payload padding
  mac_eq : m = f.mac seq u
  mac_len : m.length = f.macLen

/-- `SendPacket` is `Fits` on the padding, the packet's bytes and its MAC. -/
theorem sendPacket_iff (f : Framing) (pm seq : Nat) (payload u m : Bytes) :
    SendPacket f pm seq payload u m ↔ ∃ padding : Bytes, SendPacketFields f pm seq payload u m padding := by
  constructor
  · intro ⟨padding, h⟩
    have h4 := h.1
    have h255 := h.2.1
    have halign := h.2.2.1
    have r1 := h.2.2.2
    have hmin := r1.1
    have hfit := r1.2.1
    have hu := r1.2.2.1
    have r2 := r1.2.2.2
    have hm := r2.1
    have hml := r2.2.1
    have hmax := r2.2.2
    rw [hu, unencryptedPacket_length] at hmax
    exact ⟨padding, {
      fits := {
        pad_min := h4
        pad_max := h255
        aligned := halign
        packet_min := hmin
        len_u32 := hfit
        fits_pm := by omega
      }
      unenc_eq := hu
      mac_eq := hm
      mac_len := hml
    }⟩
  · intro ⟨padding, sf⟩
    have hmax := sf.fits.fits_pm
    have hlen : u.length + m.length ≤ pm := by
      rw [sf.unenc_eq, unencryptedPacket_length, sf.mac_len]
      omega
    exact ⟨padding,
      And.intro sf.fits.pad_min <|
      And.intro sf.fits.pad_max <|
      And.intro sf.fits.aligned <|
      And.intro sf.fits.packet_min <|
      And.intro sf.fits.len_u32 <|
      And.intro sf.unenc_eq <|
      And.intro sf.mac_eq <|
      And.intro sf.mac_len hlen⟩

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
  · rintro ⟨p, hf⟩
    have h4 := hf.pad_min
    have h255 := hf.pad_max
    have ha := hf.aligned
    have hm := hf.packet_min
    have hfit := hf.len_u32
    have hpm := hf.fits_pm
    have hle := hmin (5 + L + p) ha (by omega)
    omega
  · rintro ⟨h255, hf, hpm⟩
    refine ⟨leastTotal bs L - L - 5, {
      pad_min := by omega
      pad_max := h255
      aligned := by
        have : 5 + L + (leastTotal bs L - L - 5) = leastTotal bs L := by omega
        rw [this]
        exact halign
      packet_min := by omega
      len_u32 := by omega
      fits_pm := by omega
    }⟩

/-- A packet with the least padding is one `SendPacket` allows when some
packet carries the payload. -/
theorem fits_least (bs ml pm L : Nat) (h : ∃ p, Fits bs ml pm L p) :
    Fits bs ml pm L (leastTotal bs L - L - 5) := by
  obtain ⟨h255, hf, hpm⟩ := (fits_iff_least bs ml pm L).mp h
  obtain ⟨halign, hlow, _⟩ := leastTotal_spec bs L
  exact {
    pad_min := by omega
    pad_max := h255
    aligned := by
      have : 5 + L + (leastTotal bs L - L - 5) = leastTotal bs L := by omega
      rw [this]
      exact halign
    packet_min := by omega
    len_u32 := by omega
    fits_pm := by omega
  }

/-- Named fields of `RecvPacketForm`. -/
structure RecvPacketFields (f : Framing) (limit seq : Nat) (payload unenc mac padding : Bytes) : Prop where
  pad_max : padding.length ≤ 255
  aligned : (5 + payload.length + padding.length) % f.align = 0
  len_u32 : 1 + payload.length + padding.length < 2 ^ 32
  unenc_eq : unenc = unencryptedPacket payload padding
  mac_eq : mac = f.mac seq unenc
  mac_len : mac.length = f.macLen
  within_limit : 5 + payload.length + padding.length + f.macLen ≤ limit

/-- `RecvPacketForm` on the bytes of the packet: a header whose packet_length
is the rest of the packet and whose padding length leaves the payload, an
aligned length, and a matching MAC within the limit. -/
theorem recvPacketForm_iff (f : Framing) (limit seq : Nat) (payload unenc mac : Bytes) :
    RecvPacketForm f limit seq payload unenc mac ↔
      ∃ padding : Bytes, RecvPacketFields f limit seq payload unenc mac padding := by
  constructor
  · intro ⟨padding, h⟩
    have h255 := h.1
    have ha := h.2.1
    have hf := h.2.2.1
    have r1 := h.2.2.2
    have hu := r1.1
    have hm := r1.2.1
    have hml := r1.2.2.1
    have hl := r1.2.2.2
    rw [hu, unencryptedPacket_length, hml] at hl
    exact ⟨padding, {
      pad_max := h255
      aligned := ha
      len_u32 := hf
      unenc_eq := hu
      mac_eq := hm
      mac_len := hml
      within_limit := hl
    }⟩
  · intro ⟨padding, rf⟩
    have hl : unenc.length + mac.length ≤ limit := by
      rw [rf.unenc_eq, unencryptedPacket_length, rf.mac_len]
      exact rf.within_limit
    exact ⟨padding,
      And.intro rf.pad_max <|
      And.intro rf.aligned <|
      And.intro rf.len_u32 <|
      And.intro rf.unenc_eq <|
      And.intro rf.mac_eq <|
      And.intro rf.mac_len hl⟩

end SshPacketFacts
