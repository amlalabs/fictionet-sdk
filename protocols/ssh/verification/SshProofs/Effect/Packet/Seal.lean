import SshProofs.Effect.Packet.Framing

/-! # Effect lemma for `packet.seal` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshPacket

open Ssh SshPacketFacts

/-! ## Bytes and the MAC -/

/-- A Rust byte as a spec byte. -/
def oct (b : U8) : UInt8 := UInt8.ofBitVec b.bv

def octs (l : List U8) : Bytes := l.map oct

@[simp] theorem oct_toNat (b : U8) : (oct b).toNat = b.val := rfl

theorem uint8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := UInt8.toNat_inj.mp h

@[simp] theorem octs_length (l : List U8) : (octs l).length = l.length := List.length_map _

theorem octs_append (a b : List U8) : octs (a ++ b) = octs a ++ octs b := List.map_append

theorem octs_take (l : List U8) (n : Nat) : octs (l.take n) = (octs l).take n := List.map_take

theorem octs_drop (l : List U8) (n : Nat) : octs (l.drop n) = (octs l).drop n := List.map_drop

theorem byte_toNat (k : Nat) : (UInt8.ofBitVec (Wire.byte k).bv).toNat = k % 256 :=
  Wire.byte_val k

/-- The four bytes of `n mod 2^32`, most significant first. -/
theorem beNat4 (n : Nat) :
    beNat 4 n = [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256),
      UInt8.ofNat n] := by
  simp only [beNat, Wire.beBytes, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_⟩ <;>
    rw [byte_toNat, UInt8.toNat_ofNat'] <;> norm_num

/-- The MAC law: the instance computes `mac`, writing tags of `macLen`
bytes (RFC 4253 section 6.4: "mac = MAC(key, sequence_number ||
unencrypted_packet)"). It is the contract of the caller's MAC, not of this
module. -/
structure MacLaw {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (macLen : Nat) : Prop where
  sign : ∀ (seq : U32) (p tag : Slice U8), tag.length = macLen →
    I.sign m seq p tag ⦃ t => t.length = tag.length ∧ octs t.val = mac seq.val (octs p.val) ⦄
  check : ∀ (seq : U32) (p tag : Slice U8),
    I.check m seq p tag ⦃ b => b = decide (octs tag.val = mac seq.val (octs p.val)) ⦄

/-- The spec framing of a Rust framing and its MAC. -/
def specFraming (fr : packet.Framing) (mac : Nat → Bytes → Bytes) : Framing :=
  ⟨fr.block.val, fr.mac_len.val, mac⟩

/-- Writing the first five bytes of a list of at least five. -/
theorem set5 (l : List U8) (h : 5 ≤ l.length) (a b c d e : U8) :
    (((((l.set 0 a).set 1 b).set 2 c).set 3 d).set 4 e) = [a, b, c, d, e] ++ l.drop 5 := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _, _ => simp

/-- Postcondition of a successful `packet.seal`. -/
structure SealedOk (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (t : Usize) (bytes' tag' : Slice U8) : Prop where
  total_eq : t.val = leastTotal fr.block.val L.val
  fits : Fits fr.block.val fr.mac_len.val pm.val L.val (t.val - L.val - 5)
  room : t.val ≤ bytes.length
  unenc_eq : octs (bytes'.val.take t.val) = unencryptedPacket
    (octs ((bytes.val.drop 5).take L.val))
    (octs ((bytes.val.drop (5 + L.val)).take (t.val - L.val - 5)))
  tail_eq : bytes'.val.drop t.val = bytes.val.drop t.val
  tag_len : tag'.length = fr.mac_len.val
  tag_eq : octs tag'.val = mac seq.val (octs (bytes'.val.take t.val))

/-- What `seal` returns. With `some t`: the packet with the least padding,
its first `t` bytes are the unencrypted packet of the payload at offset 5
with the padding taken from the start of the pool after it, the bytes after
it are untouched, and the tag is its MAC. With `none`: nothing is written,
and no packet carries the payload, the buffer cannot hold the least
padding, or the tag is not the MAC length. -/
def Sealed (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8) :
    Option Usize × Slice U8 × Slice U8 → Prop
  | (none, bytes', tag') => bytes' = bytes ∧ tag' = tag ∧
      ((¬ ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p) ∨
        bytes.length < leastTotal fr.block.val L.val ∨ tag.length ≠ fr.mac_len.val)
  | (some t, bytes', tag') => SealedOk fr mac pm seq bytes L t bytes' tag'

/-- The header `seal` writes is the spec's: packet_length and padding_length
of a packet of `t` bytes carrying `L` payload bytes. -/
theorem header_bytes (len : U32) (L p t : Nat) (hlen : len.val = t - 4) (ht : t = 5 + L + p)
    (hp : p ≤ 255) (k : U32) (hk : k.val = len.val / 16777216) (k1 : U32)
    (hk1 : k1.val = len.val / 65536) (k2 : U32) (hk2 : k2.val = len.val / 256) (e : Usize)
    (he : e.val = p) :
    octs [UScalar.cast .U8 k, UScalar.cast .U8 k1, UScalar.cast .U8 k2, UScalar.cast .U8 len,
      UScalar.cast .U8 e] = beNat 4 (1 + L + p) ++ [UInt8.ofNat p] := by
  rw [beNat4]
  simp only [octs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, ?_⟩
  · simp only [oct_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', UScalarTy.numBits]; omega
  · simp only [oct_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', UScalarTy.numBits]; omega
  · simp only [oct_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', UScalarTy.numBits]; omega
  · refine ⟨uint8_eq ?_, uint8_eq ?_⟩ <;>
      simp only [oct_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', UScalarTy.numBits] <;> omega

theorem seal_spec {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8) :
    packet.seal I fr m pm seq bytes L tag ⦃ r => Sealed fr mac pm seq bytes L tag r ⦄ := by
  unfold packet.seal
  simp only [packet.HEADER_LEN]
  step with packet_len_spec
  rcases o with _ | total
  · simp only [WP.spec_ok, Sealed, true_and]
    exact Or.inl o_post
  · obtain ⟨ht, hfits⟩ := o_post
    have hfl := fits_least _ _ _ _ hfits
    have h4 := hfl.pad_min
    have h255 := hfl.pad_max
    have halign := hfl.aligned
    have hmin := hfl.packet_min
    have hfit := hfl.len_u32
    have hpm := hfl.fits_pm
    rw [← ht] at h4 h255 halign hmin hfit hpm
    simp only
    split
    · rename_i hshort
      simp only [WP.spec_ok, Sealed, true_and]
      refine Or.inr (Or.inl ?_)
      rw [← ht]
      simpa [Slice.len_val] using hshort
    · rename_i hroom
      have hroom' : total.val ≤ bytes.length := by
        have := mt (UScalar.lt_equiv _ _).mpr hroom
        rw [Slice.len_val] at this
        omega
      split
      · rename_i hne
        simp only [WP.spec_ok, Sealed, true_and]
        refine Or.inr (Or.inr ?_)
        intro heq
        have : tag.len = fr.mac_len := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact heq)
        simp [this] at hne
      · rename_i heq
        have htag : tag.length = fr.mac_len.val := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
          rw [← heq, Slice.len_val]
        have h16 : 16 ≤ total.val := by omega
        have hp : total.val - 4 < 2 ^ 32 := by omega
        step*
        all_goals try (simp only [*, Slice.set_length]; scalar_tac)
        step with law.sign seq s tag htag
        have hb5 : bytes5.val = [i4, i6, i8, i9, i12] ++ bytes.val.drop 5 := by
          rw [bytes5_post, bytes4_post, bytes3_post, bytes2_post, bytes1_post]
          simp only [Slice.set_val_eq]
          exact set5 bytes.val (by scalar_tac) _ _ _ _ _
        have hp5 : total.val - 5 = L.val + (total.val - L.val - 5) := by omega
        have htake : bytes5.val.take total.val = [i4, i6, i8, i9, i12] ++
            ((bytes.val.drop 5).take L.val ++
              (bytes.val.drop (5 + L.val)).take (total.val - L.val - 5)) := by
          rw [hb5, List.take_append]
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_of_length_le
            (show [i4, i6, i8, i9, i12].length ≤ total.val by simp; omega)]
          rw [hp5, List.take_add, List.drop_drop]
        have hs : s.val = bytes5.val.take total.val := by
          rw [s_post, List.slice_zero_j]
        have hlenL : ((bytes.val.drop 5).take L.val).length = L.val := by
          simp only [List.length_take, List.length_drop]; scalar_tac
        have hlenP : ((bytes.val.drop (5 + L.val)).take (total.val - L.val - 5)).length =
            total.val - L.val - 5 := by
          simp only [List.length_take, List.length_drop]; scalar_tac
        have hlen32 : length.val = total.val - 4 := by
          rw [length_post, UScalar.cast_val_eq, i2_post]
          simp only [UScalarTy.numBits]
          omega
        simp only [Sealed]
        exact {
          total_eq := ht
          fits := {
            pad_min := h4
            pad_max := h255
            aligned := halign
            packet_min := hmin
            len_u32 := hfit
            fits_pm := hpm
          }
          room := hroom'
          unenc_eq := by
            rw [htake, octs_append, octs_append, unencryptedPacket, octs_length, octs_length,
              hlenL, hlenP]
            rw [i4_post, i6_post, i8_post, i9_post, i12_post,
              header_bytes length L.val (total.val - L.val - 5) total.val hlen32 (by omega) h255
                i3 (by rw [i3_post]) i5 (by rw [i5_post]) i7 (by rw [i7_post]) i11
                (by rw [i11_post, i10_post]; omega)]
            simp only [List.append_assoc]
          tail_eq := by
            rw [hb5, List.drop_append, List.drop_drop]
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
              List.drop_eq_nil_of_le (show [i4, i6, i8, i9, i12].length ≤ total.val by simp; omega),
              List.nil_append]
            congr 1
            omega
          tag_len := by rw [tag1_post]; exact htag
          tag_eq := by rw [tag1_post1, hs]
        }

end SshPacket
