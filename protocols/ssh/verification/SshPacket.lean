import FictionetProtoSsh
import SshPacketFacts

/-! # The binary packet protocol over the translation

`protocols/ssh/src/packet.rs` against `SendPacket` and `RecvPacketForm`
(RFC 4253 sections 6 and 6.4). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshPacket

open Ssh SshPacketFacts

theorem usize_bits : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x usize_bits

theorem align_spec (fr : packet.Framing) :
    packet.align fr ⦃ a => a.val = max fr.block.val 8 ⦄ := by
  have hc := cast_u64 fr.block
  unfold packet.align
  simp only [lift, bind_ok, packet.MIN_ALIGN]
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem smallest_spec (fr : packet.Framing) :
    packet.smallest fr ⦃ a => a.val = max 16 fr.block.val ⦄ := by
  have hc := cast_u64 fr.block
  unfold packet.smallest
  simp only [lift, bind_ok, packet.MIN_PACKET]
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem floor_spec (fr : packet.Framing) (payload : U64) (h : payload.val < 2 ^ 32) :
    packet.floor fr payload ⦃ t => t.val = max (payload.val + 9) (max 16 fr.block.val) ⦄ := by
  have h5 : (UScalar.cast .U64 packet.HEADER_LEN).val = 5 := by
    rw [cast_u64]; simp [packet.HEADER_LEN]
  unfold packet.floor
  simp only [lift, bind_ok, packet.MIN_PADDING]
  step*
  step with smallest_spec
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem round_up_spec (total a : U64) (ha : 0 < a.val)
    (h : total.val % a.val = 0 ∨ total.val + a.val ≤ U64.max) :
    packet.round_up total a ⦃ t => t.val = roundUp a.val total.val ⦄ := by
  have hr := Nat.mod_lt total.val ha
  unfold packet.round_up
  step*
  · have : over.val = 0 := by simp [*]
    simp only [roundUp]
    split <;> omega
  · have hne : over.val ≠ 0 := fun hz => by simp_all
    rcases h with h | h
    · omega
    · scalar_tac
  · have hne : over.val ≠ 0 := fun hz => by simp_all
    simp only [roundUp]
    split <;> scalar_tac

/-- What `packet_len` returns: the length of the packet with the least
padding when some packet carries the payload, and `none` when none does. -/
def PacketLen (fr : packet.Framing) (pm L : Usize) : Option Usize → Prop
  | none => ¬ ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p
  | some t => t.val = leastTotal fr.block.val L.val ∧
      ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p

theorem packet_len_spec (fr : packet.Framing) (pm L : Usize) :
    packet.packet_len fr pm L ⦃ r => PacketLen fr pm L r ⦄ := by
  have hL := cast_u64 L
  have hpm := cast_u64 pm
  have hml := cast_u64 fr.mac_len
  have h5 : (UScalar.cast .U64 packet.HEADER_LEN).val = 5 := by
    rw [cast_u64]; simp [packet.HEADER_LEN]
  have hiff := fits_iff_least fr.block.val fr.mac_len.val pm.val L.val
  obtain ⟨_, hlow, _⟩ := leastTotal_spec fr.block.val L.val
  have hround := roundUp_spec (max fr.block.val 8) (max (L.val + 9) (max 16 fr.block.val))
    (by omega)
  unfold packet.packet_len
  simp only [lift, bind_ok, packet.LENGTH_LIMIT, packet.MAX_PADDING]
  split
  · rename_i hbig
    simp only [WP.spec_ok, PacketLen]
    rintro ⟨p, _, _, _, _, hf, _⟩
    scalar_tac
  · rename_i hsmall
    have hlt : (UScalar.cast .U64 L).val < 2 ^ 32 := by scalar_tac
    step with floor_spec
    step with align_spec
    have hpos : 0 < i1.val := by omega
    have hcase : i.val % i1.val = 0 ∨ i.val + i1.val ≤ U64.max := by
      by_cases hb : 16 ≤ fr.block.val ∧ L.val + 9 ≤ fr.block.val
      · left
        have : i.val = i1.val := by omega
        rw [this, Nat.mod_self]
      · right
        scalar_tac
    step with round_up_spec
    have htot : total.val = leastTotal fr.block.val L.val := by
      rw [total_post, i_post, i1_post, hL]; rfl
    have hge : (UScalar.cast .U64 L).val + 9 ≤ total.val := by omega
    step*
    all_goals simp only [PacketLen]
    all_goals try (rw [hiff]; scalar_tac)
    have hc : (UScalar.cast .Usize total).val = total.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := pm.hBounds; scalar_tac
    refine ⟨by omega, hiff.mpr ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩⟩

def IncomingFits (fr : packet.Framing) (limit : Usize) (length : U32) : Prop :=
  5 ≤ length.val + 4 ∧ (length.val + 4) % max fr.block.val 8 = 0 ∧
    length.val + 4 + fr.mac_len.val ≤ limit.val

def ReceivedLen (fr : packet.Framing) (limit : Usize) (length : U32) : Option Usize → Prop
  | none => ¬ IncomingFits fr limit length
  | some total => total.val = length.val + 4 ∧ IncomingFits fr limit length

/-- The untrusted decrypted length is checked before body collection. No
MAC or payload validity is inferred from this allocation decision. -/
theorem received_len_spec (fr : packet.Framing) (limit : Usize) (length : U32) :
    packet.received_len fr limit length ⦃ result => ReceivedLen fr limit length result ⦄ := by
  have hl := cast_u64 limit
  have hm := cast_u64 fr.mac_len
  have bounded := length.hBounds
  unfold packet.received_len
  simp only [lift, bind_ok, packet.HEADER_LEN]
  step*
  · simp only [ReceivedLen, IncomingFits]
    scalar_tac
  · step with align_spec
    have positive : 0 < i2.val := by omega
    step*
    all_goals simp only [ReceivedLen, IncomingFits]
    all_goals try scalar_tac
    have castExact : (UScalar.cast .Usize total).val = total.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have bound := limit.hBounds
      scalar_tac
    scalar_tac

#print axioms received_len_spec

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
  | (some t, bytes', tag') =>
      t.val = leastTotal fr.block.val L.val ∧
      Fits fr.block.val fr.mac_len.val pm.val L.val (t.val - L.val - 5) ∧
      t.val ≤ bytes.length ∧
      octs (bytes'.val.take t.val) = unencryptedPacket (octs ((bytes.val.drop 5).take L.val))
        (octs ((bytes.val.drop (5 + L.val)).take (t.val - L.val - 5))) ∧
      bytes'.val.drop t.val = bytes.val.drop t.val ∧
      tag'.length = fr.mac_len.val ∧
      octs tag'.val = mac seq.val (octs (bytes'.val.take t.val))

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
  refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_⟩ <;>
    simp only [oct_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', UScalarTy.numBits] <;>
    omega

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
    obtain ⟨h4, h255, halign, hmin, hfit, hpm⟩ := fits_least _ _ _ _ hfits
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
        refine ⟨ht, ⟨h4, h255, halign, hmin, hfit, hpm⟩, hroom', ?_, ?_, ?_, ?_⟩
        · rw [htake, octs_append, octs_append, unencryptedPacket, octs_length, octs_length,
            hlenL, hlenP]
          rw [i4_post, i6_post, i8_post, i9_post, i12_post,
            header_bytes length L.val (total.val - L.val - 5) total.val hlen32 (by omega) h255
              i3 (by rw [i3_post]) i5 (by rw [i5_post]) i7 (by rw [i7_post]) i11
              (by rw [i11_post, i10_post]; omega)]
          simp only [List.append_assoc]
        · rw [hb5, List.drop_append, List.drop_drop]
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
            List.drop_eq_nil_of_le (show [i4, i6, i8, i9, i12].length ≤ total.val by simp; omega),
            List.nil_append]
          congr 1
          omega
        · rw [tag1_post]; exact htag
        · rw [tag1_post1, hs]


/-! ## Opening a packet -/

/-- The packet_length field `open` reads from the first four bytes. -/
def lengthOf (x0 x1 x2 x3 : U8) : Nat := x0.val * 16777216 + x1.val * 65536 + x2.val * 256 + x3.val

/-- The facts `RecvPacketForm` gives about the bytes of a packet, in the
terms `open` checks them. -/
theorem recv_facts (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (lim : Usize) (seq : U32)
    (payload : Bytes) (x0 x1 x2 x3 x4 : U8) (rest tag : List U8)
    (h : RecvPacketForm (specFraming fr mac) lim.val seq.val payload
      (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest)) (octs tag)) :
    lengthOf x0 x1 x2 x3 = 1 + rest.length ∧ x4.val ≤ rest.length ∧
      (5 + rest.length) % max fr.block.val 8 = 0 ∧ tag.length = fr.mac_len.val ∧
      5 + rest.length + tag.length ≤ lim.val ∧
      octs tag = mac seq.val (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest)) := by
  obtain ⟨padding, h255, halign, hfit, hu, hm, hml, hl⟩ := h
  have hlen := congrArg List.length hu
  simp only [octs_length, List.length_cons, unencryptedPacket_length] at hlen
  rw [unencryptedPacket, beNat4] at hu
  simp only [octs, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hu
  obtain ⟨h0, h1, h2, h3, h4, hrest⟩ := hu
  have v0 := congrArg UInt8.toNat h0
  have v1 := congrArg UInt8.toNat h1
  have v2 := congrArg UInt8.toNat h2
  have v3 := congrArg UInt8.toNat h3
  have v4 := congrArg UInt8.toNat h4
  simp only [oct_toNat, UInt8.toNat_ofNat'] at v0 v1 v2 v3 v4
  have hmlen : tag.length = fr.mac_len.val := by
    rw [← octs_length, hml]; rfl
  refine ⟨?_, ?_, ?_, hmlen, ?_, ?_⟩
  · unfold lengthOf; omega
  · omega
  · have : 5 + rest.length = 5 + payload.length + padding.length := by omega
    rw [this]; exact halign
  · have := hl; simp only [octs_length, List.length_cons] at this; omega
  · exact hm

/-- The packet `open` accepts is one `RecvPacketForm` allows, with the
payload between the header and the padding. -/
theorem recv_build (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (lim : Usize) (seq : U32)
    (x0 x1 x2 x3 x4 : U8) (rest tag : List U8)
    (hlen : lengthOf x0 x1 x2 x3 = 1 + rest.length) (hpad : x4.val ≤ rest.length)
    (halign : (5 + rest.length) % max fr.block.val 8 = 0) (htag : tag.length = fr.mac_len.val)
    (hlim : 5 + rest.length + tag.length ≤ lim.val)
    (hmac : octs tag = mac seq.val (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest))) :
    RecvPacketForm (specFraming fr mac) lim.val seq.val (octs (rest.take (rest.length - x4.val)))
      (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest)) (octs tag) := by
  have b0 := x0.hBounds
  have b1 := x1.hBounds
  have b2 := x2.hBounds
  have b3 := x3.hBounds
  have b4 := x4.hBounds
  simp only [UScalarTy.numBits] at b0 b1 b2 b3 b4
  unfold lengthOf at hlen
  refine ⟨octs (rest.drop (rest.length - x4.val)), ?_, ?_, ?_, ?_, hmac, ?_, ?_⟩
  · simp only [octs_length, List.length_drop]; omega
  · simp only [octs_length, List.length_take, List.length_drop, specFraming, Framing.align]
    have : 5 + min (rest.length - x4.val) rest.length + (rest.length - (rest.length - x4.val)) =
      5 + rest.length := by omega
    rw [this]; exact halign
  · simp only [octs_length, List.length_take, List.length_drop]; omega
  · rw [unencryptedPacket, beNat4]
    simp only [octs_length, List.length_take, List.length_drop]
    have hn : 1 + min (rest.length - x4.val) rest.length + (rest.length - (rest.length - x4.val)) =
      lengthOf x0 x1 x2 x3 := by unfold lengthOf; omega
    have hp : rest.length - (rest.length - x4.val) = x4.val := by omega
    rw [hn, hp]
    simp only [octs, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, ?_⟩
    · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
    · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
    · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
    · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
    · simp only [oct_toNat, UInt8.toNat_ofNat']; omega
    · rw [← List.map_append, List.take_append_drop]
  · simp only [specFraming]; exact htag ▸ (octs_length tag) ▸ rfl
  · simp only [octs_length, List.length_cons]; omega

/-- What `open` returns: the span of the payload of a packet
`RecvPacketForm` accepts, or `none` when it accepts no payload. -/
def Opened (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8) : Option fictionet_codec.parse.Span → Prop
  | some sp => sp.start.val = 5 ∧ 5 ≤ sp.end.val ∧ sp.end.val ≤ bytes.length ∧
      RecvPacketForm (specFraming fr mac) lim.val seq.val
        (octs ((bytes.val.drop 5).take (sp.end.val - 5))) (octs bytes.val) (octs tag.val)
  | none => ¬ ∃ payload, RecvPacketForm (specFraming fr mac) lim.val seq.val payload
      (octs bytes.val) (octs tag.val)

theorem open_spec {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8) :
    packet.open I fr m lim seq bytes tag ⦃ r => Opened fr mac lim seq bytes tag r ⦄ := by
  unfold packet.open
  simp only [packet.HEADER_LEN]
  split
  · rename_i hshort
    simp only [WP.spec_ok, Opened]
    rintro ⟨payload, padding, _, _, _, hu, _⟩
    have := congrArg List.length hu
    simp only [octs_length, unencryptedPacket_length] at this
    have : bytes.val.length < 5 := by have h1 := Slice.len_val bytes; simp only [Slice.length] at h1; scalar_tac
    omega
  · rename_i hlong
    have h5 : 5 ≤ bytes.length := by scalar_tac
    obtain ⟨x0, x1, x2, x3, x4, rest, hl⟩ :
        ∃ x0 x1 x2 x3 x4 rest, bytes.val = x0 :: x1 :: x2 :: x3 :: x4 :: rest := by
      match hb : bytes.val, h5 with
      | x0 :: x1 :: x2 :: x3 :: x4 :: rest, _ => exact ⟨x0, x1, x2, x3, x4, rest, rfl⟩
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h =>
        simp [Slice.length, hb] at h
    have hlen : bytes.length = 5 + rest.length := by
      simp only [Slice.length, hl, List.length_cons]; omega
    have hfacts := fun payload => recv_facts fr mac lim seq payload x0 x1 x2 x3 x4 rest tag.val
    rw [← hl] at hfacts
    have hlv : (Slice.len bytes).val = 5 + rest.length := by rw [Slice.len_val]; exact hlen
    step*
    · rename_i hne
      simp only [Opened]
      rintro ⟨pl, hp⟩
      obtain ⟨f1, -⟩ := hfacts pl hp
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i3_post i7_post i11_post
      subst i_post i3_post i7_post i11_post
      simp only [bne_iff_ne, ne_eq] at hne
      apply hne
      apply UScalar.eq_of_val_eq
      rw [i13_post, i14_post, cast_u64, hlv, length_post, i10_post, i12_post, i6_post, i9_post,
        i2_post, i5_post, i1_post, i4_post, i8_post, U8.cast_U64_val_eq, U8.cast_U64_val_eq,
        U8.cast_U64_val_eq, U8.cast_U64_val_eq]
      unfold lengthOf at f1
      scalar_tac
    · simp only [Opened]
      rintro ⟨pl, hp⟩
      obtain ⟨-, f2, -⟩ := hfacts pl hp
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at i15_post
      rw [i15_post] at padding_post
      have : padding.val = x4.val := by rw [padding_post, U8.cast_Usize_val_eq]
      scalar_tac
    · have hlenok : ¬(i13 != i14) = true := ‹_›
      have hpadok : ¬padding > i16 := ‹_›
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i3_post i7_post i11_post i15_post
      subst i i3 i7 i11
      rw [i15_post] at padding_post
      have hL : lengthOf x0 x1 x2 x3 = 1 + rest.length := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenok
        have := congrArg UScalar.val hlenok
        rw [i13_post, i14_post, cast_u64, hlv, length_post, i10_post, i12_post, i6_post, i9_post,
          i2_post, i5_post, i1_post, i4_post, i8_post, U8.cast_U64_val_eq, U8.cast_U64_val_eq,
          U8.cast_U64_val_eq, U8.cast_U64_val_eq] at this
        unfold lengthOf
        scalar_tac
      have hpv : padding.val = x4.val := by rw [padding_post, U8.cast_Usize_val_eq]
      have hpad : x4.val ≤ rest.length := by scalar_tac
      step with align_spec
      step*
      · rename_i h
        simp only [Opened]
        rintro ⟨pl, hp⟩
        obtain ⟨-, -, fa, -, -, -⟩ := hfacts pl hp
        simp only [bne_iff_ne, ne_eq] at h
        apply h
        apply UScalar.eq_of_val_eq
        rw [i19_post, i17_post, cast_u64, hlv, i18_post]
        simpa using fa
      · rename_i h
        simp only [Opened]
        rintro ⟨pl, hp⟩
        obtain ⟨-, -, -, ft, -, -⟩ := hfacts pl hp
        simp only [bne_iff_ne, ne_eq] at h
        apply h
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        simpa [Slice.length] using ft
      · simp only [Opened]
        rintro ⟨pl, hp⟩
        obtain ⟨-, -, -, -, fl, -⟩ := hfacts pl hp
        scalar_tac
      · simp only [Opened]
        rintro ⟨pl, hp⟩
        obtain ⟨-, -, -, -, fl, -⟩ := hfacts pl hp
        have := Slice.len_val tag
        simp only [Slice.length] at this
        scalar_tac
      · have halignok : ¬(i19 != 0#u64) = true := ‹_›
        have htagok : ¬(tag.len != fr.mac_len) = true := ‹_›
        have hlimok : ¬bytes.len > lim := ‹_›
        have hroom : ¬tag.len > i22 := ‹_›
        have halign : (5 + rest.length) % max fr.block.val 8 = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at halignok
          have := congrArg UScalar.val halignok
          rw [i19_post, i17_post, cast_u64, hlv, i18_post] at this
          exact this
        have htag : tag.val.length = fr.mac_len.val := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htagok
          have := congrArg UScalar.val htagok
          rw [Slice.len_val] at this
          exact this
        have hlim : 5 + rest.length + tag.val.length ≤ lim.val := by
          have h1 : tag.val.length ≤ i22.val := by
            have := mt (UScalar.lt_equiv _ _).mpr hroom
            rw [Slice.len_val] at this
            simp only [Slice.length] at this
            omega
          omega
        step with law.check seq bytes tag
        split
        · rename_i hb
          rw [hb] at b_post
          have hmac : octs tag.val = mac seq.val (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest)) := by
            rw [← hl]; exact of_decide_eq_true b_post.symm
          step*
          simp only [Opened]
          have hend : i23.val = 5 + rest.length - x4.val := by scalar_tac
          refine ⟨rfl, by omega, by rw [hlen]; omega, ?_⟩
          rw [hend, hl]
          have hd : (x0 :: x1 :: x2 :: x3 :: x4 :: rest).drop 5 = rest := rfl
          rw [hd, show 5 + rest.length - x4.val - 5 = rest.length - x4.val by omega]
          exact recv_build fr mac lim seq x0 x1 x2 x3 x4 rest tag.val hL hpad halign htag hlim hmac
        · rename_i hb
          simp only [WP.spec_ok, Opened]
          rintro ⟨pl, hp⟩
          obtain ⟨-, -, -, -, -, hmac⟩ := hfacts pl hp
          have : b = true := by rw [b_post]; exact decide_eq_true hmac
          exact hb this

/-! ## The codec obligations on packets

The fields `frameSound`, `framePadding`, `frameComplete`, `openSound` and
`openComplete` of `Ssh.Interface.CodecObligations`, over `seal` and `open`
for every framing, MAC implementation obeying `MacLaw`, sequence number and
buffer. `seal` frames the payload at offset 5 of `bytes` with the padding
pool after it: `payloadOf` and `poolOf` name those bytes. Each theorem also
says the call returns (`ok`) for every input. -/

/-- The payload `seal` frames: `L` bytes at offset 5. -/
def payloadOf (bytes : Slice U8) (L : Usize) : Bytes := octs ((bytes.val.drop 5).take L.val)

/-- The padding pool `seal` draws from: the bytes after the payload. -/
def poolOf (bytes : Slice U8) (L : Usize) : Bytes := octs (bytes.val.drop (5 + L.val))

/-- `frameSound` and `framePadding`: a sealed packet is one `SendPacket`
allows, and its padding is the start of the pool. -/
theorem frame_sound {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8) :
    packet.seal I fr m pm seq bytes L tag ⦃ r => ∀ t, r.1 = some t →
      SendPacket (specFraming fr mac) pm.val seq.val (payloadOf bytes L)
        (octs (r.2.1.val.take t.val)) (octs r.2.2.val) ∧
      ∃ n, octs (r.2.1.val.take t.val) =
        unencryptedPacket (payloadOf bytes L) ((poolOf bytes L).take n) ⦄ := by
  apply WP.spec_mono (seal_spec I m mac fr law pm seq bytes L tag)
  rintro ⟨_ | t', bytes', tag'⟩ hs t ht
  · cases ht
  · cases ht
    obtain ⟨ht, hfit, hroom, hu, -, htl, hm⟩ := hs
    obtain ⟨h4, h255, halign, hmin, hf, hpm⟩ := hfit
    have hlen : bytes.val.length = bytes.length := rfl
    have hL : (payloadOf bytes L).length = L.val := by
      simp only [payloadOf, octs_length, List.length_take, List.length_drop]; omega
    have hP : (octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5))).length =
        t'.val - L.val - 5 := by
      simp only [octs_length, List.length_take, List.length_drop]; omega
    refine ⟨?_, t'.val - L.val - 5, by rw [hu, poolOf, payloadOf, ← octs_take]⟩
    rw [sendPacket_iff]
    refine ⟨octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5)), ?_, hu, hm, ?_⟩
    · rw [hL, hP]
      exact ⟨h4, h255, halign, hmin, hf, hpm⟩
    · simp only [octs_length, specFraming]
      exact htl

/-- `frameComplete`: a payload some packet carries is sealed, given a pool
of at least 255 bytes and a tag buffer of the MAC length. -/
theorem frame_complete {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8)
    (hpool : 5 + L.val + 255 ≤ bytes.length) (htag : tag.length = fr.mac_len.val)
    (hsome : ∃ u w, SendPacket (specFraming fr mac) pm.val seq.val (payloadOf bytes L) u w) :
    packet.seal I fr m pm seq bytes L tag ⦃ r => r.1.isSome = true ⦄ := by
  have hL : (payloadOf bytes L).length = L.val := by
    simp only [payloadOf, octs_length, List.length_take, List.length_drop]
    have : bytes.val.length = bytes.length := rfl
    omega
  have hfits : ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p := by
    obtain ⟨u, w, hp⟩ := hsome
    obtain ⟨padding, hf, -⟩ := (sendPacket_iff _ _ _ _ _ _).mp hp
    rw [hL] at hf
    exact ⟨padding.length, hf⟩
  have hleast := (fits_iff_least _ _ _ _).mp hfits
  obtain ⟨-, hlow, -⟩ := leastTotal_spec fr.block.val L.val
  apply WP.spec_mono (seal_spec I m mac fr law pm seq bytes L tag)
  rintro ⟨_ | t, bytes', tag'⟩ hs
  · obtain ⟨-, -, hno | hshort | hne⟩ := hs
    · exact absurd hfits hno
    · omega
    · exact absurd htag hne
  · rfl

/-- `openSound`: an opened packet is one `RecvPacketForm` accepts, with the
payload between the header and the padding. -/
theorem open_sound {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8) :
    packet.open I fr m lim seq bytes tag ⦃ r => ∀ sp, r = some sp →
      RecvPacketForm (specFraming fr mac) lim.val seq.val
        (octs ((bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)))
        (octs bytes.val) (octs tag.val) ⦄ := by
  apply WP.spec_mono (open_spec I m mac fr law lim seq bytes tag)
  rintro (_ | sp') hs sp hsp
  · cases hsp
  · cases hsp
    obtain ⟨h5, -, -, hr⟩ := hs
    rw [h5]
    exact hr

/-- `openComplete`: a packet `RecvPacketForm` accepts is opened. -/
theorem open_complete {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8)
    (hsome : ∃ payload, RecvPacketForm (specFraming fr mac) lim.val seq.val payload
      (octs bytes.val) (octs tag.val)) :
    packet.open I fr m lim seq bytes tag ⦃ r => r.isSome = true ⦄ := by
  apply WP.spec_mono (open_spec I m mac fr law lim seq bytes tag)
  rintro (_ | sp) hs
  · exact absurd hsome hs
  · rfl

/-- A packet admitted by the protocol cannot be rejected by the early
allocation gate when its decrypted length field names its actual size. -/
theorem received_len_complete (fr : packet.Framing) (limit : Usize) (length : U32)
    (mac : Nat → Bytes → Bytes) (sequence : Nat) (payload unenc tag : Bytes)
    (accepted : RecvPacketForm (specFraming fr mac) limit.val sequence payload unenc tag)
    (header : length.val + 4 = unenc.length) :
    packet.received_len fr limit length ⦃ result =>
      ∃ total, result = some total ∧ total.val = unenc.length ⦄ := by
  have fits : IncomingFits fr limit length := by
    obtain ⟨padding, _, aligned, _, bytes, _, macLength, capacity⟩ := accepted
    have total : unenc.length = 5 + payload.length + padding.length := by
      rw [bytes, unencryptedPacket_length]
    change 5 ≤ length.val + 4 ∧ (length.val + 4) % max fr.block.val 8 = 0 ∧
      length.val + 4 + fr.mac_len.val ≤ limit.val
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [header, total, specFraming, Framing.align] using aligned
    · change tag.length = fr.mac_len.val at macLength
      omega
  apply WP.spec_mono (received_len_spec fr limit length)
  rintro (_ | total) checked
  · exact False.elim (checked fits)
  · exact ⟨total, rfl, checked.1.trans header⟩

#print axioms received_len_complete

end SshPacket

