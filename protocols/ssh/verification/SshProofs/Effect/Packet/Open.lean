import SshProofs.Effect.Packet.Seal

/-! # Effect lemma for `packet.open` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshPacket

open Ssh SshPacketFacts

/-- The packet_length field `open` reads from the first four bytes. -/
def lengthOf (x0 x1 x2 x3 : U8) : Nat := x0.val * 16777216 + x1.val * 65536 + x2.val * 256 + x3.val

/-- Named facts `RecvPacketForm` gives about the bytes of a packet. -/
structure RecvFacts (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (lim : Usize) (seq : U32)
    (x0 x1 x2 x3 x4 : U8) (rest tag : List U8) : Prop where
  length_eq : lengthOf x0 x1 x2 x3 = 1 + rest.length
  pad_le : x4.val ≤ rest.length
  aligned : (5 + rest.length) % max fr.block.val 8 = 0
  tag_len : tag.length = fr.mac_len.val
  within_lim : 5 + rest.length + tag.length ≤ lim.val
  mac_eq : octs tag = mac seq.val (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest))

/-- The facts `RecvPacketForm` gives about the bytes of a packet, in the
terms `open` checks them. -/
theorem recv_facts (fr : packet.Framing) (mac : Nat → Bytes → Bytes) (lim : Usize) (seq : U32)
    (payload : Bytes) (x0 x1 x2 x3 x4 : U8) (rest tag : List U8)
    (h : RecvPacketForm (specFraming fr mac) lim.val seq.val payload
      (octs (x0 :: x1 :: x2 :: x3 :: x4 :: rest)) (octs tag)) :
    RecvFacts fr mac lim seq x0 x1 x2 x3 x4 rest tag := by
  obtain ⟨padding, rf⟩ := (recvPacketForm_iff _ _ _ _ _ _).mp h
  have h255 := rf.pad_max
  have halign := rf.aligned
  have hfit := rf.len_u32
  have hu := rf.unenc_eq
  have hm := rf.mac_eq
  have hml := rf.mac_len
  have hl := rf.within_limit
  have hlen := congrArg List.length hu
  simp only [octs_length, List.length_cons, SshPacketFacts.unencryptedPacket_length] at hlen
  rw [unencryptedPacket, beNat4] at hu
  simp only [octs, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hu
  have h0 := hu.1
  have h1 := hu.2.1
  have h2 := hu.2.2.1
  have hrest3 := hu.2.2.2
  have h3 := hrest3.1
  have h4 := hrest3.2.1
  have v0 := congrArg UInt8.toNat h0
  have v1 := congrArg UInt8.toNat h1
  have v2 := congrArg UInt8.toNat h2
  have v3 := congrArg UInt8.toNat h3
  have v4 := congrArg UInt8.toNat h4
  simp only [oct_toNat, UInt8.toNat_ofNat'] at v0 v1 v2 v3 v4
  have hmlen : tag.length = fr.mac_len.val := by
    rw [← octs_length, hml]; rfl
  exact {
    length_eq := by unfold lengthOf; omega
    pad_le := by omega
    aligned := by
      have : 5 + rest.length = 5 + payload.length + padding.length := by omega
      rw [this]; exact halign
    tag_len := hmlen
    within_lim := by
      have : 5 + payload.length + padding.length + fr.mac_len.val ≤ lim.val := hl
      omega
    mac_eq := hm
  }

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
  rw [recvPacketForm_iff]
  exact ⟨octs (rest.drop (rest.length - x4.val)), {
    pad_max := by simp only [octs_length, List.length_drop]; omega
    aligned := by
      simp only [octs_length, List.length_take, List.length_drop, specFraming, Framing.align]
      have : 5 + min (rest.length - x4.val) rest.length + (rest.length - (rest.length - x4.val)) =
        5 + rest.length := by omega
      rw [this]; exact halign
    len_u32 := by simp only [octs_length, List.length_take, List.length_drop]; omega
    unenc_eq := by
      rw [unencryptedPacket, beNat4]
      simp only [octs_length, List.length_take, List.length_drop]
      have hn : 1 + min (rest.length - x4.val) rest.length + (rest.length - (rest.length - x4.val)) =
        lengthOf x0 x1 x2 x3 := by unfold lengthOf; omega
      have hp : rest.length - (rest.length - x4.val) = x4.val := by omega
      rw [hn, hp]
      simp only [octs, List.map_cons, List.cons_append, List.nil_append, List.cons.injEq]
      refine ⟨uint8_eq ?_, uint8_eq ?_, uint8_eq ?_, ?_⟩
      · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
      · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
      · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
      · refine ⟨uint8_eq ?_, uint8_eq ?_, ?_⟩
        · simp only [oct_toNat, UInt8.toNat_ofNat', lengthOf]; omega
        · simp only [oct_toNat, UInt8.toNat_ofNat']; omega
        · rw [← List.map_append, List.take_append_drop]
    mac_eq := hmac
    mac_len := by simp only [specFraming]; exact htag ▸ (octs_length tag) ▸ rfl
    within_limit := by
      simp only [octs_length, List.length_take, List.length_drop, specFraming]
      omega
  }⟩

/-- First five bytes and tail of a packet buffer. -/
private structure FiveHead where
  x0 : U8
  x1 : U8
  x2 : U8
  x3 : U8
  x4 : U8
  rest : List U8

private def splitFive (l : List U8) (h : 5 ≤ l.length) :
    { f : FiveHead // l = f.x0 :: f.x1 :: f.x2 :: f.x3 :: f.x4 :: f.rest } :=
  match hb : l with
  | x0 :: x1 :: x2 :: x3 :: x4 :: rest => ⟨{ x0, x1, x2, x3, x4, rest }, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
      False.elim (by simp at h)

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
  have widen (byte : U8) :
      core.convert.num.FromU64U8.from byte = UScalar.cast .U64 byte := rfl
  simp only [packet.HEADER_LEN, widen]
  split
  · rename_i hshort
    simp only [WP.spec_ok, Opened]
    rintro ⟨payload, hp⟩
    obtain ⟨_, rf⟩ := (recvPacketForm_iff _ _ _ _ _ _).mp hp
    have := congrArg List.length rf.unenc_eq
    simp only [octs_length, SshPacketFacts.unencryptedPacket_length] at this
    have : bytes.val.length < 5 := by
      have h1 := Slice.len_val bytes; simp only [Slice.length] at h1; scalar_tac
    omega
  · rename_i hlong
    have h5 : 5 ≤ bytes.val.length := by scalar_tac
    obtain ⟨fh, hl⟩ := splitFive bytes.val h5
    have hlen : bytes.length = 5 + fh.rest.length := by
      simp only [Slice.length, hl, List.length_cons]; omega
    have hfacts := fun payload =>
      recv_facts fr mac lim seq payload fh.x0 fh.x1 fh.x2 fh.x3 fh.x4 fh.rest tag.val
    rw [← hl] at hfacts
    have hlv : (Slice.len bytes).val = 5 + fh.rest.length := by rw [Slice.len_val]; exact hlen
    step*
    · rename_i hne
      simp only [Opened]
      rintro ⟨pl, hp⟩
      have f1 := (hfacts pl hp).length_eq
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
      have f2 := (hfacts pl hp).pad_le
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at i15_post
      rw [i15_post] at padding_post
      have : padding.val = fh.x4.val := by rw [padding_post, U8.cast_Usize_val_eq]
      scalar_tac
    · have hlenok : ¬(i13 != i14) = true := ‹_›
      have hpadok : ¬padding > i16 := ‹_›
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i3_post i7_post i11_post i15_post
      subst i i3 i7 i11
      rw [i15_post] at padding_post
      have hL : lengthOf fh.x0 fh.x1 fh.x2 fh.x3 = 1 + fh.rest.length := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenok
        have := congrArg UScalar.val hlenok
        rw [i13_post, i14_post, cast_u64, hlv, length_post, i10_post, i12_post, i6_post, i9_post,
          i2_post, i5_post, i1_post, i4_post, i8_post, U8.cast_U64_val_eq, U8.cast_U64_val_eq,
          U8.cast_U64_val_eq, U8.cast_U64_val_eq] at this
        unfold lengthOf
        scalar_tac
      have hpv : padding.val = fh.x4.val := by rw [padding_post, U8.cast_Usize_val_eq]
      have hpad : fh.x4.val ≤ fh.rest.length := by scalar_tac
      step with align_spec
      step*
      · rename_i h
        simp only [Opened]
        rintro ⟨pl, hp⟩
        have ft := (hfacts pl hp).tag_len
        simp only [bne_iff_ne, ne_eq] at h
        apply h
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        simpa [Slice.length] using ft
      · simp only [Opened]
        rintro ⟨pl, hp⟩
        have fl := (hfacts pl hp).within_lim
        scalar_tac
      · simp only [Opened]
        rintro ⟨pl, hp⟩
        have fl := (hfacts pl hp).within_lim
        have := Slice.len_val tag
        simp only [Slice.length] at this
        scalar_tac
      · have halignok : b = true := ‹_›
        have htagok : ¬(tag.len != fr.mac_len) = true := ‹_›
        have hlimok : ¬bytes.len > lim := ‹_›
        have hroom : ¬tag.len > i21 := ‹_›
        have halign : (5 + fh.rest.length) % max fr.block.val 8 = 0 := by
          rw [b_post, i17_post, cast_u64, hlv, i18_post] at halignok
          exact halignok
        have htag : tag.val.length = fr.mac_len.val := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htagok
          have := congrArg UScalar.val htagok
          rw [Slice.len_val] at this
          exact this
        have hlim : 5 + fh.rest.length + tag.val.length ≤ lim.val := by
          have h1 : tag.val.length ≤ i21.val := by
            have := mt (UScalar.lt_equiv _ _).mpr hroom
            rw [Slice.len_val] at this
            simp only [Slice.length] at this
            omega
          omega
        step with law.check seq bytes tag
        split
        · rename_i hb
          rw [hb] at b1_post
          have hmac : octs tag.val = mac seq.val (octs (fh.x0 :: fh.x1 :: fh.x2 :: fh.x3 :: fh.x4 :: fh.rest)) := by
            rw [← hl]; exact of_decide_eq_true b1_post.symm
          step*
          simp only [Opened]
          have hend : i22.val = 5 + fh.rest.length - fh.x4.val := by scalar_tac
          refine ⟨rfl, by omega, by rw [hlen]; omega, ?_⟩
          rw [hend, hl]
          have hd : (fh.x0 :: fh.x1 :: fh.x2 :: fh.x3 :: fh.x4 :: fh.rest).drop 5 = fh.rest := rfl
          rw [hd, show 5 + fh.rest.length - fh.x4.val - 5 = fh.rest.length - fh.x4.val by omega]
          exact recv_build fr mac lim seq fh.x0 fh.x1 fh.x2 fh.x3 fh.x4 fh.rest tag.val hL hpad
            halign htag hlim hmac
        · rename_i hb
          simp only [WP.spec_ok, Opened]
          rintro ⟨pl, hp⟩
          have hmac := (hfacts pl hp).mac_eq
          rw [← hl] at hmac
          have : b1 = true := by rw [b1_post]; exact decide_eq_true hmac
          exact hb this
      · rename_i h
        simp only [Opened]
        rintro ⟨pl, hp⟩
        have fa := (hfacts pl hp).aligned
        apply h
        rw [b_post, i17_post, cast_u64, hlv, i18_post]
        exact fa

end SshPacket
