import Ip.Facts.Wire
import Ip.Spec.Padding

section

namespace FictionetSpec.Ip
namespace Witness

theorem byteAt_pad {b : Bytes} (pad : Bytes) {i : Nat} (h : i < b.length) :
    byteAt (b ++ pad) i = byteAt b i := by
  simp [byteAt, List.getElem?_append_left h]

theorem be16_pad {b : Bytes} (pad : Bytes) {i : Nat} (h : i + 2 ≤ b.length) :
    be16 (b ++ pad) i = be16 b i := by
  simp only [be16, beNat, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_nil, List.foldl_append]
  rw [byteAt_pad pad (by omega), byteAt_pad pad (by omega)]

theorem be32_pad {b : Bytes} (pad : Bytes) {i : Nat} (h : i + 4 ≤ b.length) :
    be32 (b ++ pad) i = be32 b i := by
  simp only [be32, beNat, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_nil, List.foldl_append]
  rw [byteAt_pad pad (by omega), byteAt_pad pad (by omega), byteAt_pad pad (by omega),
    byteAt_pad pad (by omega)]

theorem take_pad {b : Bytes} (pad : Bytes) {n : Nat} (h : n ≤ b.length) :
    (b ++ pad).take n = b.take n := List.take_append_of_le_length h

theorem slice_pad {b : Bytes} (pad : Bytes) {off n : Nat} (h : off + n ≤ b.length) :
    slice (b ++ pad) off n = slice b off n := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega)]
  exact List.take_append_of_le_length (by simp; omega)

theorem Framed4.of_encodes {d : Ipv4Datagram} {b : Bytes} (h : Ipv4Encodes d b) : Framed4 b := by
  have valid := h.1
  have len : 20 ≤ b.length := Nat.le_of_not_lt fun l => valid .truncated (Or.inl l)
  have ihl : 5 ≤ v4Ihl b := Nat.le_of_not_lt fun l => valid .badIhl ⟨by omega, l⟩
  have header : v4HeaderLen b ≤ b.length :=
    Nat.le_of_not_lt fun l => valid .truncated (Or.inr (Or.inl ⟨ihl, l⟩))
  exact ⟨len, ihl, header, h.2.1⟩

section
variable {b : Bytes} (f : Framed4 b) (pad : Bytes)
include f

theorem fields_pad :
    v4Version (b ++ pad) = v4Version b ∧ v4Ihl (b ++ pad) = v4Ihl b ∧
    v4Tos (b ++ pad) = v4Tos b ∧ v4TotalLength (b ++ pad) = v4TotalLength b ∧
    v4Identification (b ++ pad) = v4Identification b ∧
    v4ReservedFlag (b ++ pad) = v4ReservedFlag b ∧ v4DF (b ++ pad) = v4DF b ∧
    v4MF (b ++ pad) = v4MF b ∧ v4FragmentOffset (b ++ pad) = v4FragmentOffset b ∧
    v4Ttl (b ++ pad) = v4Ttl b ∧ v4Protocol (b ++ pad) = v4Protocol b ∧
    v4Checksum (b ++ pad) = v4Checksum b ∧ v4Src (b ++ pad) = v4Src b ∧
    v4Dst (b ++ pad) = v4Dst b := by
  have := f.len
  simp only [v4Version, v4Ihl, v4Tos, v4TotalLength, v4Identification, v4ReservedFlag, v4DF,
    v4MF, v4FragmentOffset, v4Ttl, v4Protocol, v4Checksum, v4Src, v4Dst,
    byteAt_pad pad (show 0 < b.length by omega), byteAt_pad pad (show 1 < b.length by omega),
    byteAt_pad pad (show 6 < b.length by omega), byteAt_pad pad (show 8 < b.length by omega),
    byteAt_pad pad (show 9 < b.length by omega), be16_pad pad (show 2 + 2 ≤ b.length by omega),
    be16_pad pad (show 4 + 2 ≤ b.length by omega), be16_pad pad (show 6 + 2 ≤ b.length by omega),
    be16_pad pad (show 10 + 2 ≤ b.length by omega), be32_pad pad (show 12 + 4 ≤ b.length by omega),
    be32_pad pad (show 16 + 4 ≤ b.length by omega), and_self]

theorem hasError_pad (e : Ipv4Error) (s : Bool) :
    Ipv4HasError (b ++ pad) e s ↔ Ipv4HasError b e s := by
  obtain ⟨ver, ihl, -, tl, -, rsv, -, mf, -⟩ := fields_pad f pad
  have hl : v4HeaderLen (b ++ pad) = v4HeaderLen b := by simp only [v4HeaderLen, ihl]
  have len := f.len; have ihl5 := f.ihl; have hdr := f.header; have tot := f.total
  have take : (b ++ pad).take (v4HeaderLen b) = b.take (v4HeaderLen b) := take_pad pad hdr
  have area : slice (b ++ pad) 20 (v4HeaderLen b - 20) = slice b 20 (v4HeaderLen b - 20) :=
    slice_pad pad (by omega)
  have trusted : V4HeaderTrusted (b ++ pad) ↔ V4HeaderTrusted b := by
    simp only [V4HeaderTrusted, List.length_append, ver, ihl, hl, take]
    constructor
    · rintro ⟨-, v, i, -, c⟩; exact ⟨len, v, i, hdr, c⟩
    · rintro ⟨-, v, i, -, c⟩; exact ⟨by omega, v, i, by omega, c⟩
  cases e with
  | truncated =>
    simp only [Ipv4HasError, List.length_append, ihl, hl, tl]
    constructor <;> intro h <;> omega
  | badVersion => simp only [Ipv4HasError, List.length_append, ver]; constructor <;> intro h <;> omega
  | badIhl => simp only [Ipv4HasError, List.length_append, ihl]; constructor <;> intro h <;> omega
  | badChecksum =>
    simp only [Ipv4HasError, List.length_append, ihl, hl, take]
    constructor <;> rintro ⟨-, i, -, c⟩ <;> exact ⟨by omega, i, by omega, c⟩
  | badTotalLength => simp only [Ipv4HasError, tl, hl]; exact and_congr_left fun _ => trusted
  | reservedFlag => simp only [Ipv4HasError, rsv]; exact and_congr_left fun _ => trusted
  | fragmentMisaligned => simp only [Ipv4HasError, tl, hl, mf]; exact and_congr_left fun _ => trusted
  | _ => simp only [Ipv4HasError, hl, area]; exact and_congr_left fun _ => trusted

theorem meaning_pad (s : Bool) : ipv4Meaning (b ++ pad) s = ipv4Meaning b s := by
  obtain ⟨-, ihl, tos, tl, ident, rsv, df, mf, fo, ttl, proto, sum, src, dst⟩ := fields_pad f pad
  have hl : v4HeaderLen (b ++ pad) = v4HeaderLen b := by simp only [v4HeaderLen, ihl]
  have len := f.len; have hdr := f.header; have tot := f.total
  have area : slice (b ++ pad) 20 (v4HeaderLen b - 20) = slice b 20 (v4HeaderLen b - 20) :=
    slice_pad pad (by omega)
  have data : slice (b ++ pad) (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) =
      slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) := slice_pad pad (by omega)
  have ihl5 := f.ihl
  have a1 : List.length (b ++ pad) ≥ 20 := by simp only [List.length_append]; omega
  have a2 : v4Ihl b ≥ 5 := ihl5
  have a3 : v4HeaderLen b ≤ v4TotalLength b := by omega
  have a4 : v4TotalLength b ≤ List.length (b ++ pad) := by simp only [List.length_append]; omega
  have a5 : List.length b ≥ 20 := len
  have a6 : v4TotalLength b ≤ List.length b := by omega
  unfold ipv4Meaning
  simp only [ihl, tos, tl, ident, rsv, df, mf, fo, ttl, proto, sum, src, dst, hl, area, data,
    a1, a2, a3, a4, a5, a6, true_and]

end

/-- A datagram a sender encodes, followed by any link padding, is accepted
by every receiver that meets the contract with the datagram encoded, unless
the datagram itself must be rejected; and it must be rejected exactly then. -/
theorem ipv4_encode_decode_pad {dec : Bytes → Except Ipv4Error Ipv4Datagram}
    (c : Ipv4ReceiverContract dec) {d : Ipv4Datagram} {b : Bytes} (h : Ipv4Encodes d b)
    (pad : Bytes) :
    (Ipv4MustReject (b ++ pad) ↔ Ipv4MustReject b) ∧
    (¬ Ipv4MustReject b → dec (b ++ pad) = .ok d) := by
  have f := Framed4.of_encodes h
  have must : Ipv4MustReject (b ++ pad) ↔ Ipv4MustReject b := by
    unfold Ipv4MustReject
    simp only [hasError_pad f pad]
  refine ⟨must, fun accepted => ?_⟩
  have valid : Ipv4Valid (b ++ pad) := fun e he =>
    accepted ⟨e, (hasError_pad f pad e false).mp he,
      (sentError_receiveOnly h.1 ((hasError_pad f pad e false).mp he)).1⟩
  obtain ⟨d', hd⟩ := c.accepts_valid _ valid
  have m := c.accepts_with_meaning _ d' hd
  rw [meaning_pad f pad] at m
  have := meaning_mode h.2.2.2.2 m
  subst this
  exact hd

/-! ## IPv6

RFC 2464 3: "The data field contains the IPv6 header followed immediately by
the payload, and possibly padding octets to meet the minimum frame size"
for the Ethernet link.
The IPv6 receive rules read the payload the Payload Length (or Jumbo
Payload) names: for a packet a sender encodes, padding changes no rule and
not the meaning (`hasError6_pad`, `meaning6_pad`). -/

theorem beNat_pad {b : Bytes} (pad : Bytes) {i n : Nat} (h : i + n ≤ b.length) :
    beNat (b ++ pad) i n = beNat b i n := by
  unfold beNat
  apply List.foldl_ext
  intro acc k hk
  rw [byteAt_pad pad (by simp at hk; omega)]

section
variable {cfg : Ipv6Config} {p : Ipv6Packet} {b : Bytes} (h : Ipv6Encodes cfg p b) (pad : Bytes)
include h

theorem encodes6_len : 40 ≤ b.length := by
  have := h.1 .truncated
  simp only [Ipv6HasError, not_or] at this
  omega

theorem fields6_pad :
    v6Version (b ++ pad) = v6Version b ∧ v6TrafficClass (b ++ pad) = v6TrafficClass b ∧
    v6FlowLabel (b ++ pad) = v6FlowLabel b ∧ v6PayloadLength (b ++ pad) = v6PayloadLength b ∧
    v6NextHeader (b ++ pad) = v6NextHeader b ∧ v6HopLimit (b ++ pad) = v6HopLimit b ∧
    v6Src (b ++ pad) = v6Src b ∧ v6Dst (b ++ pad) = v6Dst b := by
  have := encodes6_len h
  simp only [v6Version, v6TrafficClass, v6FlowLabel, v6PayloadLength, v6NextHeader, v6HopLimit,
    v6Src, v6Dst, byteAt_pad pad (show 0 < b.length by omega),
    byteAt_pad pad (show 6 < b.length by omega), byteAt_pad pad (show 7 < b.length by omega),
    be16_pad pad (show 0 + 2 ≤ b.length by omega), be16_pad pad (show 4 + 2 ≤ b.length by omega),
    be32_pad pad (show 0 + 4 ≤ b.length by omega), beNat_pad pad (show 8 + 16 ≤ b.length by omega),
    beNat_pad pad (show 24 + 16 ≤ b.length by omega), and_self]

/-- A packet a sender encodes does not take the reading for a packet that
declares no length (RFC 2675 3): that reading always stops with an error. -/
theorem encodes6_declares_length :
    ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) := by
  intro special
  have props := (ipv6Walk_props cfg.withIpsec b).2
  have len := encodes6_len h
  have total := h.2.1
  unfold ipv6Walk at props
  rw [ite_eq_left_of_eq_true _ _ (eq_true special)] at props
  have stops : ∃ es, (ipv6Walk cfg.withIpsec b).result = .error es := by
    unfold ipv6Walk
    rw [ite_eq_left_of_eq_true _ _ (eq_true special)]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · dsimp only
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  obtain ⟨es, err⟩ := stops
  obtain ⟨nonempty, kinds⟩ := (ipv6Walk_props cfg.withIpsec b).2 es err
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil es nonempty
  have hard := List.all_eq_true.mp kinds e he
  simp only [hardOk, Bool.and_eq_true] at hard
  exact h.1 e ((hasError_walk hard.2).mpr ⟨by omega, by
    have := h.1 .badVersion
    simp only [Ipv6HasError, not_and, Decidable.not_not] at this
    exact this (by omega), Or.inr ⟨by omega, Or.inr ⟨es, err, he⟩⟩⟩)

theorem jumbo6_pad (special : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop) :
    v6JumboField (b ++ pad) = v6JumboField b := by
  have declared := encodes6_declares_length h
  have some : v6ValidJumboField b ≠ none := fun n => declared ⟨special.1, special.2, n⟩
  have field : v6JumboField b ≠ none := by
    intro n; apply some; simp [v6ValidJumboField, n]
  obtain ⟨-, -, -, -, nh, -⟩ := fields6_pad h pad
  unfold v6JumboField at field ⊢
  rw [nh]
  split at field
  · rename_i c
    have len : 41 < b.length := by have := c.2; omega
    rw [byteAt_pad pad len]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨c.1, by simp only [List.length_append]; omega⟩),
      slice_pad pad (by omega), ite_eq_left_of_eq_true _ _ (eq_true c)]
  · exact absurd rfl field

theorem packetLength6_pad : v6PacketPayloadLength (b ++ pad) = v6PacketPayloadLength b := by
  obtain ⟨-, -, -, pl, nh, -⟩ := fields6_pad h pad
  unfold v6PacketPayloadLength v6ValidJumboField
  rw [pl]
  by_cases zero : v6PayloadLength b = 0
  · by_cases hbh : v6NextHeader b = nhHopByHop
    · rw [jumbo6_pad h pad ⟨zero, hbh⟩]
    · have none1 : v6JumboField b = none := by
        unfold v6JumboField; rw [ite_eq_right_of_eq_false _ _ (eq_false fun c => hbh c.1)]
      have none2 : v6JumboField (b ++ pad) = none := by
        unfold v6JumboField; rw [ite_eq_right_of_eq_false _ _ (eq_false fun c => hbh (nh ▸ c.1))]
      rw [none1, none2]
  · simp only [zero, ↓reduceIte]

theorem walk6_pad : ipv6Walk cfg.withIpsec (b ++ pad) = ipv6Walk cfg.withIpsec b := by
  obtain ⟨-, -, -, pl, nh, -⟩ := fields6_pad h pad
  have declared := encodes6_declares_length h
  have total := h.2.1
  have ppl := packetLength6_pad h pad
  have notSpecial : ¬ (v6PayloadLength (b ++ pad) = 0 ∧ v6NextHeader (b ++ pad) = nhHopByHop ∧
      v6ValidJumboField (b ++ pad) = none) := by
    rintro ⟨z, n, v⟩
    rw [pl] at z; rw [nh] at n
    apply declared
    refine ⟨z, n, ?_⟩
    have := jumbo6_pad h pad ⟨z, n⟩
    simp only [v6ValidJumboField, this] at v ⊢
    exact v
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false notSpecial),
    ite_eq_right_of_eq_false _ _ (eq_false declared), ppl, nh, pl]
  unfold v6Payload
  rw [ppl, slice_pad pad (by omega)]

theorem early6_pad : v6EarlyHbhError cfg.withIpsec (b ++ pad) = v6EarlyHbhError cfg.withIpsec b := by
  obtain ⟨-, -, -, pl, nh, -⟩ := fields6_pad h pad
  have declared := encodes6_declares_length h
  unfold v6EarlyHbhError
  rw [pl, nh]
  by_cases zero : v6PayloadLength b = 0
  · by_cases hbh : v6NextHeader b = nhHopByHop
    · have some : v6ValidJumboField b ≠ none := fun n => declared ⟨zero, hbh, n⟩
      have field : v6JumboField b ≠ none := by intro n; apply some; simp [v6ValidJumboField, n]
      unfold v6JumboField at field
      have hfit : b.length ≥ 48 + 8 * byteAt b 41 := by
        by_contra hlt
        exact field (ite_eq_right_of_eq_false _ _ (eq_false fun c => hlt c.2))
      have hb41 : byteAt (b ++ pad) 41 = byteAt b 41 := byteAt_pad pad (by omega)
      have hlen_pad : (b ++ pad).length ≥ 48 + 8 * byteAt b 41 := by simp; omega
      simp only [hb41, zero, hbh, nhHopByHop, hfit, hlen_pad, and_self, ↓reduceIte]
      rw [slice_pad pad (by omega)]
    · simp [hbh]
  · simp [zero]

theorem hasError6_pad (e : Ipv6Error) :
    Ipv6HasError cfg.withIpsec (b ++ pad) e ↔ Ipv6HasError cfg.withIpsec b e := by
  obtain ⟨ver, -⟩ := fields6_pad h pad
  have ppl := packetLength6_pad h pad
  have walk := walk6_pad h pad
  have ear := early6_pad h pad
  have total := h.2.1
  cases e with
  | truncated =>
    simp only [Ipv6HasError, List.length_append, ver, ppl, ear]
    constructor <;> rintro (hl | ⟨_, _, hl⟩) <;> omega
  | badVersion =>
    simp only [Ipv6HasError, List.length_append, ver]
    constructor <;> rintro ⟨_, v⟩ <;> exact ⟨by omega, v⟩
  | _ =>
    simp only [Ipv6HasError, List.length_append, ver, ppl, walk, ear]
    constructor <;> rintro ⟨_, v, h1 | ⟨_, h2⟩⟩
    · exact ⟨by omega, v, Or.inl h1⟩
    · exact ⟨by omega, v, Or.inr ⟨by omega, h2⟩⟩
    · exact ⟨by omega, v, Or.inl h1⟩
    · exact ⟨by omega, v, Or.inr ⟨by omega, h2⟩⟩

theorem meaning6_pad : ipv6Meaning cfg.withIpsec (b ++ pad) = ipv6Meaning cfg.withIpsec b := by
  obtain ⟨ver, tc, fl, pl, nh, hl, src, dst⟩ := fields6_pad h pad
  have ppl := packetLength6_pad h pad
  have walk := walk6_pad h pad
  have total := h.2.1
  have len := encodes6_len h
  have c1 : (b ++ pad).length ≥ 40 ∧ (b ++ pad).length ≥ 40 + v6PacketPayloadLength b ∧
      v6Version b = 6 := by
    have := h.1 .badVersion
    simp only [Ipv6HasError, not_and, Decidable.not_not] at this
    simp only [List.length_append]; exact ⟨by omega, by omega, this (by omega)⟩
  have c2 : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6 :=
    ⟨len, by omega, c1.2.2⟩
  unfold ipv6Meaning
  rw [ver, ppl, walk, ite_eq_left_of_eq_true _ _ (eq_true c1),
    ite_eq_left_of_eq_true _ _ (eq_true c2), tc, fl, pl, nh, hl, src, dst]
  split
  · rename_i tail _
    by_cases inside : tail.offset ≤ 40 + v6PacketPayloadLength b
    · rw [slice_pad pad (by omega)]
    · have z : 40 + v6PacketPayloadLength b - tail.offset = 0 := by omega
      simp only [z, slice, List.take_zero]
  · rfl

theorem optionLimit6_pad : ipv6OptionLimitAt cfg.withIpsec 8 (b ++ pad) = ipv6OptionLimitAt cfg.withIpsec 8 b := by
  obtain ⟨ver, -, -, pl, nh, -⟩ := fields6_pad h pad
  have ppl := packetLength6_pad h pad
  have ear := early6_pad h pad
  have declared := encodes6_declares_length h
  have len := encodes6_len h
  have total := h.2.1
  have v6 : v6Version b = 6 := by
    have := h.1 .badVersion
    simp only [Ipv6HasError, not_and, Decidable.not_not] at this
    exact this (by omega)
  have early_lim : v6EarlyHbhLimit cfg.withIpsec 8 (b ++ pad) = v6EarlyHbhLimit cfg.withIpsec 8 b := by
    unfold v6EarlyHbhLimit
    rw [pl, nh]
    by_cases zero : v6PayloadLength b = 0
    · by_cases hbh : v6NextHeader b = nhHopByHop
      · have some : v6ValidJumboField b ≠ none := fun n => declared ⟨zero, hbh, n⟩
        have field : v6JumboField b ≠ none := by intro n; apply some; simp [v6ValidJumboField, n]
        unfold v6JumboField at field
        have hfit : b.length ≥ 48 + 8 * byteAt b 41 := by
          by_contra hlt
          exact field (ite_eq_right_of_eq_false _ _ (eq_false fun c => hlt c.2))
        have hb41 : byteAt (b ++ pad) 41 = byteAt b 41 := byteAt_pad pad (by omega)
        have hlen_pad : (b ++ pad).length ≥ 48 + 8 * byteAt b 41 := by simp; omega
        simp only [hb41, zero, hbh, nhHopByHop, hfit, hlen_pad, and_self, ↓reduceIte]
        rw [slice_pad pad (by omega)]
      · simp [hbh]
    · simp [zero]
  have notSpecial : ¬ (v6PayloadLength (b ++ pad) = 0 ∧ v6NextHeader (b ++ pad) = nhHopByHop ∧
      v6ValidJumboField (b ++ pad) = none) := by
    rintro ⟨z, hb, n⟩
    rw [pl] at z
    rw [nh] at hb
    apply declared ⟨z, hb, ?_⟩
    cases v : v6ValidJumboField b with
    | none => rfl
    | some _ =>
      have : v6ValidJumboField (b ++ pad) = v6ValidJumboField b := by
        have hv : v6ValidJumboField b ≠ none := by simp [v]
        have hf : v6JumboField b ≠ none := fun hn => hv (by simp [v6ValidJumboField, hn])
        unfold v6JumboField at hf
        have hfit : b.length ≥ 48 + 8 * byteAt b 41 := by
          by_contra hlt
          exact hf (ite_eq_right_of_eq_false _ _ (eq_false fun c => hlt c.2))
        have hb41 : byteAt (b ++ pad) 41 = byteAt b 41 := byteAt_pad pad (by omega)
        have hlen_pad : (b ++ pad).length ≥ 48 + 8 * byteAt b 41 := by simp; omega
        unfold v6ValidJumboField v6JumboField
        simp only [nh, hb41, hfit, hlen_pad]
        rw [slice_pad pad (by omega)]
      rw [this, v] at n; cases n
  unfold ipv6OptionLimitAt
  simp only [List.length_append, ver, v6, ne_eq, not_true_eq_false, or_false,
    show ¬ (b.length + pad.length < 40) by omega, show ¬ (b.length < 40) by omega,
    ↓reduceIte, early_lim]
  cases v6EarlyHbhLimit cfg.withIpsec 8 b with
  | some _ => rfl
  | none =>
    simp only [ear, ppl, show ¬ (b.length + pad.length < 40 + v6PacketPayloadLength b) by omega,
      show ¬ (b.length < 40 + v6PacketPayloadLength b) by omega, or_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false notSpecial),
      ite_eq_right_of_eq_false _ _ (eq_false declared), nh, pl]
    unfold v6Payload
    rw [ppl, slice_pad pad (by omega)]

end

/-- A packet a sender encodes within the receive option limits, followed by any
link padding, is accepted by every receiver that reads ESP and AH and meets the
contract, with the packet encoded. -/
theorem ipv6_encode_decode_pad {cfg : Ipv6Config} {dec : Bytes → Except Ipv6ReceiveError Ipv6Packet}
    (c : Ipv6ReceiverContract cfg.withIpsec dec) {p : Ipv6Packet} {b : Bytes} (h : Ipv6Encodes cfg p b)
    (hlim : ipv6OptionLimitAt cfg.withIpsec 8 b = none) (pad : Bytes) : dec (b ++ pad) = .ok p := by
  have valid : Ipv6Valid cfg.withIpsec (b ++ pad) := fun e he => h.1 e ((hasError6_pad h pad e).mp he)
  have lim_pad : ipv6OptionLimitAt cfg.withIpsec 8 (b ++ pad) = none := by rw [optionLimit6_pad h pad, hlim]
  obtain ⟨p', hp⟩ := c.accepts_valid _ valid lim_pad
  have := (c.accepts_with_meaning _ p' hp).1.symm.trans ((meaning6_pad h pad).trans h.2.2.1)
  cases Option.some.inj this
  exact hp

end Witness
end FictionetSpec.Ip

end
