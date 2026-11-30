import FictionetProtoIp
import Ip.Facts.ProtoSpec

/-! # The ICMP and ICMPv6 header over a slice against RFC 792 and RFC 4443

`icmp::read` reads the header at the front of a message where it lies,
stated against the message layout of `rfc/ip`: `icmp4Meaning`,
`icmp6Meaning`, and the receive errors `Icmp4HasError` and
`Icmp6HasError`.

The reader ends at the header: the message's data is the caller's, as is
the checksum over the whole message (`.badChecksum`), and the octets after
a fixed-length message (`.trailingOctets`). It reads every type RFC 792 and
RFC 4443 define, and any other type as an unknown message whose header is
its type, code and checksum, as the spec decodes it (`.unknown`,
`.otherError`, `.otherInformational`). It refuses no type. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace IcmpHeaderRfc

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Octets -/

theorem bits_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem be16_eq (b : Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be32_eq (b : Bytes) (i : Nat) :
    be32 b i = ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 +
      byteAt b (i + 3) := by
  simp [be32, beNat, List.range_succ]

theorem lor_eq_add (a b k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have e : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [e, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem idx (b : Slice U8) (i : Usize) (h : i.val < b.length) :
    b.index_usize i = ok b.val[i.val]! := by
  have := Slice.index_usize_spec b i h
  obtain ⟨v, hv, e⟩ := ok_of_spec this
  rw [hv, e, getElem!_pos b.val i.val (by simpa [Slice.length] using h)]

theorem small (n : Nat) (h : n < 256) : n < 2 ^ UScalarTy.Usize.numBits := by
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by norm_num)
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  omega

theorem ofNat16 (x : U16) : BitVec.ofNat 16 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  show x.val % 2 ^ 16 = x.val
  exact Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)

theorem idx_lit (b : Slice U8) (i : Nat) (hi : i < 2 ^ UScalarTy.Usize.numBits) (h : i < b.length) :
    b.index_usize (UScalar.ofNatCore i hi) = ok b.val[i]! := by
  rw [idx b _ (by simpa using h)]
  simp

theorem idx_val (b : Slice U8) (i : Nat) (h : i < b.length) :
    (b.val[i]!).val = byteAt (wire b.val) i := by
  rw [byteAt_w _ _ (by simpa [Slice.length] using h)]

theorem be16_spec (b : Slice U8) (i : Usize) (h : i.val + 1 < b.length) :
    icmp.be16 b i ⦃ v => v.val = be16 (wire b.val) i.val ⦄ := by
  unfold icmp.be16
  step as ⟨x, hx⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs, _⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  simp only [UScalar.val_or]
  have hx' : x.val = byteAt (wire b.val) i.val := by
    rw [byteAt_w _ _ (by scalar_tac), hx]; try simp [getElem!_pos b.val i.val (by scalar_tac)]
  have hy' : y.val = byteAt (wire b.val) (i.val + 1) := by
    rw [byteAt_w _ _ (by scalar_tac), hy]; simp [hj, getElem!_pos b.val (i.val + 1) (by scalar_tac)]
  have bx := bits_lt x
  have by' := bits_lt y
  rw [hs, hc, hd, U8.cast_U16_val_eq, U8.cast_U16_val_eq, be16_eq, ← hx', ← hy', Nat.shiftLeft_eq]
  have u : U16.size = 65536 := by simp [U16.size, U16.numBits]
  rw [u, Nat.mod_eq_of_lt (by omega)]
  exact lor_eq_add _ _ 8 (by simp) (by omega)

theorem be32_spec (b : Slice U8) (i : Usize) (h : i.val + 3 < b.length) :
    icmp.be32 b i ⦃ v => v.val = be32 (wire b.val) i.val ⦄ := by
  unfold icmp.be32
  step as ⟨x0, h0⟩
  step as ⟨c0, hc0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨j1, hj1⟩
  step as ⟨x1, h1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨o1, ho1⟩
  step as ⟨j2, hj2⟩
  step as ⟨x2, h2⟩
  step as ⟨c2, hc2⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨o2, ho2⟩
  step as ⟨j3, hj3⟩
  step as ⟨x3, h3⟩
  step as ⟨c3, hc3⟩
  simp only [UScalar.val_or]
  have e : ∀ (k : Nat) (x : U8), i.val + k < b.length → b.val[i.val + k]! = x →
      x.val = byteAt (wire b.val) (i.val + k) := by
    intro k x hk hx
    rw [byteAt_w _ _ (by scalar_tac), ← hx]
  have b0 : x0.val = byteAt (wire b.val) i.val := by
    rw [byteAt_w _ _ (by scalar_tac), h0]
    try simp [getElem!_pos b.val i.val (by scalar_tac)]
  have b1 := e 1 x1 (by scalar_tac) (by rw [h1]; simp [hj1, getElem!_pos b.val (i.val + 1) (by scalar_tac)])
  have b2 := e 2 x2 (by scalar_tac) (by rw [h2]; simp [hj2, getElem!_pos b.val (i.val + 2) (by scalar_tac)])
  have b3 := e 3 x3 (by scalar_tac) (by rw [h3]; simp [hj3, getElem!_pos b.val (i.val + 3) (by scalar_tac)])
  have l0 := bits_lt x0
  have l1 := bits_lt x1
  have l2 := bits_lt x2
  have l3 := bits_lt x3
  have u : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have v0 : s0.val = x0.val * 2 ^ 24 := by
    rw [hs0, hc0, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v1 : s1.val = x1.val * 2 ^ 16 := by
    rw [hs1, hc1, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  have v2 : s2.val = x2.val * 2 ^ 8 := by
    rw [hs2, hc2, U8.cast_U32_val_eq, u, Nat.shiftLeft_eq]; simp; omega
  rw [ho2, UScalar.val_or, ho1, UScalar.val_or, v0, v1, v2, hc3, U8.cast_U32_val_eq, be32_eq,
    ← b0, ← b1, ← b2, ← b3]
  have e1 : x0.val * 2 ^ 24 ||| x1.val * 2 ^ 16 = x0.val * 2 ^ 24 + x1.val * 2 ^ 16 :=
    lor_eq_add _ _ 24 (by rw [Nat.mul_mod_left]) (by omega)
  have e2 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 ||| x2.val * 2 ^ 8 =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 :=
    lor_eq_add _ _ 16 (by omega) (by omega)
  have e3 : x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 ||| x3.val =
      x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 + x3.val :=
    lor_eq_add _ _ 8 (by omega) (by omega)
  rw [e1, e2, e3]
  ring

theorem be16_ok (b : Slice U8) (i : Usize) (h : i.val + 1 < b.length) :
    ∃ v, icmp.be16 b i = ok v ∧ v.val = be16 (wire b.val) i.val :=
  ok_of_spec (be16_spec b i h)

theorem be32_ok (b : Slice U8) (i : Usize) (h : i.val + 3 < b.length) :
    ∃ v, icmp.be32 b i = ok v ∧ v.val = be32 (wire b.val) i.val :=
  ok_of_spec (be32_spec b i h)

theorem echo_ok (b : Slice U8) (h : 8 ≤ b.length) :
    ∃ e, icmp.echo_at b = ok e ∧ e.identifier.val = be16 (wire b.val) 4 ∧
      e.sequence.val = be16 (wire b.val) 6 := by
  obtain ⟨i, hi, vi⟩ := be16_ok b 4#usize (by scalar_tac)
  obtain ⟨s, hs, vs⟩ := be16_ok b 6#usize (by scalar_tac)
  exact ⟨⟨i, s⟩, by simp only [icmp.echo_at, hi, hs, bind_ok], vi, vs⟩

theorem stamp_ok (b : Slice U8) (h : 20 ≤ b.length) :
    ∃ t, icmp.timestamp_at b = ok t ∧ t.echo.identifier.val = be16 (wire b.val) 4 ∧
      t.echo.sequence.val = be16 (wire b.val) 6 ∧ t.originate.val = be32 (wire b.val) 8 ∧
      t.receive.val = be32 (wire b.val) 12 ∧ t.transmit.val = be32 (wire b.val) 16 := by
  obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
  obtain ⟨o, ho, vo⟩ := be32_ok b 8#usize (by scalar_tac)
  obtain ⟨r, hr, vr⟩ := be32_ok b 12#usize (by scalar_tac)
  obtain ⟨t, ht, vt⟩ := be32_ok b 16#usize (by scalar_tac)
  exact ⟨⟨e, o, r, t⟩, by simp only [icmp.timestamp_at, he, ho, hr, ht, bind_ok],
    vi, vs, vo, vr, vt⟩

theorem ofNat8 (x : U8) : BitVec.ofNat 8 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  show x.val % 2 ^ 8 = x.val
  exact Nat.mod_eq_of_lt (by have := bits_lt x; simpa using this)

/-! ## The type and the code -/

/-- The header length `header_length` gives, on numbers. -/
def hlen4 (t : Nat) : Nat :=
  if t = 13 ∨ t = 14 then 20
  else if t = 0 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 8 ∨ t = 11 ∨ t = 12 ∨ t = 15 ∨ t = 16 then 8
  else 4

def hlen6 (t : Nat) : Nat :=
  if t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 128 ∨ t = 129 then 8 else 4

theorem u8_eq_iff (x y : U8) : x = y ↔ x.val = y.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem lit (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

theorem hlen4_spec (t : U8) : icmp.header_length .V4 t ⦃ L => L.val = hlen4 t.val ⦄ := by
  unfold icmp.header_length
  simp only
  split <;> simp_all [u8_eq_iff, hlen4, lit]

theorem hlen6_spec (t : U8) : icmp.header_length .V6 t ⦃ L => L.val = hlen6 t.val ⦄ := by
  unfold icmp.header_length
  simp only
  split <;> simp_all [u8_eq_iff, hlen6, lit]

theorem code4_spec (t c : U8) : icmp.check_received_code .V4 t c ⦃ r =>
    r = (if icmp4CodeZeroTypes t.val = true ∧ c.val ≠ 0 then .Err .Code else .Ok ()) ⦄ := by
  unfold icmp.check_received_code
  simp only
  split <;> (try split) <;> simp_all [u8_eq_iff, icmp4CodeZeroTypes, lit]

theorem code6_spec (t c : U8) : icmp.check_received_code .V6 t c ⦃ r =>
    r = (if (t.val = 128 ∨ t.val = 129) ∧ c.val ≠ 0 then .Err .Code else .Ok ()) ⦄ := by
  unfold icmp.check_received_code
  simp only
  split <;> (try split) <;> simp_all [u8_eq_iff, lit]

/-! ## The message, read where it lies -/

/-- The meaning a translated message gives an ICMP message of octets `M`
(the fields RFC 792 defines, the data after the header from `M`). -/
def meaning4 (M : Bytes) : icmp.Message → Option Icmp4Message
  | .V4EchoReply e =>
    some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V4DestinationUnreachable c n =>
    some (.destinationUnreachable (BitVec.ofNat 8 c.val)
      (match n with
       | .Unused => none
       | .Mtu v => some (BitVec.ofNat 16 v.val)) (M.drop 8))
  | .V4SourceQuench => some (.sourceQuench 0 (M.drop 8))
  | .V4Redirect c g =>
    some (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4)) (M.drop 8))
  | .V4EchoRequest e =>
    some (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V4TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V4ParameterProblem c p =>
    some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) (M.drop 8))
  | .V4TimestampRequest t =>
    some (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val) (BitVec.ofNat 16 t.echo.sequence.val)
      (BitVec.ofNat 32 t.originate.val) (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
  | .V4TimestampReply t =>
    some (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
      (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
      (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
  | .V4InformationRequest e =>
    some (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val))
  | .V4InformationReply e =>
    some (.informationReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val))
  | .V4Unknown k c => some (.unknown (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4))
  | _ => none

/-- The type and the code of a message of at least two octets. -/
theorem kc (b : Slice U8) (h2 : 2 ≤ b.length) :
    byteAt (wire b.val) 0 = (b.val[0]!).val ∧ byteAt (wire b.val) 1 = (b.val[1]!).val :=
  ⟨(idx_val b 0 (by omega)).symm, (idx_val b 1 (by omega)).symm⟩

theorem nhm_eq (c : U8) (low : U16) :
    icmp.next_hop_mtu c low = ok (if c.val = 4 then .Mtu low else .Unused) := by
  unfold icmp.next_hop_mtu
  by_cases h : c.val = 4
  · have : c = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp [this, h]
  · have : c ≠ 4#u8 := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem read4_spec (b : Slice U8) (h2 : 2 ≤ b.length)
    (hL : hlen4 (byteAt (wire b.val) 0) ≤ b.length)
    (hc : ¬ (icmp4CodeZeroTypes (byteAt (wire b.val) 0) = true ∧ byteAt (wire b.val) 1 ≠ 0)) :
    icmp.read_message .V4 b ⦃ msg => icmp4Meaning (wire b.val) = meaning4 (wire b.val) msg ⦄ := by
  have hb : (wire b.val).length = b.length := by simp [Slice.length]
  have hbv : b.val.length = b.length := rfl
  obtain ⟨t0, c1⟩ := kc b h2
  unfold icmp.read_message
  rw [idx_lit b 1 (small _ (by norm_num)) (by omega), idx_lit b 0 (small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  split
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 0 := by
      have e : b.val[0]! = 0#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 3 := by
      have e : b.val[0]! = 3#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨w, hw, vw⟩ := be16_ok b 6#usize (by scalar_tac)
    rw [hw]; simp only [bind_ok, nhm_eq, WP.spec_ok, meaning4]
    simp only [← c1]
    unfold icmp4Meaning
    have hl : ¬ (wire b.val).length < 8 := by omega
    simp only [icmpType, icmpCode, k, icmp4MinLength, hl]
    have vw' : w.val = be16 (wire b.val) 6 := by simpa using vw
    by_cases h4 : byteAt (wire b.val) 1 = 4
    · simp [h4]
      exact ⟨hL, by rw [← vw', ofNat16]⟩
    · simp [h4]
      exact hL
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 4 := by
      have e : b.val[0]! = 4#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    simp only [WP.spec_ok, meaning4]
    try simp only [← c1]
    unfold icmp4Meaning; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 5 := by
      have e : b.val[0]! = 5#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    rw [idx_lit b 4 (small _ (by norm_num)) (by omega), idx_lit b 5 (small _ (by norm_num)) (by omega),
      idx_lit b 6 (small _ (by norm_num)) (by omega), idx_lit b 7 (small _ (by norm_num)) (by omega)]
    simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning
    have g : beNat (wire (Std.Array.make 4#usize [b.val[4]!, b.val[5]!, b.val[6]!, b.val[7]!]).val) 0 4 =
        be32 (wire b.val) 4 := by
      rw [be32_eq, ← idx_val b 4 (by omega), ← idx_val b 5 (by omega), ← idx_val b 6 (by omega),
        ← idx_val b 7 (by omega)]
      simp [beNat, List.range_succ, byteAt]
    simp only [← c1, g]
    simp [icmpType, icmpCode, k, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 8 := by
      have e : b.val[0]! = 8#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 11 := by
      have e : b.val[0]! = 11#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    simp only [WP.spec_ok, meaning4]
    try simp only [← c1]
    unfold icmp4Meaning; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 12 := by
      have e : b.val[0]! = 12#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    rw [idx_lit b 4 (small _ (by norm_num)) (by omega)]
    simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning
    simp only [← c1, idx_val b 4 (by omega)]
    simp [icmpType, icmpCode, k, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 13 := by
      have e : b.val[0]! = 13#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨t, ht, vi, vs, vo, vr, vt⟩ := stamp_ok b (by omega)
    rw [ht]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs, ← vo, ← vr, ← vt]
    simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 14 := by
      have e : b.val[0]! = 14#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨t, ht, vi, vs, vo, vr, vt⟩ := stamp_ok b (by omega)
    rw [ht]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs, ← vo, ← vr, ← vt]
    simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 15 := by
      have e : b.val[0]! = 15#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 16 := by
      have e : b.val[0]! = 16#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen4, icmp4CodeZeroTypes] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning4]
    unfold icmp4Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp4MinLength, hb]; omega
  · rename_i n0 n3 n4 n5 n8 n11 n12 n13 n14 n15 n16
    simp only [WP.spec_ok, meaning4]
    simp only [u8_eq_iff, lit] at n0 n3 n4 n5 n8 n11 n12 n13 n14 n15 n16
    simp at n0 n3 n4 n5 n8 n11 n12 n13 n14 n15 n16
    rw [t0] at hL
    simp [hlen4, n0, n3, n4, n5, n8, n11, n12, n13, n14, n15, n16] at hL
    unfold icmp4Meaning
    simp only [← c1, ← t0]
    simp [icmpType, icmpCode, icmp4MinLength, hb, t0, n0, n3, n4, n5, n8, n11, n12, n13,
      n14, n15, n16]
    omega

/-! ## ICMPv6 -/

/-- The meaning a translated message gives an ICMPv6 message of octets `M`
(RFC 4443 sections 3 and 4). -/
def meaning6 (M : Bytes) : icmp.Message → Option Icmp6Message
  | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (M.drop 8))
  | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V6ParameterProblem c p =>
    some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (M.drop 8))
  | .V6EchoRequest e =>
    some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V6EchoReply e =>
    some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V6Unknown k c =>
    some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4)
      else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4))
  | _ => none

theorem read6_spec (b : Slice U8) (h2 : 2 ≤ b.length)
    (hL : hlen6 (byteAt (wire b.val) 0) ≤ b.length)
    (hc : ¬ ((byteAt (wire b.val) 0 = 128 ∨ byteAt (wire b.val) 0 = 129) ∧ byteAt (wire b.val) 1 ≠ 0)) :
    icmp.read_message .V6 b ⦃ msg => icmp6Meaning (wire b.val) = meaning6 (wire b.val) msg ⦄ := by
  have hb : (wire b.val).length = b.length := by simp [Slice.length]
  have hbv : b.val.length = b.length := rfl
  obtain ⟨t0, c1⟩ := kc b h2
  unfold icmp.read_message
  rw [idx_lit b 1 (small _ (by norm_num)) (by omega), idx_lit b 0 (small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  split
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 1 := by
      have e : b.val[0]! = 1#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    simp only [WP.spec_ok, meaning6]
    try simp only [← c1]
    unfold icmp6Meaning; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 2 := by
      have e : b.val[0]! = 2#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    obtain ⟨w, hw, vw⟩ := be32_ok b 4#usize (by scalar_tac)
    have vw' : w.val = be32 (wire b.val) 4 := by simpa using vw
    rw [hw]; simp only [bind_ok, WP.spec_ok, meaning6]
    try simp only [← c1]
    unfold icmp6Meaning; rw [← vw']; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 3 := by
      have e : b.val[0]! = 3#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    simp only [WP.spec_ok, meaning6]
    try simp only [← c1]
    unfold icmp6Meaning; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 4 := by
      have e : b.val[0]! = 4#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    obtain ⟨w, hw, vw⟩ := be32_ok b 4#usize (by scalar_tac)
    have vw' : w.val = be32 (wire b.val) 4 := by simpa using vw
    rw [hw]; simp only [bind_ok, WP.spec_ok, meaning6]
    try simp only [← c1]
    unfold icmp6Meaning; rw [← vw']; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 128 := by
      have e : b.val[0]! = 128#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning6]
    unfold icmp6Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i heq
    have k : byteAt (wire b.val) 0 = 129 := by
      have e : b.val[0]! = 129#uscalar := by simpa using heq
      rw [t0, e]; rfl
    rw [k] at hL hc; simp [hlen6] at hL hc
    obtain ⟨e, he, vi, vs⟩ := echo_ok b (by omega)
    rw [he]; simp only [bind_ok, WP.spec_ok, meaning6]
    unfold icmp6Meaning; rw [← vi, ← vs]; simp [icmpType, icmpCode, k, hc, icmp6IsKnown, hb]; omega
  · rename_i n1 n2 n3 n4 n128 n129
    simp only [WP.spec_ok, meaning6]
    simp only [u8_eq_iff, lit] at n1 n2 n3 n4 n128 n129
    simp at n1 n2 n3 n4 n128 n129
    rw [t0] at hL
    simp [hlen6, n1, n2, n3, n4, n128, n129] at hL
    simp only [← c1, ← t0]
    unfold icmp6Meaning
    simp [icmpType, icmpCode, icmp6IsKnown, hb, t0, n1, n2, n3, n4, n128, n129]
    refine ⟨by omega, ?_⟩
    split <;> rfl

/-! ## The top theorems -/

/-- RFC 792 and RFC 1122 3.2.2, receiving an ICMP message: `icmp::read`, over
the octets of the message, gives no header
only when the message is shorter than its type's format (`.truncated`);
refuses only a code other than 0 where the format says "Code 0"
(`.undefinedCode`, which a receiver may reject); and otherwise gives the
checksum field and a message that is the spec's meaning of the octets,
field by field, with the data after the header. A type the spec decodes as
unknown is read as unknown, for the caller to discard. -/
theorem icmp4_header_decode (m : Slice U8) :
    icmp.read .V4 m ⦃ r =>
        match r with
        | .Ok h =>
          h.checksum.val = be16 (wire m.val) 2 ∧
          icmp4Meaning (wire m.val) = (match h.message with
            | .V4EchoReply e =>
              some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m.val).drop 8))
            | .V4DestinationUnreachable c n =>
              some (.destinationUnreachable (BitVec.ofNat 8 c.val)
                (match n with
                 | .Unused => none
                 | .Mtu v => some (BitVec.ofNat 16 v.val)) ((wire m.val).drop 8))
            | .V4SourceQuench => some (.sourceQuench 0 ((wire m.val).drop 8))
            | .V4Redirect c g =>
              some (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4))
                ((wire m.val).drop 8))
            | .V4EchoRequest e =>
              some (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m.val).drop 8))
            | .V4TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire m.val).drop 8))
            | .V4ParameterProblem c p =>
              some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) ((wire m.val).drop 8))
            | .V4TimestampRequest t =>
              some (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val)
                (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
                (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
            | .V4TimestampReply t =>
              some (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
                (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
                (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
            | .V4InformationRequest e =>
              some (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val)
                (BitVec.ofNat 16 e.sequence.val))
            | .V4InformationReply e =>
              some (.informationReply 0 (BitVec.ofNat 16 e.identifier.val)
                (BitVec.ofNat 16 e.sequence.val))
            | .V4Unknown k c =>
              some (.unknown (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m.val).drop 4))
            | _ => none)
        | .Err e =>
          (e = .Cut ∧ Icmp4HasError (wire m.val) .truncated) ∨
          (e = .Code ∧ Icmp4HasError (wire m.val) .undefinedCode) ⦄ := by
  have hb : (wire m.val).length = m.length := by simp [Slice.length]
  have hbv : m.val.length = m.length := rfl
  unfold icmp.read
  dsimp only
  split
  · rename_i h
    rw [WP.spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    show (wire m.val).length < icmp4MinLength (icmpType (wire m.val))
    have : m.length < 2 := by scalar_tac
    unfold icmp4MinLength; split_ifs <;> omega
  rename_i h2
  have h2' : 2 ≤ m.length := by scalar_tac
  obtain ⟨t0, c1⟩ := kc m h2'
  rw [idx_lit m 0 (small _ (by norm_num)) (by omega), idx_lit m 1 (small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  step with code4_spec as ⟨r, hr⟩
  rw [hr]
  split_ifs with hz
  · simp only [bind_ok]
    rw [WP.spec_ok]
    refine Or.inr ⟨rfl, by omega, ?_, ?_⟩
    · show icmp4CodeZeroTypes (byteAt (wire m.val) 0) = true; rw [t0]; exact hz.1
    · show byteAt (wire m.val) 1 ≠ 0; rw [c1]; exact hz.2
  simp only [bind_ok]
  step with hlen4_spec as ⟨L, hL⟩
  have ml : hlen4 (byteAt (wire m.val) 0) = icmp4MinLength (icmpType (wire m.val)) := by
    unfold hlen4 icmp4MinLength icmpType; split_ifs <;> omega
  split
  · rename_i hcut
    rw [WP.spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    show (wire m.val).length < icmp4MinLength (icmpType (wire m.val))
    rw [← ml, t0, ← hL]; scalar_tac
  rename_i hin
  have l4 : 4 ≤ L.val := by
    rw [hL]; unfold hlen4; split_ifs <;> omega
  obtain ⟨w, hw, vw⟩ := be16_ok m 2#usize (by scalar_tac)
  rw [hw]
  try simp only [bind_ok]
  apply WP.spec_bind (read4_spec m h2' (by rw [t0, ← hL]; scalar_tac)
    (by rw [t0, c1]; exact hz))
  intro msg hmsg
  simp only [WP.spec_ok]
  refine ⟨by simpa using vw, ?_⟩
  rw [hmsg]
  cases msg <;> rfl

/-- RFC 4443 2.4 and sections 3 and 4, receiving an ICMPv6 message: `icmp::read`,
over the octets of the message,
gives no header only when the message is shorter than its type's format
(`.truncated`, for every source and destination); refuses only a code
other than 0 in an Echo Request or Reply (`.undefinedCode`, which a
receiver may reject); and otherwise gives the checksum field and a message
that is the spec's meaning of the octets, field by field, with the data
after the header. A type the spec decodes as another error message is read
as one, for the upper layer (RFC 4443 2.4 (a)), and another informational
message likewise, for the caller to discard (2.4 (b)). -/
theorem icmp6_header_decode (m : Slice U8) :
    icmp.read .V6 m ⦃ r =>
        match r with
        | .Ok h =>
          h.checksum.val = be16 (wire m.val) 2 ∧
          icmp6Meaning (wire m.val) = (match h.message with
            | .V6DestinationUnreachable c =>
              some (.destinationUnreachable (BitVec.ofNat 8 c.val) ((wire m.val).drop 8))
            | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) ((wire m.val).drop 8))
            | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire m.val).drop 8))
            | .V6ParameterProblem c p =>
              some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) ((wire m.val).drop 8))
            | .V6EchoRequest e =>
              some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m.val).drop 8))
            | .V6EchoReply e =>
              some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m.val).drop 8))
            | .V6Unknown k c =>
              some (if k.val < 128 then
                  .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m.val).drop 4)
                else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m.val).drop 4))
            | _ => none)
        | .Err e =>
          (e = .Cut ∧ ∀ src dst, Icmp6HasError src dst (wire m.val) .truncated) ∨
          (e = .Code ∧ ∀ src dst, Icmp6HasError src dst (wire m.val) .undefinedCode) ⦄ := by
  have hb : (wire m.val).length = m.length := by simp [Slice.length]
  have hbv : m.val.length = m.length := rfl
  unfold icmp.read
  dsimp only
  split
  · rename_i h
    rw [WP.spec_ok]
    refine Or.inl ⟨rfl, fun _ _ => ?_⟩
    show (wire m.val).length < (if icmp6IsKnown (icmpType (wire m.val)) then 8 else 4)
    have : m.length < 2 := by scalar_tac
    split_ifs <;> omega
  rename_i h2
  have h2' : 2 ≤ m.length := by scalar_tac
  obtain ⟨t0, c1⟩ := kc m h2'
  rw [idx_lit m 0 (small _ (by norm_num)) (by omega), idx_lit m 1 (small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  step with code6_spec as ⟨r, hr⟩
  rw [hr]
  split_ifs with hz
  · simp only [bind_ok]
    rw [WP.spec_ok]
    refine Or.inr ⟨rfl, fun _ _ => ⟨by omega, ?_, ?_⟩⟩
    · show byteAt (wire m.val) 0 = 128 ∨ byteAt (wire m.val) 0 = 129; rw [t0]; exact hz.1
    · show byteAt (wire m.val) 1 ≠ 0; rw [c1]; exact hz.2
  simp only [bind_ok]
  step with hlen6_spec as ⟨L, hL⟩
  have ml : hlen6 (byteAt (wire m.val) 0) = (if icmp6IsKnown (icmpType (wire m.val)) then 8 else 4) := by
    unfold hlen6 icmpType icmp6IsKnown; simp
  split
  · rename_i hcut
    rw [WP.spec_ok]
    refine Or.inl ⟨rfl, fun _ _ => ?_⟩
    show (wire m.val).length < (if icmp6IsKnown (icmpType (wire m.val)) then 8 else 4)
    rw [← ml, t0, ← hL]; scalar_tac
  rename_i hin
  have l4 : 4 ≤ L.val := by
    rw [hL]; unfold hlen6; split_ifs <;> omega
  obtain ⟨w, hw, vw⟩ := be16_ok m 2#usize (by scalar_tac)
  rw [hw]
  try simp only [bind_ok]
  apply WP.spec_bind (read6_spec m h2' (by rw [t0, ← hL]; scalar_tac)
    (by rw [t0, c1]; exact hz))
  intro msg hmsg
  simp only [WP.spec_ok]
  refine ⟨by simpa using vw, ?_⟩
  rw [hmsg]
  cases msg <;> rfl

#print axioms icmp4_header_decode
#print axioms icmp6_header_decode

end IcmpHeaderRfc
