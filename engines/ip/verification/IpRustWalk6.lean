import IpRustPayload6
import IpRustDispatch4

/-! # The IPv6 header walk is the spec's

`walk6.rs` is `IpSpec.walk` and `IpSpec.options` (RFC 8200 4, 4.2-4.5 and
4.7; RFC 2675 2-3; RFC 2711 2):

* `option_step_step`: one option, Pad1, PadN, Router Alert (two octets of
  data, only in Hop-by-Hop), Jumbo Payload (only in Hop-by-Hop, four octets,
  with a zero Payload Length and a length above 65,535), a known option, or
  an unrecognized one acting on its two high-order bits, is `optionOne`, one
  step of `IpSpec.options`.
* `options6_spec`: the options of a header, in order, are `IpSpec.options`.
* `walk_step_step`: one header, Hop-by-Hop only first, an options header, a
  Routing header with Segments Left zero, a Fragment header, No Next Header
  or an upper-layer header, is `walkOne`, one step of `IpSpec.walk`. The
  first Hop-by-Hop header of a packet with a zero Payload Length and no valid
  Jumbo option is read from all that arrived and ends in Parameter Problem
  code 0 (RFC 2675 3).
* `walk6_spec`: the walk is `IpSpec.walkFrom`.

The walk compares lengths by subtraction and reads Hdr Ext Len through
`byte_after`, so every statement holds for any slice and any position. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-! ## Reading fields anywhere in the packet -/

theorem be16_at (p : Slice U8) (i : Usize) (hi : i.val + 1 ≤ Usize.max) :
    wire.be16 p i ⦃ v => v.val = FictionetSpec.Ip.be16 (octets p.val) i.val ⦄ := by
  unfold wire.be16
  step*
  have hh : high.val = i1.val := by
    rw [high_post, UScalar.cast_val_eq]; have := i1.hBounds; simp at this ⊢; omega
  have hl : low.val = i3.val := by
    rw [low_post, UScalar.cast_val_eq]; have := i3.hBounds; simp at this ⊢; omega
  have b1 : i1.val < 256 := by have := i1.hBounds; simpa using this
  have b3 : i3.val < 2 ^ 8 := by have := i3.hBounds; simpa using this
  have h4 : i4.val = i1.val <<< 8 := by
    rw [i4_post, hh, Nat.shiftLeft_eq]
    have size : U16.size = 65536 := by simp [U16.size, U16.numBits]
    rw [size]
    apply Nat.mod_eq_of_lt
    omega
  rw [UScalar.val_or, h4, hl, shift_or _ _ _ b3, i1_post, i3_post, i2_post]
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]

theorem be32_at (p : Slice U8) (i : Usize) (hi : i.val + 3 ≤ Usize.max) :
    wire.be32 p i ⦃ v => v.val = FictionetSpec.Ip.be32 (octets p.val) i.val ⦄ := by
  unfold wire.be32
  step*
  have h1 := i1.hBounds; have h3 := i3.hBounds; have h5 := i5.hBounds; have h7 := i7.hBounds
  simp only [UScalar.val_or]
  rw [i12_post, UScalar.val_or, i10_post, UScalar.val_or, i8_post, i9_post, i11_post,
    a_post, b_post, c_post, d_post, cast8_32, cast8_32, cast8_32, cast8_32,
    small_shift _ _ (by simpa using h1) (by omega), small_shift _ _ (by simpa using h3) (by omega),
    small_shift _ _ (by simpa using h5) (by omega),
    bytes4_or _ _ _ _ (by simpa using h3) (by simpa using h5) (by simpa using h7),
    i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post]
  simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]
  ring

/-! ## Views of the walk's results -/

/-- The spec's reading of an option walk result. -/
def optionWalkOf : walk6.OptionWalk → IpSpec.OptionWalk
  | .Ok => .ok
  | .Discard => .discard
  | .Problem pointer exempt => .problem pointer.val exempt
  | .Malformed pointer => .malformed pointer.val

/-- One option: the position of the next one, or the walk's result. -/
def optionStepOf : walk6.OptionStep → Nat ⊕ IpSpec.OptionWalk
  | .Next next => .inl next.val
  | .Done result => .inr (optionWalkOf result)

/-- The spec's reading of a header walk result. -/
def walkOf : walk6.Walk → IpSpec.Walk
  | .Upper protocol position => .upper protocol.val position.val
  | .NoNext => .noNext
  | .Fragment position field => .fragment position.val field.val
  | .Problem code pointer exempt => .problem code.val pointer.val exempt
  | .Discard => .discard
  | .Truncated => .truncated

/-- One header: the next Next Header, its position and the octet that named
it, or the walk's result. -/
def walkStepOf : walk6.WalkStep → (Nat × Nat × Nat) ⊕ IpSpec.Walk
  | .Next nh position field => .inl (nh.val, position.val, field.val)
  | .Done result => .inr (walkOf result)

/-- `Order.First` is the spec's `first`. -/
def orderFirst : walk6.Order → Bool
  | .First => true
  | .Later => false

/-! ## One step of the spec -/

section Spec

open FictionetSpec.Ip (be16 be32 v6PayloadLength)

/-- One option of `IpSpec.options` at `position < finish` (RFC 8200 4.2,
RFC 2711 2, RFC 2675 2-3). -/
def optionOne (cfg : IpSpec.Config) (p : List UInt8) (multicast hopByHop : Bool)
    (position finish : Nat) : Nat ⊕ IpSpec.OptionWalk :=
  if byteAt p position = 0 then .inl (position + 1)
  else if finish < position + 2 + byteAt p (position + 1) then .inr .discard
  else if byteAt p position = 5 ∧ hopByHop then
    if byteAt p (position + 1) ≠ 2 then .inr (.malformed (position + 1))
    else .inl (position + 2 + byteAt p (position + 1))
  else if byteAt p position = 194 then
    if ¬ hopByHop then
      if multicast then .inr .discard else .inr (.problem position false)
    else if byteAt p (position + 1) ≠ 4 then .inr (.malformed (position + 1))
    else if v6PayloadLength p ≠ 0 then .inr (.malformed position)
    else if be32 p (position + 2) ≤ 65535 then .inr (.malformed (position + 2))
    else .inl (position + 2 + byteAt p (position + 1))
  else if byteAt p position = 1 ∨ cfg.knownOption6 (byteAt p position) = true then
    .inl (position + 2 + byteAt p (position + 1))
  else if byteAt p position / 64 = 0 then .inl (position + 2 + byteAt p (position + 1))
  else if byteAt p position / 64 = 1 then .inr .discard
  else if byteAt p position / 64 = 2 then .inr (.problem position true)
  else if multicast then .inr .discard
  else .inr (.problem position false)

theorem options_succ (cfg : IpSpec.Config) (p : List UInt8) (multicast hopByHop : Bool)
    (fuel position finish : Nat) (lt : position < finish) :
    IpSpec.options cfg p multicast hopByHop (fuel + 1) position finish =
      match optionOne cfg p multicast hopByHop position finish with
      | .inl next => IpSpec.options cfg p multicast hopByHop fuel next finish
      | .inr result => result := by
  have nle : ¬ finish ≤ position := by omega
  rw [IpSpec.options]
  simp only [nle, ↓reduceIte, optionOne]
  split_ifs <;> rfl

/-- The header walk's `missingJumbo` (RFC 2675 3). -/
def missingJumbo (p : List UInt8) (nh : Nat) (first : Bool) : Bool :=
  first && nh == 0 && v6PayloadLength p == 0 && (IpSpec.validJumbo6 p).isNone

/-- One header of `IpSpec.walk` (RFC 8200 4, 4.4, 4.5, 4.7; RFC 2675 3). -/
def walkOne (cfg : IpSpec.Config) (p : List UInt8) (limit : Nat) (multicast : Bool)
    (nh position field : Nat) (first : Bool) : (Nat × Nat × Nat) ⊕ IpSpec.Walk :=
  if nh = 59 then .inr .noNext
  else if nh = 0 ∧ first = false then .inr (.problem 1 field false)
  else if nh = 44 then
    if IpSpec.payloadLength6 p > 65535 then .inr (.problem 0 position false)
    else if limit < position + 8 then .inr .truncated
    else if be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0 then
      .inr (.problem 1 position false)
    else .inr (.fragment position field)
  else if nh = 0 ∨ nh = 60 ∨ nh = 43 then
    if (if missingJumbo p nh first then p.length else limit) <
        position + (8 + 8 * byteAt p (position + 1)) then
      if missingJumbo p nh first then .inr (.problem 0 4 false) else .inr .truncated
    else if nh = 43 then
      if byteAt p (position + 3) = 0 then
        .inl (byteAt p position, position + (8 + 8 * byteAt p (position + 1)), position)
      else .inr (.problem 0 (position + 2) false)
    else
      match IpSpec.options cfg p multicast (nh == 0) (8 + 8 * byteAt p (position + 1) - 2)
          (position + 2) (position + (8 + 8 * byteAt p (position + 1))) with
      | .ok => if missingJumbo p nh first then .inr (.problem 0 4 false) else
          .inl (byteAt p position, position + (8 + 8 * byteAt p (position + 1)), position)
      | .discard => .inr .discard
      | .problem pointer exempt => .inr (.problem 2 pointer exempt)
      | .malformed pointer => .inr (.problem 0 pointer false)
  else if nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ cfg.upper6 nh = true then .inr (.upper nh position)
  else .inr (.problem 1 field false)

/-- The rest of `IpSpec.walk` after one header: go on with `fuel` steps from
the next header, or the result. -/
def walkCont (cfg : IpSpec.Config) (p : List UInt8) (limit : Nat) (multicast : Bool)
    (fuel : Nat) : (Nat × Nat × Nat) ⊕ IpSpec.Walk → IpSpec.Walk
  | .inl (nh', position', field') => IpSpec.walk cfg p limit multicast fuel nh' position' field' false
  | .inr result => result

theorem walk_succ (cfg : IpSpec.Config) (p : List UInt8) (limit : Nat) (multicast : Bool)
    (fuel nh position field : Nat) (first : Bool) :
    IpSpec.walk cfg p limit multicast (fuel + 1) nh position field first =
      walkCont cfg p limit multicast fuel (walkOne cfg p limit multicast nh position field first) := by
  rw [IpSpec.walk]
  simp only [walkOne, missingJumbo]
  generalize IpSpec.options cfg p multicast (nh == 0) (8 + 8 * byteAt p (position + 1) - 2)
    (position + 2) (position + (8 + 8 * byteAt p (position + 1))) = o
  by_cases a : nh = 59
  · rw [ite_eq_left a, ite_eq_left a]; rfl
  rw [ite_eq_right a, ite_eq_right a]
  by_cases b : nh = 0 ∧ first = false
  · rw [ite_eq_left b, ite_eq_left b]; rfl
  rw [ite_eq_right b, ite_eq_right b]
  by_cases c : nh = 44
  · rw [ite_eq_left c, ite_eq_left c]
    by_cases d : IpSpec.payloadLength6 p > 65535
    · rw [ite_eq_left d, ite_eq_left d]; rfl
    rw [ite_eq_right d, ite_eq_right d]
    by_cases e : limit < position + 8
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    rw [ite_eq_right e, ite_eq_right e]
    by_cases f : be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0
    · rw [ite_eq_left f, ite_eq_left f]; rfl
    · rw [ite_eq_right f, ite_eq_right f]; rfl
  rw [ite_eq_right c, ite_eq_right c]
  by_cases g : nh = 0 ∨ nh = 60 ∨ nh = 43
  · rw [ite_eq_left g, ite_eq_left g]
    by_cases mm : (first && nh == 0 && v6PayloadLength p == 0 &&
        (IpSpec.validJumbo6 p).isNone) = true
    · simp only [mm, ↓reduceIte]
      by_cases h : p.length < position + (8 + 8 * byteAt p (position + 1))
      · simp only [h, ↓reduceIte, walkCont]
      · simp only [h, ↓reduceIte]
        by_cases r : nh = 43
        · by_cases z : byteAt p (position + 3) = 0 <;> simp only [r, z, ↓reduceIte, walkCont]
        · cases o <;> simp only [r, ↓reduceIte, walkCont]
    · simp only [mm, Bool.false_eq_true, ↓reduceIte]
      by_cases h : limit < position + (8 + 8 * byteAt p (position + 1))
      · simp only [h, ↓reduceIte, walkCont]
      · simp only [h, ↓reduceIte]
        by_cases r : nh = 43
        · by_cases z : byteAt p (position + 3) = 0 <;> simp only [r, z, ↓reduceIte, walkCont]
        · cases o <;> simp only [r, ↓reduceIte, walkCont]
  · rw [ite_eq_right g, ite_eq_right g]
    by_cases u : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ cfg.upper6 nh = true
    · rw [ite_eq_left u, ite_eq_left u]; rfl
    · rw [ite_eq_right u, ite_eq_right u]; rfl

/-- A header the walk goes on from ends by `limit`. -/
theorem walkOne_next {cfg : IpSpec.Config} {p : List UInt8} {limit : Nat} {multicast : Bool}
    {nh position field : Nat} {first : Bool} {nh' position' field' : Nat}
    (h : walkOne cfg p limit multicast nh position field first = .inl (nh', position', field')) :
    position' ≤ limit ∧ nh' < 256 := by
  have byte : ∀ i, byteAt p i < 256 := fun i => by
    unfold byteAt
    cases (p[i]?) with
    | none => simp
    | some x => simpa using x.toNat_lt
  unfold walkOne at h
  generalize IpSpec.options cfg p multicast (nh == 0) (8 + 8 * byteAt p (position + 1) - 2)
    (position + 2) (position + (8 + 8 * byteAt p (position + 1))) = o at h
  cases o <;> split_ifs at h <;> simp at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    first
    | exact ⟨by omega, byte _⟩
    | (exfalso; simp_all [missingJumbo])

end Spec

/-! ## The translated steps -/

@[step]
theorem set256_has_step (s : config.Set256) (v : U8) :
    config.Set256.has s v ⦃ b => b = bit s v.val ⦄ := by
  rw [set256_has_spec]
  simp

@[step]
theorem unrecognized_step (kind : U8) (at_ next : Usize) (multicast : Bool) :
    walk6.unrecognized kind at_ next multicast ⦃ st => optionStepOf st =
      if kind.val / 64 = 0 then .inl next.val
      else if kind.val / 64 = 1 then .inr .discard
      else if kind.val / 64 = 2 then .inr (.problem at_.val true)
      else if multicast then .inr .discard
      else .inr (.problem at_.val false) ⦄ := by
  unfold walk6.unrecognized
  obtain ⟨a, ha, av⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec (x := kind) (y := 6#i32)
    (by decide) (by decide))
  have a64 : a.val = kind.val / 64 := by
    rw [av.1, Nat.shiftRight_eq_div_pow]; rfl
  simp only [ha, bind_ok]
  by_cases z : a = 0#u8
  · have : kind.val / 64 = 0 := by rw [← a64, z]; rfl
    simp [z, this, optionStepOf]
  · have z' : kind.val / 64 ≠ 0 := by rw [← a64]; simpa [u_eq] using z
    by_cases o : a = 1#u8
    · have : kind.val / 64 = 1 := by rw [← a64, o]; rfl
      simp [z, o, this, optionStepOf, optionWalkOf]
    · have o' : kind.val / 64 ≠ 1 := by rw [← a64]; simpa [u_eq] using o
      by_cases t : a = 2#u8
      · have : kind.val / 64 = 2 := by rw [← a64, t]; rfl
        simp [z, o, t, this, optionStepOf, optionWalkOf]
      · have t' : kind.val / 64 ≠ 2 := by rw [← a64]; simpa [u_eq] using t
        cases multicast <;> simp [z, o, t, z', o', t', optionStepOf, optionWalkOf]

@[step]
theorem jumbo_option_step (p : Slice U8) (at_ next : Usize) (hopByHop multicast : Bool)
    (hnext : next.val = at_.val + 2 + byteAt (octets p.val) (at_.val + 1)) :
    walk6.jumbo_option p at_ next hopByHop multicast ⦃ st => optionStepOf st =
      if ¬ hopByHop then
        (if multicast then .inr .discard else .inr (.problem at_.val false))
      else if byteAt (octets p.val) (at_.val + 1) ≠ 4 then .inr (.malformed (at_.val + 1))
      else if FictionetSpec.Ip.v6PayloadLength (octets p.val) ≠ 0 then .inr (.malformed at_.val)
      else if FictionetSpec.Ip.be32 (octets p.val) (at_.val + 2) ≤ 65535 then
        .inr (.malformed (at_.val + 2))
      else .inl next.val ⦄ := by
  unfold walk6.jumbo_option
  cases hopByHop
  · cases multicast <;> simp [optionStepOf, optionWalkOf]
  · have nb : next.val ≤ Usize.max := by scalar_tac
    obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
      (by simp; omega))
    obtain ⟨b, hb, bv⟩ := byte_at_spec p i
    have iv' : i.val = at_.val + 1 := by simpa using iv
    simp only [↓reduceIte, hi, hb, bind_ok]
    by_cases four : b != 4#u8
    · have : byteAt (octets p.val) (at_.val + 1) ≠ 4 := by
        rw [← iv', ← bv]; simpa [u_eq] using four
      simp [four, this, optionStepOf, optionWalkOf, iv']
    · have : byteAt (octets p.val) (at_.val + 1) = 4 := by
        rw [← iv', ← bv]; simpa [u_eq] using four
      obtain ⟨w, hw, wv⟩ := ok_of_spec (be16_at p 4#usize (by scalar_tac))
      simp only [four, this, hw, bind_ok, Bool.false_eq_true, ↓reduceIte, ne_eq,
        not_true_eq_false, not_false_eq_true]
      have base : FictionetSpec.Ip.v6PayloadLength (octets p.val) = w.val := by
        rw [wv]; rfl
      by_cases zero : w != 0#u16
      · have : w.val ≠ 0 := by simpa [u_eq] using zero
        simp [zero, base, this, optionStepOf, optionWalkOf]
      · have : w.val = 0 := by simpa [u_eq] using zero
        have six : at_.val + 6 ≤ Usize.max := by
          have four' : byteAt (octets p.val) (at_.val + 1) = 4 := by
            rw [← iv', ← bv]; simpa [u_eq] using four
          omega
        obtain ⟨j, hj, jv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize)
          (by simp; omega))
        have jv' : j.val = at_.val + 2 := by simpa using jv
        obtain ⟨v, hv, vv⟩ := ok_of_spec (be32_at p j (by omega))
        simp only [zero, base, this, hj, hv, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [jv'] at vv
        by_cases small : v ≤ 65535#u32
        · have : v.val ≤ 65535 := small
          simp [small, ← vv, this, optionStepOf, optionWalkOf, jv']
        · have : ¬ v.val ≤ 65535 := small
          simp [small, ← vv, this, optionStepOf]

/-- One option is `optionOne`. -/
@[step]
theorem option_step_step (cfg : IpSpec.Config) (p : Slice U8) (at_ finish : Usize)
    (hopByHop multicast : Bool) (known : config.Set256)
    (hk : ∀ k, cfg.knownOption6 k = bit known k)
    (lt : at_.val < finish.val) :
    walk6.option_step p at_ finish hopByHop multicast known ⦃ st => optionStepOf st =
      optionOne cfg (octets p.val) multicast hopByHop at_.val finish.val ⦄ := by
  unfold walk6.option_step
  obtain ⟨kind, hkind, kv⟩ := byte_at_spec p at_
  simp only [hkind, bind_ok]
  have kb : kind.val < 256 := by scalar_tac
  by_cases pad : kind = 0#u8
  · have : byteAt (octets p.val) at_.val = 0 := by rw [← kv, pad]; rfl
    obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    simp [pad, hi, optionOne, this, optionStepOf, iv]
  · have k0 : byteAt (octets p.val) at_.val ≠ 0 := by rw [← kv]; simpa [u_eq] using pad
    obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have iv' : i.val = at_.val + 1 := by simpa using iv
    obtain ⟨len, hlen, lv⟩ := byte_at_spec p i
    rw [iv'] at lv
    have lb : len.val < 256 := by scalar_tac
    have fb : finish.val ≤ Usize.max := by scalar_tac
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := finish) (y := at_) (by scalar_tac))
    obtain ⟨t, ht, tv⟩ := ok_of_spec (Usize.add_spec (x := 2#usize)
      (y := UScalar.cast .Usize len) (by simp; scalar_tac))
    have tv' : t.val = 2 + byteAt (octets p.val) (at_.val + 1) := by
      simp at tv; omega
    simp only [pad, ↓reduceIte, hi, hlen, hd, ht, lift, bind_ok]
    by_cases over : d < t
    · have : finish.val < at_.val + 2 + byteAt (octets p.val) (at_.val + 1) := by
        have : d.val < t.val := over
        omega
      simp [over, optionOne, k0, this, optionStepOf, optionWalkOf]
    · have fits : ¬ finish.val < at_.val + 2 + byteAt (octets p.val) (at_.val + 1) := by
        have : ¬ d.val < t.val := over
        omega
      obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize)
        (by simp; omega))
      have i1v' : i1.val = at_.val + 2 := by simpa using i1v
      obtain ⟨next, hnext, nv⟩ := ok_of_spec (Usize.add_spec (x := i1)
        (y := UScalar.cast .Usize len) (by simp; omega))
      have nv' : next.val = at_.val + 2 + byteAt (octets p.val) (at_.val + 1) := by
        simp at nv; omega
      simp only [over, ↓reduceIte, hi1, hnext, bind_ok]
      by_cases alert : (kind = 5#u8) && hopByHop
      · have k5 : byteAt (octets p.val) at_.val = 5 ∧ hopByHop = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at alert
          exact ⟨by rw [← kv, alert.1]; rfl, alert.2⟩
        simp only [alert, ↓reduceIte]
        by_cases two : len != 2#u8
        · have : byteAt (octets p.val) (at_.val + 1) ≠ 2 := by rw [← lv]; simpa [u_eq] using two
          simp [two, optionOne, k0, fits, k5, this, optionStepOf, optionWalkOf, iv']
        · have : byteAt (octets p.val) (at_.val + 1) = 2 := by rw [← lv]; simpa [u_eq] using two
          simp [two, optionOne, k0, fits, k5, this, optionStepOf, nv']
          omega
      · have k5 : ¬ (byteAt (octets p.val) at_.val = 5 ∧ hopByHop = true) := by
          rintro ⟨a, b⟩
          apply alert
          simp only [Bool.and_eq_true, decide_eq_true_eq, b, and_true]
          apply UScalar.eq_of_val_eq
          rw [kv, a]; rfl
        simp only [alert, Bool.false_eq_true, ↓reduceIte]
        by_cases jumbo : kind = 194#u8
        · have k194 : byteAt (octets p.val) at_.val = 194 := by rw [← kv, jumbo]; rfl
          simp only [jumbo, ↓reduceIte]
          have := jumbo_option_step p at_ next hopByHop multicast nv'
          obtain ⟨st, hst, sv⟩ := ok_of_spec this
          rw [hst]
          simp only [WP.spec_ok]
          rw [sv]
          simp only [optionOne, k0, fits, k5, k194, ↓reduceIte, nv']
          simp
        · have k194 : byteAt (octets p.val) at_.val ≠ 194 := by
            rw [← kv]; simpa [u_eq] using jumbo
          simp only [jumbo, ↓reduceIte]
          by_cases one : kind = 1#u8
          · have k1 : byteAt (octets p.val) at_.val = 1 := by rw [← kv, one]; rfl
            simp [one, optionOne, k0, fits, k5, k194, k1, optionStepOf, nv']
          · have k1 : byteAt (octets p.val) at_.val ≠ 1 := by rw [← kv]; simpa [u_eq] using one
            simp only [one, ↓reduceIte, set256_has_spec, bind_ok]
            by_cases has : bit known kind.val = true
            · have kk : cfg.knownOption6 (byteAt (octets p.val) at_.val) = true := by
                rw [← kv, hk]; exact has
              simp [has, optionOne, k0, fits, k5, k194, k1, kk, optionStepOf, nv']
            · have kk : cfg.knownOption6 (byteAt (octets p.val) at_.val) = false := by
                rw [← kv, hk]; simpa using has
              simp only [has, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨st, hst, sv⟩ := ok_of_spec (unrecognized_step kind at_ next multicast)
              rw [hst]
              simp only [WP.spec_ok]
              rw [sv]
              simp only [optionOne, k0, fits, k5, k194, k1, kk, ↓reduceIte,
                Bool.false_eq_true, or_false, or_self]
              rw [kv, nv']

/-- The options from `at_` to `finish` with `left` steps are `IpSpec.options`. -/
theorem options6_loop_spec (cfg : IpSpec.Config) (p : Slice U8) (multicast hopByHop : Bool)
    (known : config.Set256) (hk : ∀ k, cfg.knownOption6 k = bit known k) (finish : Usize) :
    ∀ (n : Nat) (left at_ : Usize), left.val = n →
      walk6.options6_loop p multicast hopByHop known finish left at_ ⦃ w =>
        optionWalkOf w = IpSpec.options cfg (octets p.val) multicast hopByHop n at_.val finish.val ⦄
  | n, left, at_, hn => by
    rw [walk6.options6_loop]
    by_cases go : left > 0#usize
    · have lp : 0 < left.val := go
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [go, ↓reduceIte]
      by_cases stop : finish ≤ at_
      · have : finish.val ≤ at_.val := stop
        simp [stop, IpSpec.options, this, optionWalkOf]
      · have lt : at_.val < finish.val := by
          have : ¬ finish.val ≤ at_.val := stop
          omega
        simp only [stop, ↓reduceIte]
        obtain ⟨l1, hl1, l1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize)
          (by simp; omega))
        obtain ⟨st, hst, sv⟩ := ok_of_spec
          (option_step_step cfg p at_ finish hopByHop multicast known hk lt)
        simp only [hl1, hst, bind_ok]
        rw [options_succ _ _ _ _ _ _ _ lt, ← sv]
        cases st with
        | Next next =>
          simp only [optionStepOf]
          exact options6_loop_spec cfg p multicast hopByHop known hk finish m l1 next
            (by simp at l1v; omega)
        | Done result => simp [optionStepOf]
    · have lz : left.val = 0 := by
        have : ¬ 0 < left.val := go
        omega
      subst hn
      rw [lz]
      by_cases stop : finish ≤ at_
      · have : finish.val ≤ at_.val := stop
        simp [go, stop, IpSpec.options, this, optionWalkOf]
      · have : ¬ finish.val ≤ at_.val := stop
        simp [go, stop, IpSpec.options, this, optionWalkOf]
  termination_by n => n
  decreasing_by omega

/-- RFC 8200 4.2: the options of a header are `IpSpec.options`. -/
theorem options6_spec (cfg : IpSpec.Config) (p : Slice U8) (multicast hopByHop : Bool)
    (known : config.Set256) (hk : ∀ k, cfg.knownOption6 k = bit known k)
    (fuel start finish : Usize) :
    walk6.options6 p multicast hopByHop known fuel start finish ⦃ w =>
      optionWalkOf w = IpSpec.options cfg (octets p.val) multicast hopByHop fuel.val start.val
        finish.val ⦄ :=
  options6_loop_spec cfg p multicast hopByHop known hk finish fuel.val fuel start rfl

/-! ## The headers -/

theorem validJumbo6_filter (p : List UInt8) :
    IpSpec.validJumbo6 p = (IpSpec.jumboField6 p).filter (fun l => decide (65535 < l)) := by
  unfold IpSpec.validJumbo6 IpSpec.jumboField6 FictionetSpec.Ip.v6ValidJumboField
  cases FictionetSpec.Ip.v6JumboField p with
  | none => rfl
  | some j => by_cases h : 65535 < j.2 <;> simp [Option.filter, h]

/-- `missing_jumbo` is the walk's `missingJumbo` (RFC 2675 3). -/
theorem missing_jumbo_spec (p : Slice U8) (nh : U8) (order : walk6.Order) :
    walk6.missing_jumbo p nh order = ok (missingJumbo (octets p.val) nh.val (orderFirst order)) := by
  unfold walk6.missing_jumbo missingJumbo
  cases order with
  | Later => simp [orderFirst]
  | First =>
    simp only [orderFirst, Bool.true_and]
    by_cases nz : nh != 0#u8
    · have : nh.val ≠ 0 := by simpa [u_eq] using nz
      simp [nz, this]
    · have z : nh.val = 0 := by simpa [u_eq] using nz
      simp only [nz, Bool.false_eq_true, ↓reduceIte, z, beq_self_eq_true, Bool.true_and]
      unfold walk6.jumbo_unbounded
      obtain ⟨w, hw, wv⟩ := ok_of_spec (be16_at p 4#usize (by scalar_tac))
      have base : FictionetSpec.Ip.v6PayloadLength (octets p.val) = w.val := by rw [wv]; rfl
      simp only [hw, bind_ok, base]
      by_cases wz : w != 0#u16
      · have : w.val ≠ 0 := by simpa [u_eq] using wz
        simp [wz, this]
      · have : w.val = 0 := by simpa [u_eq] using wz
        simp only [wz, Bool.false_eq_true, ↓reduceIte, this, beq_self_eq_true, Bool.true_and]
        obtain ⟨o, ho, ov⟩ := jumbo_field6_spec p
        simp only [ho, bind_ok, validJumbo6_filter, ← ov]
        cases o with
        | none => simp
        | some l =>
          by_cases small : l ≤ 65535#u32
          · have : l.val ≤ 65535 := small
            simp [small, Option.filter, this]
          · have : ¬ l.val ≤ 65535 := small
            simp [small, Option.filter]
            omega

theorem after_options_spec (result : walk6.OptionWalk) (missing : Bool) (next : walk6.WalkStep) :
    ∃ st, walk6.after_options result missing next = ok st ∧ walkStepOf st =
      match optionWalkOf result with
      | .ok => if missing then .inr (.problem 0 4 false) else walkStepOf next
      | .discard => .inr .discard
      | .problem pointer exempt => .inr (.problem 2 pointer exempt)
      | .malformed pointer => .inr (.problem 0 pointer false) := by
  cases result <;> cases missing <;>
    simp [walk6.after_options, walkStepOf, walkOf, optionWalkOf]

/-- RFC 8200 4.5 and RFC 2675 3: a Fragment header. -/
theorem fragment_step_spec (p : Slice U8) (limit position field : Usize) :
    ∃ st, walk6.fragment_step p limit position field = ok st ∧ walkStepOf st =
      if IpSpec.payloadLength6 (octets p.val) > 65535 then .inr (.problem 0 position.val false)
      else if limit.val < position.val + 8 then .inr .truncated
      else if FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0 ∧
          byteAt (octets p.val) position.val = 0 then .inr (.problem 1 position.val false)
      else .inr (.fragment position.val field.val) := by
  unfold walk6.fragment_step
  obtain ⟨n, hn, nv⟩ := payload_length6_spec p
  simp only [hn, bind_ok]
  by_cases big : n > 65535#usize
  · have : IpSpec.payloadLength6 (octets p.val) > 65535 := by
      rw [← nv]; exact big
    simp [big, this, walkStepOf, walkOf]
  · have nb : ¬ IpSpec.payloadLength6 (octets p.val) > 65535 := by
      rw [← nv]; exact big
    have lb : limit.val ≤ Usize.max := by scalar_tac
    simp only [big, ↓reduceIte, bind_ok, nb]
    by_cases past : position > limit
    · have : limit.val < position.val + 8 := by
        have : limit.val < position.val := past
        omega
      simp [past, this, walkStepOf, walkOf]
    obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (Usize.sub_spec (x := limit) (y := position)
      (by have : ¬ limit.val < position.val := past; omega))
    simp only [past, ↓reduceIte, hi1, bind_ok]
    by_cases short : i1 < 8#usize
    · have : limit.val < position.val + 8 := by
        have : i1.val < 8 := short
        omega
      simp [short, this, walkStepOf, walkOf]
    · have ns : ¬ limit.val < position.val + 8 := by
        have : ¬ i1.val < 8 := short
        have : ¬ limit.val < position.val := past
        omega
      obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 2#usize)
        (by simp; omega))
      have i2v' : i2.val = position.val + 2 := by simpa using i2v
      obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (be16_at p i2 (by omega))
      obtain ⟨i4, hi4, i4v⟩ := UScalar.div_spec i3 (y := 8#u16) (by decide)
      obtain ⟨i5, hi5, i5v⟩ := byte_at_spec p position
      simp only [short, ↓reduceIte, ns, hi2, hi3, hi4, hi5, bind_ok]
      rw [i2v'] at i3v
      have q : i4.val = FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 := by
        rw [i4v, i3v]; rfl
      by_cases both : (i4 = 0#u16) && (i5 = 0#u8)
      · have : FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0 ∧
            byteAt (octets p.val) position.val = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at both
          rw [← q, ← i5v, both.1, both.2]; exact ⟨rfl, rfl⟩
        simp [both, this, walkStepOf, walkOf]
      · have : ¬ (FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0 ∧
            byteAt (octets p.val) position.val = 0) := by
          rintro ⟨a, b⟩
          apply both
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UScalar.eq_of_val_eq (by rw [q, a]; rfl),
            UScalar.eq_of_val_eq (by rw [i5v, b]; rfl)⟩
        rw [ite_eq_right both]
        refine ⟨_, rfl, ?_⟩
        rw [ite_eq_right this]
        rfl

/-- The configuration view's options are the engine's set. -/
theorem known_conf (c : config.Config) (Q S F H : Usize) :
    ∀ k, (conf c Q S F H).knownOption6 k = bit c.known_option6 k := fun _ => rfl

/-- `byte_after` is `byteAt p (at + k)`, without forming the sum. -/
theorem byte_after_spec (p : Slice U8) (at_ k : Usize) :
    ∃ b, walk6.byte_after p at_ k = ok b ∧ b.val = byteAt (octets p.val) (at_.val + k.val) := by
  unfold walk6.byte_after
  by_cases h1 : at_ < Slice.len p
  · have h1' : at_.val < p.val.length := h1
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len p) (y := at_)
      (by simp; omega))
    have dv' : d.val = p.val.length - at_.val := by simp at dv; exact dv.1
    simp only [h1, ↓reduceIte, hd, bind_ok]
    by_cases h2 : k < d
    · have h2' : k.val < d.val := h2
      have hb : p.val.length ≤ Usize.max := by scalar_tac
      obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := k) (by omega))
      have i3v' : i3.val = at_.val + k.val := by simpa using i3v
      have inside : i3.val < p.val.length := by omega
      obtain ⟨b, hb', bv⟩ := ok_of_spec (Slice.index_usize_spec p i3 inside)
      refine ⟨b, by simp [h2, hi3, hb'], ?_⟩
      rw [← i3v']
      have hget : (octets p.val)[i3.val]? = some (octet b) := by
        simp [octets, List.getElem?_map, List.getElem?_eq_getElem inside, bv]
      simp [byteAt, hget, octet_toNat]
    · have h2' : ¬ k.val < d.val := h2
      refine ⟨0#u8, by simp [h2], ?_⟩
      have : (octets p.val).length ≤ at_.val + k.val := by rw [octets_length]; omega
      simp [byteAt, List.getElem?_eq_none this]
  · have h1' : ¬ at_.val < p.val.length := h1
    refine ⟨0#u8, by simp [h1], ?_⟩
    have : (octets p.val).length ≤ at_.val + k.val := by rw [octets_length]; omega
    simp [byteAt, List.getElem?_eq_none this]

/-- RFC 8200 4.2-4.4 and RFC 2675 3: a Hop-by-Hop, Destination Options or
Routing header. -/
theorem extension_step_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8)
    (limit : Usize) (multicast : Bool) (nh : U8) (position field : Usize) (order : walk6.Order)
    (kind : nh.val = 0 ∨ nh.val = 60 ∨ nh.val = 43)
    (place : nh.val = 0 → order = .First) :
    ∃ st, walk6.Config.extension_step c p limit multicast nh position order = ok st ∧
      walkStepOf st = walkOne (conf c Q S F H) (octets p.val) limit.val multicast nh.val
        position.val field.val (orderFirst order) := by
  have n59 : nh.val ≠ 59 := by omega
  have n44 : nh.val ≠ 44 := by omega
  have later : ¬ (nh.val = 0 ∧ orderFirst order = false) := by
    rintro ⟨a, b⟩
    rw [place a] at b
    simp [orderFirst] at b
  unfold walk6.Config.extension_step
  obtain ⟨i1, hi1, i1v⟩ := byte_after_spec p position 1#usize
  have i1v' : i1.val = byteAt (octets p.val) (position.val + 1) := by simpa using i1v
  have b1 : i1.val < 256 := by scalar_tac
  obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize)
    (y := UScalar.cast .Usize i1) (by simp; scalar_tac))
  obtain ⟨length, hlength, lv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i3)
    (by simp at i3v; scalar_tac))
  have lv' : length.val = 8 + 8 * byteAt (octets p.val) (position.val + 1) := by
    simp at i3v lv; omega
  have pb : p.val.length ≤ Usize.max := by scalar_tac
  have limb : limit.val ≤ Usize.max := by scalar_tac
  simp only [hi1, lift, bind_ok, hi3, hlength, missing_jumbo_spec]
  unfold walkOne
  rw [ite_eq_right n59, ite_eq_right later, ite_eq_right n44, ite_eq_left kind]
  have hb : decide (nh = 0#u8) = (nh.val == 0) := by
    by_cases h : nh.val = 0
    · simp [h, u_eq]
    · simp [h, u_eq]
  obtain ⟨i4, hi4, i4v⟩ := byte_at_spec p position
  -- What follows the length check, from either bound.
  have rest : ∀ (bound : Usize) (missing : Bool), position.val ≤ bound.val →
      length.val ≤ bound.val - position.val →
      ∃ st, (do
          let i4 ← wire.byte_at p position
          let i5 ← position + length
          if nh = 43#u8 then do
            let i6 ← position + 3#usize
            let i7 ← wire.byte_at p i6
            if i7 = 0#u8 then ok (walk6.WalkStep.Next i4 i5 position)
            else do
              let i8 ← position + 2#usize
              ok (walk6.WalkStep.Done (walk6.Walk.Problem 0#u8 i8 false))
          else do
            let i6 ← length - 2#usize
            let i7 ← position + 2#usize
            let result ← walk6.options6 p multicast (decide (nh = 0#u8)) c.known_option6 i6 i7 i5
            walk6.after_options result missing (walk6.WalkStep.Next i4 i5 position)) = ok st ∧
        walkStepOf st =
          if nh.val = 43 then
            if byteAt (octets p.val) (position.val + 3) = 0 then
              .inl (byteAt (octets p.val) position.val,
                position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)), position.val)
            else .inr (.problem 0 (position.val + 2) false)
          else
            match IpSpec.options (conf c Q S F H) (octets p.val) multicast (nh.val == 0)
                (8 + 8 * byteAt (octets p.val) (position.val + 1) - 2) (position.val + 2)
                (position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1))) with
            | .ok => if missing = true then .inr (.problem 0 4 false) else
                .inl (byteAt (octets p.val) position.val,
                  position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)), position.val)
            | .discard => .inr .discard
            | .problem pointer exempt => .inr (.problem 2 pointer exempt)
            | .malformed pointer => .inr (.problem 0 pointer false) := by
    intro bound missing hp hl
    have bb : bound.val ≤ Usize.max := by scalar_tac
    obtain ⟨i5, hi5, i5v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := length)
      (by omega))
    have i5v' : i5.val = position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
      rw [i5v, lv']
    simp only [hi4, hi5, bind_ok]
    by_cases routing : nh = 43#u8
    · have r : nh.val = 43 := by rw [routing]; rfl
      rw [ite_eq_left routing, ite_eq_left r]
      obtain ⟨i6, hi6, i6v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 3#usize)
        (by simp; omega))
      have i6v' : i6.val = position.val + 3 := by simpa using i6v
      obtain ⟨i7, hi7, i7v⟩ := byte_at_spec p i6
      rw [i6v'] at i7v
      simp only [hi6, hi7, bind_ok]
      by_cases zero : i7 = 0#u8
      · have : byteAt (octets p.val) (position.val + 3) = 0 := by rw [← i7v, zero]; rfl
        rw [ite_eq_left zero, ite_eq_left this]
        exact ⟨_, rfl, by simp [walkStepOf, i4v, i5v']⟩
      · have : byteAt (octets p.val) (position.val + 3) ≠ 0 := by
          rw [← i7v]; simpa [u_eq] using zero
        rw [ite_eq_right zero, ite_eq_right this]
        obtain ⟨j, hj, jv⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 2#usize)
          (by simp; omega))
        simp only [hj, bind_ok]
        exact ⟨_, rfl, by simp [walkStepOf, walkOf, jv]⟩
    · have r : nh.val ≠ 43 := by intro h; apply routing; exact UScalar.eq_of_val_eq h
      rw [ite_eq_right routing, ite_eq_right r]
      obtain ⟨i6, hi6, i6v⟩ := ok_of_spec (Usize.sub_spec (x := length) (y := 2#usize)
        (by simp; omega))
      obtain ⟨i7, hi7, i7v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 2#usize)
        (by simp; omega))
      have fuel : i6.val = 8 + 8 * byteAt (octets p.val) (position.val + 1) - 2 := by
        simp at i6v; omega
      have start : i7.val = position.val + 2 := by simpa using i7v
      obtain ⟨result, hr, rv⟩ := ok_of_spec (options6_spec (conf c Q S F H) p multicast
        (decide (nh = 0#u8)) c.known_option6 (known_conf c Q S F H) i6 i7 i5)
      rw [fuel, start, hb, i5v'] at rv
      obtain ⟨st, hst, sv⟩ := after_options_spec result missing (.Next i4 i5 position)
      simp only [hi6, hi7, hr, hst, bind_ok]
      refine ⟨st, rfl, ?_⟩
      rw [sv, rv]
      cases missing <;> simp [walkStepOf, i4v, i5v']
  cases hm : missingJumbo (octets p.val) nh.val (orderFirst order)
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases past : position > limit
    · have over' : limit.val < position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : limit.val < position.val := past
        omega
      rw [ite_eq_left past, ite_eq_left over']
      exact ⟨_, rfl, rfl⟩
    have past' : position.val ≤ limit.val := by have : ¬ limit.val < position.val := past; omega
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := limit) (y := position) past')
    rw [ite_eq_right past]
    simp only [hd, bind_ok]
    by_cases over : d < length
    · have over' : limit.val < position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : d.val < length.val := over
        omega
      rw [ite_eq_left over, ite_eq_left over']
      exact ⟨_, rfl, rfl⟩
    · have over' : ¬ limit.val <
          position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : ¬ d.val < length.val := over
        omega
      rw [ite_eq_right over, ite_eq_right over']
      exact rest limit false past' (by have : ¬ d.val < length.val := over; omega)
  · simp only [eq_self_iff_true, ite_true, ↓reduceIte, bind_ok]
    by_cases past : position > Slice.len p
    · have over' : (octets p.val).length <
          position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : p.val.length < position.val := past
        rw [octets_length]; omega
      rw [ite_eq_left past, ite_eq_left over']
      exact ⟨_, rfl, rfl⟩
    have past' : position.val ≤ (Slice.len p).val := by
      have : ¬ p.val.length < position.val := past
      simp; omega
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len p) (y := position) past')
    rw [ite_eq_right past]
    simp only [hd, bind_ok]
    by_cases over : d < length
    · have over' : (octets p.val).length <
          position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : d.val < length.val := over
        simp at dv; rw [octets_length]; omega
      rw [ite_eq_left over, ite_eq_left over']
      exact ⟨_, rfl, rfl⟩
    · have over' : ¬ (octets p.val).length <
          position.val + (8 + 8 * byteAt (octets p.val) (position.val + 1)) := by
        have : ¬ d.val < length.val := over
        simp at dv; rw [octets_length]; omega
      rw [ite_eq_right over, ite_eq_right over']
      exact rest (Slice.len p) true past' (by have : ¬ d.val < length.val := over; omega)

/-- RFC 8200 4: one header of the walk is `walkOne`. -/
theorem walk_step_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8)
    (limit : Usize) (multicast : Bool) (nh : U8) (position field : Usize) (order : walk6.Order) :
    ∃ st, walk6.Config.walk_step c p limit multicast nh position field order = ok st ∧
      walkStepOf st = walkOne (conf c Q S F H) (octets p.val) limit.val multicast nh.val
        position.val field.val (orderFirst order) := by
  unfold walk6.Config.walk_step
  by_cases n59 : nh = 59#u8
  · have v59 : nh.val = 59 := by rw [n59]; rfl
    simp [n59, walkOne, v59, walkStepOf, walkOf]
  · have v59 : nh.val ≠ 59 := fun h => n59 (UScalar.eq_of_val_eq h)
    rw [ite_eq_right n59]
    by_cases n0 : nh = 0#u8
    · have v0 : nh.val = 0 := by rw [n0]; rfl
      rw [ite_eq_left n0]
      cases order with
      | Later => simp [walkOne, v0, orderFirst, walkStepOf, walkOf]
      | First =>
        obtain ⟨st, hst, sv⟩ := extension_step_spec c Q S F H p limit multicast nh position field
          .First (by omega) (fun _ => rfl)
        subst n0
        simp only [show ¬ ((0#u8 : U8) = 44#u8) by decide, ↓reduceIte,
          show ((decide ((0#u8 : U8) = 0#u8) || decide ((0#u8 : U8) = 60#u8)) ||
            decide ((0#u8 : U8) = 43#u8)) = true by decide]
        exact ⟨st, hst, sv⟩
    · have v0 : nh.val ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq h)
      have first : ¬ (nh.val = 0 ∧ orderFirst order = false) := fun h => v0 h.1
      rw [ite_eq_right n0]
      by_cases n44 : nh = 44#u8
      · have v44 : nh.val = 44 := by rw [n44]; rfl
        rw [ite_eq_left n44]
        obtain ⟨st, hst, sv⟩ := fragment_step_spec p limit position field
        refine ⟨st, hst, ?_⟩
        rw [sv]
        simp only [walkOne, v59, first, v44, ↓reduceIte]
        rfl
      · have v44 : nh.val ≠ 44 := fun h => n44 (UScalar.eq_of_val_eq h)
        rw [ite_eq_right n44]
        by_cases ext : nh.val = 60 ∨ nh.val = 43
        · have cond : ((decide (nh = 0#u8) || decide (nh = 60#u8)) || decide (nh = 43#u8)) =
              true := by
            rcases ext with h | h
            · have : nh = 60#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
              simp [this]
            · have : nh = 43#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
              simp [this]
          rw [ite_eq_left cond]
          exact extension_step_spec c Q S F H p limit multicast nh position field order
            (by omega) (fun h => absurd h v0)
        · have v60 : nh.val ≠ 60 := fun h => ext (.inl h)
          have v43 : nh.val ≠ 43 := fun h => ext (.inr h)
          have cond : ((decide (nh = 0#u8) || decide (nh = 60#u8)) || decide (nh = 43#u8)) =
              false := by
            have a : nh ≠ 60#u8 := fun h => v60 (by rw [h]; rfl)
            have b : nh ≠ 43#u8 := fun h => v43 (by rw [h]; rfl)
            simp [n0, a, b]
          rw [ite_eq_right (by rw [cond]; decide)]
          simp only [set256_has_spec, bind_ok]
          have ext' : ¬ (nh.val = 0 ∨ nh.val = 60 ∨ nh.val = 43) := by omega
          have up : ((((decide (nh = 50#u8) || decide (nh = 51#u8)) || decide (nh = 58#u8)) ||
              bit c.upper6 nh.val) = true) ↔
              (nh.val = 50 ∨ nh.val = 51 ∨ nh.val = 58 ∨
                (conf c Q S F H).upper6 nh.val = true) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
            show _ ↔ _ ∨ _ ∨ _ ∨ bit c.upper6 nh.val = true
            simp only [or_assoc]
            rfl
          by_cases hup : nh.val = 50 ∨ nh.val = 51 ∨ nh.val = 58 ∨
              (conf c Q S F H).upper6 nh.val = true
          · rw [ite_eq_left (up.mpr hup)]
            refine ⟨_, rfl, ?_⟩
            simp only [walkOne, v59, first, v44, ext', hup, ↓reduceIte]
            rfl
          · rw [ite_eq_right (fun h => hup (up.mp h))]
            refine ⟨_, rfl, ?_⟩
            simp only [walkOne, v59, first, v44, ext', hup, ↓reduceIte]
            rfl

/-- The walk's loop is `IpSpec.walk` with one step more than it has left: a
header, then `left` more. -/
theorem walk6_loop_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8) (limit : Usize)
    (multicast : Bool) :
    ∀ (n : Nat) (left : Usize) (header : U8) (at_ named : Usize) (place : walk6.Order),
      left.val = n →
      ∃ w, walk6.Config.walk6_loop place c p limit multicast left header at_ named = ok w ∧
        walkOf w = IpSpec.walk (conf c Q S F H) (octets p.val) limit.val multicast (n + 1)
          header.val at_.val named.val (orderFirst place)
  | n, left, header, at_, named, place, hn => by
    rw [walk6.Config.walk6_loop]
    obtain ⟨st, hst, sv⟩ := walk_step_spec c Q S F H p limit multicast header at_ named place
    simp only [hst, bind_ok]
    rw [walk_succ, ← sv]
    cases st with
    | Next nh' position' field' =>
      by_cases z : left = 0#usize
      · have nz : n = 0 := by rw [← hn, z]; rfl
        subst nz
        exact ⟨.Discard, by simp [z], by simp [walkStepOf, walkCont, IpSpec.walk, walkOf]⟩
      · have lp : 0 < left.val := by
          have : left.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨l1, hl1, l1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize)
          (by simp; omega))
        obtain ⟨w, hw, wv⟩ := walk6_loop_spec c Q S F H p limit multicast m l1 nh'
          position' field' .Later (by simp at l1v; omega)
        refine ⟨w, by simp [z, hl1, hw], ?_⟩
        simpa [walkStepOf, walkCont, orderFirst] using wv
    | Done result => exact ⟨result, rfl, by simp [walkStepOf, walkCont]⟩
  termination_by n => n
  decreasing_by omega

theorem byteAt_slice_zero (p : List UInt8) (off len : Nat) (hlen : 0 < len) :
    byteAt (FictionetSpec.Ip.slice p off len) 0 = byteAt p off := by
  unfold byteAt FictionetSpec.Ip.slice
  rw [List.getElem?_take, ite_eq_left hlen, List.getElem?_drop]
  simp

/-- RFC 8200 4: the walk of a packet of `limit` octets from Next Header `nh`
at `position`, named by the octet at `field`, is `IpSpec.walkFrom`. -/
theorem walk6_spec (c : config.Config) (Q S F H : Usize) (p : Slice U8)
    (limit : Usize) (nh : U8) (position field : Usize) (order : walk6.Order) :
    ∃ w, walk6.Config.walk6 c p limit nh position field order = ok w ∧
      walkOf w = IpSpec.walkFrom (conf c Q S F H) (octets p.val) limit.val nh.val position.val
        field.val (orderFirst order) := by
  unfold walk6.Config.walk6
  obtain ⟨d, hd, dv⟩ := byte_at_spec p 24#usize
  simp only [hd, bind_ok]
  obtain ⟨w, hw, wv⟩ := walk6_loop_spec c Q S F H p limit (decide (d = 255#u8))
    limit.val limit nh position field order rfl
  refine ⟨w, hw, ?_⟩
  rw [wv]
  unfold IpSpec.walkFrom
  have mc : decide (d = 255#u8) = IpSpec.multicast6 (IpSpec.destination6 (octets p.val)) := by
    unfold IpSpec.multicast6 IpSpec.destination6
    have dv' : d.val = byteAt (octets p.val) 24 := by simpa using dv
    rw [byteAt_slice_zero _ _ _ (by decide), ← dv']
    by_cases h : d.val = 255
    · simp [u_eq, h]
    · simp [u_eq, h]
  rw [mc]

end IpRust

#print axioms IpRust.be16_at
#print axioms IpRust.be32_at
#print axioms IpRust.options_succ
#print axioms IpRust.walk_succ
#print axioms IpRust.walkOne_next
#print axioms IpRust.unrecognized_step
#print axioms IpRust.jumbo_option_step
#print axioms IpRust.option_step_step
#print axioms IpRust.options6_loop_spec
#print axioms IpRust.options6_spec
#print axioms IpRust.missing_jumbo_spec
#print axioms IpRust.fragment_step_spec
#print axioms IpRust.byte_after_spec
#print axioms IpRust.extension_step_spec
#print axioms IpRust.walk_step_spec
#print axioms IpRust.walk6_loop_spec
#print axioms IpRust.walk6_spec
