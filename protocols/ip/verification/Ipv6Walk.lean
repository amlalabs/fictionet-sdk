import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv6OptionLimits

/-! # The IPv6 packet over a slice against RFC 8200 sections 3 and 4

`ipv6::decode` reads a packet where it lies: the fixed header, the payload
length (a jumbogram's from its Jumbo Payload option, RFC 2675), and the walk
over its extension headers to the upper-layer header. Each step of the walk
is the step of `rfc/ip`'s `ipv6Walk` (`walkChain`, `walkOptions`) for the
configuration `ipv6::decode` is written for: no option recognized beyond
Pad1, PadN, Router Alert and Jumbo Payload, every upper-layer protocol handed
to the caller, and no upper-layer header length but the ones the spec
measures itself.

The walks over lists in the spec are walks over positions in the Rust: a list
the spec walks is the octets of the packet between two positions (`seg`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Ipv6Walk

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Octets between two positions -/

/-- The octets of `b` from `a` up to `e`. -/
def seg (b : Bytes) (a e : Nat) : Bytes := (b.take e).drop a

theorem seg_length (b : Bytes) (a e : Nat) (h : e ≤ b.length) : (seg b a e).length = e - a := by
  simp [seg]; omega

theorem byteAt_seg (b : Bytes) (a e k : Nat) (h : e ≤ b.length) :
    byteAt (seg b a e) k = if a + k < e then byteAt b (a + k) else 0 := by
  unfold seg byteAt
  split
  · rename_i hk
    rw [List.getElem?_drop, List.getElem?_take]
    simp [hk]
  · rename_i hk
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem seg_drop (b : Bytes) (a e n : Nat) : (seg b a e).drop n = seg b (a + n) e := by
  simp [seg, List.drop_drop, Nat.add_comm]

theorem seg_take (b : Bytes) (a e n : Nat) (h : a + n ≤ e) : (seg b a e).take n = seg b a (a + n) := by
  unfold seg
  rw [List.take_drop, List.take_take, Nat.min_eq_left (by omega)]

theorem seg_nil (b : Bytes) (a e : Nat) (h : e ≤ a) : seg b a e = [] := by
  unfold seg; apply List.drop_eq_nil_of_le; simp; omega

theorem seg_cons (b : Bytes) (a e : Nat) (he : e ≤ b.length) (h : a < e) :
    seg b a e = b[a]'(by omega) :: seg b (a + 1) e := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem byteAt_get (b : Bytes) (a : Nat) (h : a < b.length) : (b[a]'h).toNat = byteAt b a := by
  simp [byteAt, List.getElem?_eq_getElem h]

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem bits_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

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

theorem u8_eq_iff (x y : U8) : x = y ↔ x.val = y.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem lit (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

/-- `if c then a else b` is `a` when `c` holds. -/
theorem ite_yes {α : Type} {c : Prop} {_ : Decidable c} (a b : α) (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

/-- `if c then a else b` is `b` when `c` fails. -/
theorem ite_no {α : Type} {c : Prop} {_ : Decidable c} (a b : α) (h : ¬ c) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

/-- The `Usize` value survives the cast to `U64`. -/
theorem cast_usize_u64 (k : Usize) : (UScalar.cast .U64 k).val = k.val := by
  have hk := k.hBounds
  have hn : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have h2 : k.val < 2 ^ 64 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hn)
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt h2

/-- An octet of the packet, as the spec reads it. -/
theorem idx_spec (p : Slice U8) (i : Usize) (h : i.val < p.length) :
    p.index_usize i ⦃ x => x.val = byteAt (wire p.val) i.val ⦄ := by
  apply WP.spec_mono (Slice.index_usize_spec p i h)
  intro x hx
  rw [hx, byteAt_w _ _ (by simpa [Slice.length] using h), getElem!_pos p.val i.val (by simpa [Slice.length] using h)]

/-- `octet`: the octet, zero past the end. -/
theorem octet_spec (p : Slice U8) (i : Usize) :
    ipv6.octet p i ⦃ x => x.val = byteAt (wire p.val) i.val ⦄ := by
  unfold ipv6.octet
  dsimp only
  split
  · exact idx_spec p i (by scalar_tac)
  · rename_i h
    rw [WP.spec_ok]
    have : p.val.length ≤ i.val := by have := h; simp [Slice.len, Slice.length] at this; scalar_tac
    simp [byteAt, List.getElem?_eq_none (by simpa using this)]

theorem be32_spec (p : Slice U8) (i : Usize) (h : i.val + 3 < 2 ^ UScalarTy.Usize.numBits) :
    ipv6.be32 p i ⦃ v => v.val = be32 (wire p.val) i.val ⦄ := by
  unfold ipv6.be32
  step with octet_spec as ⟨x0, h0⟩
  step as ⟨c0, hc0⟩
  step as ⟨s0, hs0, _⟩
  step as ⟨j1, hj1⟩
  step with octet_spec as ⟨x1, h1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨o1, ho1⟩
  step as ⟨j2, hj2⟩
  step with octet_spec as ⟨x2, h2⟩
  step as ⟨c2, hc2⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨o2, ho2⟩
  step as ⟨j3, hj3⟩
  step with octet_spec as ⟨x3, h3⟩
  step as ⟨c3, hc3⟩
  simp only [UScalar.val_or]
  rw [hj1] at h1; rw [hj2] at h2; rw [hj3] at h3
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
    ← h0, ← h1, ← h2, ← h3]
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

theorem be16_spec (p : Slice U8) (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ipv6.be16 p i ⦃ v => v.val = be16 (wire p.val) i.val ⦄ := by
  unfold ipv6.be16
  step with octet_spec as ⟨x, hx⟩
  step as ⟨c, hc⟩
  step as ⟨s, hs, _⟩
  step as ⟨j, hj⟩
  step with octet_spec as ⟨y, hy⟩
  step as ⟨d, hd⟩
  simp only [UScalar.val_or]
  rw [hj] at hy
  have bx := bits_lt x
  have by' := bits_lt y
  rw [hs, hc, hd, U8.cast_U16_val_eq, U8.cast_U16_val_eq, be16_eq, ← hx, ← hy, Nat.shiftLeft_eq]
  have u : U16.size = 65536 := by simp [U16.size, U16.numBits]
  rw [u, Nat.mod_eq_of_lt (by omega)]
  exact lor_eq_add _ _ 8 (by simp) (by omega)

/-! ## The configuration and the errors -/

/-- The node `ipv6::decode` is written for: it recognizes no option beyond
the ones the spec reads itself (Pad1, PadN, Router Alert, Jumbo Payload),
hands every upper-layer protocol to its caller, and measures no upper-layer
header beyond the ones the spec measures. -/
def C : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- The translated recognition `inst` is the node `cfg`'s (`rfc/ip`'s
`Ipv6Config`): the same option types and upper-layer protocols, and its
header lengths capped at 2^64 - 1 (a length that large never fits a
packet, whose payload is at most 2^32 - 1 octets). Every `cfg` has such an
`inst`. -/
def Represents {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config) : Prop :=
  (∀ t : U8, inst.option t = ok (cfg.recognizesOption t.val)) ∧
  (∀ n : U8, inst.upper n = ok (cfg.recognizesUpper n.val)) ∧
  (∀ n : U8, ∃ v : U64, inst.upper_length n = ok v ∧ v.val = min (cfg.upperHeaderLen n.val) (2 ^ 64 - 1))

/-- The receiver `ipv6::Receiver` is the node `C`. -/
theorem receiver_represents : Represents ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes C :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨0#u64, rfl, by simp [C]⟩⟩

/-- The receiver recognizes every upper-layer protocol. -/
theorem receiver_upper : ∀ n, C.recognizesUpper n = true := fun _ => rfl

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

-- The node's limit on options other than padding in a header (`R::options_max`,
-- Linux's `max_hbh_opts_number` and `max_dst_opts_number`).
variable {most : Bool → Usize} (hmost : ∀ b, inst.options_max b = ok (most b))

/-- The spec's error for a Rust error, the pointers as numbers: `none` for a
refusal under a limit of the node (`OptionLimit`), which is no rule of the
RFC. -/
def spec6 : ipv6.Error → Option Ipv6Error
  | .Truncated => some .truncated
  | .BadVersion => some .badVersion
  | .ExtOverrun q => some (.extOverrun q.val)
  | .OptionOverrun q => some (.optionOverrun q.val)
  | .OptionLimit _ => none
  | .OptionUnrecognized q a => some (.optionUnrecognized q.val a.val)
  | .HopByHopMisplaced q => some (.hopByHopMisplaced q.val)
  | .RoutingUnrecognized q => some (.routingUnrecognized q.val)
  | .FragmentMisaligned => some .fragmentMisaligned
  | .FragmentTooLong q => some (.fragmentTooLong q.val)
  | .FirstFragmentIncomplete => some .firstFragmentIncomplete
  | .IpsecMalformed q => some (.ipsecMalformed q.val)
  | .JumboMalformed q => some (.jumboMalformed q.val)

/-- The options walk's answer for a Rust refusal of an options area. -/
def errOut : ipv6.Error → OptOut
  | .Truncated => .rfc .truncated
  | .BadVersion => .rfc .badVersion
  | .ExtOverrun q => .rfc (.extOverrun q.val)
  | .OptionOverrun q => .rfc (.optionOverrun q.val)
  | .OptionLimit q => .limit q.val
  | .OptionUnrecognized q a => .rfc (.optionUnrecognized q.val a.val)
  | .HopByHopMisplaced q => .rfc (.hopByHopMisplaced q.val)
  | .RoutingUnrecognized q => .rfc (.routingUnrecognized q.val)
  | .FragmentMisaligned => .rfc .fragmentMisaligned
  | .FragmentTooLong q => .rfc (.fragmentTooLong q.val)
  | .FirstFragmentIncomplete => .rfc .firstFragmentIncomplete
  | .IpsecMalformed q => .rfc (.ipsecMalformed q.val)
  | .JumboMalformed q => .rfc (.jumboMalformed q.val)

/-- The options check's answer is the walk under the node's limits. -/
def OptRel (r : core.result.Result Unit ipv6.Error) (w : OptOut) : Prop :=
  match r with
  | .Ok _ => w = .pass
  | .Err e => w = errOut e

/-- What a refusal says about the packet `b`, for a node with the limits
`most`: under a limit, `Ipv6OptionLimited`; else the rule of RFC 8200 it
names (`Ipv6HasError`). -/
def Refusal6 (cfg : Ipv6Config) (most : Bool → Nat) (b : Bytes) : ipv6.Error → Prop
  | .Truncated => Ipv6HasError cfg b .truncated
  | .BadVersion => Ipv6HasError cfg b .badVersion
  | .ExtOverrun q => Ipv6HasError cfg b (.extOverrun q.val)
  | .OptionOverrun q => Ipv6HasError cfg b (.optionOverrun q.val)
  | .OptionLimit q => Ipv6OptionLimited cfg most b q.val
  | .OptionUnrecognized q a => Ipv6HasError cfg b (.optionUnrecognized q.val a.val)
  | .HopByHopMisplaced q => Ipv6HasError cfg b (.hopByHopMisplaced q.val)
  | .RoutingUnrecognized q => Ipv6HasError cfg b (.routingUnrecognized q.val)
  | .FragmentMisaligned => Ipv6HasError cfg b .fragmentMisaligned
  | .FragmentTooLong q => Ipv6HasError cfg b (.fragmentTooLong q.val)
  | .FirstFragmentIncomplete => Ipv6HasError cfg b .firstFragmentIncomplete
  | .IpsecMalformed q => Ipv6HasError cfg b (.ipsecMalformed q.val)
  | .JumboMalformed q => Ipv6HasError cfg b (.jumboMalformed q.val)

theorem errOut_rfc {e : ipv6.Error} {x : Ipv6Error} (h : errOut e = .rfc x) : spec6 e = some x := by
  cases e <;> simp_all [errOut, spec6]

theorem errOut_limit {e : ipv6.Error} {q : Nat} (h : errOut e = .limit q) :
    ∃ q' : Usize, e = .OptionLimit q' ∧ q'.val = q := by
  cases e <;> simp_all [errOut]

theorem refusal6_of {cfg : Ipv6Config} {most : Bool → Nat} {b : Bytes} {e : ipv6.Error} {x : Ipv6Error}
    (h : spec6 e = some x) (H : Ipv6HasError cfg b x) : Refusal6 cfg most b e := by
  cases e <;> simp only [spec6, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact H

/-! ## The options of an options header -/

theorem usize_max (p : Slice U8) : p.length < 2 ^ UScalarTy.Usize.numBits := by
  have := p.property; simp [Slice.length] at *; scalar_tac

/-- A slice is shorter than 2^64 octets. -/
theorem len_lt_u64 (p : Slice U8) : p.length < 2 ^ 64 := by
  have hn : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact lt_of_lt_of_le (usize_max p) (Nat.pow_le_pow_right (by norm_num) hn)

/-! ## The Rust constants -/

theorem k_ah : ipv6.AH = 51#u8 := by unfold ipv6.AH; rfl
theorem k_esp : ipv6.ESP = 50#u8 := by unfold ipv6.ESP; rfl
theorem k_hbh : ipv6.HOP_BY_HOP = 0#u8 := by unfold ipv6.HOP_BY_HOP; rfl
theorem k_nonext : ipv6.NO_NEXT = 59#u8 := by unfold ipv6.NO_NEXT; rfl
theorem k_padn : ipv6.PAD_N = 1#u8 := by unfold ipv6.PAD_N; rfl
theorem k_routing : ipv6.ROUTING = 43#u8 := by unfold ipv6.ROUTING; rfl
theorem k_dest : ipv6.DESTINATION = 60#u8 := by unfold ipv6.DESTINATION; rfl
theorem k_header : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
theorem k_pmax : ipv6.PAYLOAD_MAX = 65535#usize := by unfold ipv6.PAYLOAD_MAX; rfl
theorem k_ra : ipv6.ROUTER_ALERT = 5#u8 := by unfold ipv6.ROUTER_ALERT; rfl
theorem k_frag : ipv6.FRAGMENT = 44#u8 := by unfold ipv6.FRAGMENT; rfl
theorem k_jumbo : ipv6.JUMBO = 194#u8 := by unfold ipv6.JUMBO; rfl

theorem be32_seg (b : Bytes) (a e : Nat) (he : e ≤ b.length) (h4 : a + 4 ≤ e) :
    be32 (seg b a e) 0 = be32 b a := by
  rw [be32_eq, be32_eq, byteAt_seg _ _ _ _ he, byteAt_seg _ _ _ _ he, byteAt_seg _ _ _ _ he,
    byteAt_seg _ _ _ _ he]
  simp [show a < e by omega, show a + 1 < e by omega, show a + 2 < e by omega, show a + 3 < e by omega]

include hrep in
/-- One option, other than Pad1, of `data` octets of data at `at'`: the check
stops where `walkOptions` stops. -/
theorem option_spec (p : Slice U8) (at' data base : Usize) (hbh : Bool)
    (hd : at'.val + 2 + data.val ≤ p.length) :
    ipv6.option inst p at' data hbh base ⦃ r => match r with
      | .Ok _ => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = none
      | .Err e => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = spec6 e ∧ spec6 e ≠ none ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.option
  step with idx_spec p at' (by omega) as ⟨kind, hk⟩
  rw [← hk]
  have kl := bits_lt kind
  rw [k_padn, k_ra, k_jumbo]
  unfold optStop
  split
  · rename_i e1
    have : kind.val = 1 := by rw [e1]; rfl
    simp [this]
  rename_i n1
  have n1' : kind.val ≠ 1 := fun e => n1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [n1', ↓reduceIte]
  split
  · rename_i e5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e5
    obtain ⟨e5, hh⟩ := e5
    have k5 : kind.val = 5 := by rw [e5]; rfl
    simp only [k5, hh, and_self, ↓reduceIte]
    split
    · rename_i hne
      have : data.val ≠ 2 := fun e => (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      simp [spec6, this, hi]
    · rename_i heq
      have : data.val = 2 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq); rw [this]; rfl
      simp [this]
  rename_i n5
  have n5' : ¬ (kind.val = 5 ∧ hbh = true) := by
    rintro ⟨e, h⟩; apply n5; simp [h]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n5', ↓reduceIte]
  split
  · rename_i e194
    have k194 : kind.val = 194 := by rw [e194]; rfl
    simp only [k194, ↓reduceIte]
    unfold ipv6.jumbo_option
    cases hbh with
    | false => simp [spec6]
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true]
      split
      · rename_i hne
        have : data.val ≠ 4 := fun e => (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        step as ⟨i, hi⟩
        simp [spec6, this, hi]
      rename_i heq
      have d4 : data.val = 4 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq); rw [this]; rfl
      simp only [d4, ne_eq, not_true_eq_false, ↓reduceIte]
      split
      · rename_i hbne
        have : base.val ≠ 0 := fun e => (bne_iff_ne).mp hbne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [spec6, this]
      rename_i hbeq
      have b0 : base.val = 0 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hbeq); rw [this]; rfl
      simp only [b0, ne_eq, not_true_eq_false, ↓reduceIte]
      step as ⟨i, hi⟩
      step with be32_spec p i (by have := usize_max p; scalar_tac) as ⟨w, hw⟩
      step as ⟨wz, hwz⟩
      have bs : be32 (seg (wire p.val) (at'.val + 2) (at'.val + 2 + 4)) 0 = w.val := by
        rw [be32_seg _ _ _ (by rw [hb]; omega) (by omega), hw, hi]
      rw [k_pmax]
      have wzv : wz.val = w.val := by rw [hwz, U32.cast_Usize_val_eq]
      split
      · rename_i hle
        have : w.val ≤ 65535 := by have := hle; rw [← wzv]; scalar_tac
        simp [spec6, bs, this, hi]
      · rename_i hgt
        have : ¬ w.val ≤ 65535 := by have := hgt; rw [← wzv]; scalar_tac
        simp [bs, this]
  rename_i n194
  have n194' : kind.val ≠ 194 := fun e => n194 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [n194', ↓reduceIte]
  rw [hrep.1 kind, bind_ok]
  step as ⟨a, ha, _⟩
  have av : a.val = optionAction kind.val := by
    rw [ha, Nat.shiftRight_eq_div_pow]; rfl
  have hiff : (cfg.recognizesOption kind.val || decide (a = 0#u8)) = true ↔
      (cfg.recognizesOption kind.val = true ∨ optionAction kind.val = 0) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, u8_eq_iff, av]
    rfl
  split
  · rename_i hor
    have h := hiff.mp (by simpa using hor)
    simp [h]
  · rename_i hnor
    have hnor' : ¬ (cfg.recognizesOption kind.val = true ∨ optionAction kind.val = 0) :=
      fun h => hnor (by simpa using hiff.mpr h)
    have hr : cfg.recognizesOption kind.val = false := by
      by_contra hc
      exact hnor' (Or.inl (by simpa using hc))
    have ha0 : a.val ≠ 0 := by
      rw [av]; exact fun e => hnor' (Or.inr e)
    simp [hr, ← av, ha0, spec6]

theorem k_padmax : ipv6.PADDING_MAX = 7#usize := by unfold ipv6.PADDING_MAX; rfl

/-- `zeros`: every octet from `at'` up to `tE` is zero. -/
theorem zeros_loop_spec (p : Slice U8) (tE : Usize) (hto : tE.val ≤ p.length) :
    ∀ n (at' : Usize), tE.val - at'.val ≤ n →
      ipv6.zeros_loop p tE at' ⦃ z =>
        (z = true ↔ ∀ k, at'.val ≤ k → k < tE.val → byteAt (wire p.val) k = 0) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hn
    rw [ipv6.zeros_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, true_iff]
    intro k h1 h2; omega
  | succ n ih =>
    intro at' hn
    rw [ipv6.zeros_loop]
    split
    · rename_i hlt
      step with idx_spec p at' (by scalar_tac) as ⟨x, hx⟩
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
        have : x.val ≠ 0 := by
          intro e; apply (bne_iff_ne).mp hne; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
        exact ⟨at'.val, le_refl _, by scalar_tac, by rw [← hx]; exact this⟩
      · rename_i heq
        have x0 : x.val = 0 := by
          have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq); rw [this]; rfl
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih a1 (by scalar_tac))
        intro z hz
        rw [hz, ha1]
        constructor
        · intro h k h1 h2
          by_cases hk : k = at'.val
          · rw [hk, ← hx, x0]
          · exact h k (by omega) h2
        · intro h k h1 h2; exact h k (by omega) h2
    · rename_i hge
      simp only [WP.spec_ok, true_iff]
      intro k h1 h2; scalar_tac

theorem zeros_spec (p : Slice U8) (a e : Usize) (he : e.val ≤ p.length) :
    ipv6.zeros p a e ⦃ z => (z = true ↔ ∀ k, a.val ≤ k → k < e.val → byteAt (wire p.val) k = 0) ⦄ :=
  zeros_loop_spec p e he (e.val - a.val) a (le_refl _)

include hrep in
/-- The options of an options header, from `at'` to `tE`, after `count`
options other than padding and a run of `padding` octets of padding: the
check answers as `walkLinux` does, for a node that takes `most` options other
than padding. -/
theorem options_loop_spec (p : Slice U8) (tE base : Usize) (hbh : Bool) (most : Usize)
    (hto : tE.val ≤ p.length) :
    ∀ n (at' count padding : Usize), tE.val - at'.val ≤ n → at'.val ≤ tE.val →
      count.val ≤ at'.val → padding.val ≤ paddingMax →
      ipv6.options_loop inst p tE base hbh most at' count padding ⦃ r =>
        OptRel r (walkLinux cfg hbh base.val most.val at'.val count.val padding.val
          (seg (wire p.val) at'.val tE.val)) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have pm : paddingMax = 7 := rfl
  intro n
  induction n with
  | zero =>
    intro at' count padding hn hle hc hp
    rw [ipv6.options_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, OptRel]
    rw [seg_nil _ _ _ (by omega), walkLinux_nil]
  | succ n ih =>
    intro at' count padding hn hle hc hp
    rw [ipv6.options_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) hlt']
      have t0 := byteAt_get (wire p.val) at'.val (by rw [hb]; omega)
      generalize (wire p.val)[at'.val]'(by rw [hb]; omega) = t at t0
      step with idx_spec p at' (by omega) as ⟨kind, hk⟩
      split
      · rename_i e0
        have k0 : t.toNat = 0 := by rw [t0, ← hk, e0]; rfl
        rw [walkLinux_pad1 _ _ _ _ _ _ _ _ k0]
        step as ⟨pd1, hpd1⟩
        rw [k_padmax]
        split
        · rename_i hgt
          have : padding.val + 1 > paddingMax := by rw [pm]; scalar_tac
          simp only [WP.spec_ok, OptRel, errOut, this, ↓reduceIte]
        · rename_i hle7
          have : ¬ padding.val + 1 > paddingMax := by rw [pm]; scalar_tac
          simp only [this, ↓reduceIte]
          step as ⟨a1, ha1⟩
          have := ih a1 count pd1 (by scalar_tac) (by scalar_tac) (by scalar_tac) (by rw [pm]; scalar_tac)
          rw [ha1, hpd1] at this
          exact this
      rename_i n0
      have k0 : t.toNat ≠ 0 := by
        rw [t0, ← hk]; intro e; exact n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      split
      · rename_i hshort
        have e1 : tE.val = at'.val + 1 := by scalar_tac
        rw [seg_nil _ (at'.val + 1) _ (by omega), walkLinux_short _ _ _ _ _ _ _ k0]
        simp [OptRel, errOut]
      rename_i hlong
      have h2 : at'.val + 1 < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) h2]
      have l0 := byteAt_get (wire p.val) (at'.val + 1) (by rw [hb]; omega)
      generalize (wire p.val)[at'.val + 1]'(by rw [hb]; omega) = len at l0
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨lb, hlb⟩
      step as ⟨data, hdata⟩
      have dv : data.val = len.toNat := by
        rw [hdata, U8.cast_Usize_val_eq, hlb, hi1, l0]
      step as ⟨i3, hi3⟩
      have dl : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length = tE.val - at'.val - 2 := by
        rw [seg_length _ _ _ (by rw [hb]; omega)]; omega
      split
      · rename_i hover
        have : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length < len.toNat := by
          rw [dl, ← dv]; scalar_tac
        rw [walkLinux_long _ _ _ _ _ _ _ _ _ k0 this]
        simp [OptRel, errOut, hi1]
      rename_i hfit
      have fit : len.toNat ≤ (seg (wire p.val) (at'.val + 1 + 1) tE.val).length := by
        rw [dl, ← dv]; scalar_tac
      have hd : at'.val + 2 + data.val ≤ p.length := by scalar_tac
      have hdrop : (seg (wire p.val) (at'.val + 1 + 1) tE.val).drop len.toNat =
          seg (wire p.val) (at'.val + 2 + len.toNat) tE.val := by
        rw [seg_drop]
      rw [k_padn]
      split
      · rename_i e1
        have k1 : t.toNat = 1 := by rw [t0, ← hk, e1]; rfl
        rw [walkLinux_padN _ _ _ _ _ _ _ _ _ k1 fit, hdrop]
        step as ⟨i4, hi4⟩
        step as ⟨pd1, hpd1⟩
        rw [k_padmax]
        split
        · rename_i hgt
          have : padding.val + (2 + len.toNat) > paddingMax := by rw [pm, ← dv]; scalar_tac
          simp only [WP.spec_ok, OptRel, errOut, this, true_or, ↓reduceIte]
        rename_i hle7
        have hpd : ¬ padding.val + (2 + len.toNat) > paddingMax := by rw [pm, ← dv]; scalar_tac
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step with zeros_spec p i5 i6 (by scalar_tac) as ⟨z, hz⟩
        have hzero : (∀ k, k < len.toNat →
            byteAt (seg (wire p.val) (at'.val + 1 + 1) tE.val) k = 0) ↔ z = true := by
          rw [hz]
          constructor
          · intro h k h1 h2
            have := h (k - i5.val) (by scalar_tac)
            rw [byteAt_seg _ _ _ _ (by rw [hb]; omega)] at this
            have hk' : at'.val + 1 + 1 + (k - i5.val) = k := by scalar_tac
            simp only [hk', show k < tE.val by scalar_tac, ↓reduceIte] at this
            exact this
          · intro h k hk
            rw [byteAt_seg _ _ _ _ (by rw [hb]; omega)]
            have : at'.val + 1 + 1 + k < tE.val := by scalar_tac
            simp only [this, ↓reduceIte]
            exact h _ (by scalar_tac) (by scalar_tac)
        split
        · rename_i hz1
          have : ¬ (padding.val + (2 + len.toNat) > paddingMax ∨
              ¬ ∀ k, k < len.toNat → byteAt (seg (wire p.val) (at'.val + 1 + 1) tE.val) k = 0) := by
            rw [hzero]; simp [hpd, hz1]
          simp only [this, ↓reduceIte]
          step as ⟨a1, ha1⟩
          have := ih a1 count pd1 (by scalar_tac) (by scalar_tac) (by scalar_tac) (by rw [pm]; scalar_tac)
          have e : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
          have ep : pd1.val = padding.val + (2 + len.toNat) := by rw [hpd1, hi4, dv]
          rw [e, ep] at this
          exact this
        · rename_i hz0
          have : padding.val + (2 + len.toNat) > paddingMax ∨
              ¬ ∀ k, k < len.toNat → byteAt (seg (wire p.val) (at'.val + 1 + 1) tE.val) k = 0 := by
            rw [hzero]; right; simpa using hz0
          simp only [WP.spec_ok, OptRel, errOut, this, ↓reduceIte]
      rename_i n1
      have k1 : t.toNat ≠ 1 := by
        rw [t0, ← hk]; intro e; exact n1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [walkLinux_other _ _ _ _ _ _ _ _ _ k0 k1 fit, hdrop,
        seg_take _ _ _ _ (by rw [← dv]; scalar_tac)]
      step as ⟨c1, hc1⟩
      split
      · rename_i hgt
        have : count.val + 1 > most.val := by scalar_tac
        simp only [WP.spec_ok, OptRel, errOut, this, ↓reduceIte]
      rename_i hle1
      have : ¬ count.val + 1 > most.val := by scalar_tac
      simp only [this, ↓reduceIte]
      apply WP.spec_bind (option_spec hrep p at' data base hbh hd)
      intro r hr
      rw [← t0, dv] at hr
      rw [show at'.val + 1 + 1 + len.toNat = at'.val + 2 + len.toNat by omega]
      cases r with
      | Ok u =>
        simp only at hr
        rw [hr]
        simp only
        step as ⟨i4, hi4⟩
        step as ⟨a1, ha1⟩
        have := ih a1 c1 0#usize (by scalar_tac) (by scalar_tac) (by scalar_tac) (by simp [pm])
        have e : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
        rw [e, hc1] at this
        exact this
      | Err e =>
        simp only at hr
        obtain ⟨hr, hne⟩ := hr
        rw [hr]
        clear ih
        cases e <;> simp_all [OptRel, errOut, spec6]
    · rename_i hge
      simp only [WP.spec_ok, OptRel]
      rw [seg_nil _ _ _ (by scalar_tac), walkLinux_nil]

/-! ## Header sizes and the chain a first fragment holds -/

theorem chained_eq (n : U8) :
    ipv6.chained n = ok (decide (n.val = 0 ∨ n.val = 43 ∨ n.val = 60 ∨ n.val = 44 ∨ n.val = 51)) := by
  unfold ipv6.chained
  rw [k_hbh, k_routing, k_dest, k_frag, k_ah]
  simp only [u8_eq_iff, lit]
  simp [Bool.or_assoc]

theorem extsize_spec (n l : U8) :
    ipv6.extension_size n l ⦃ s => s.val = extSize n.val l.val ⦄ := by
  unfold ipv6.extension_size
  rw [k_frag, k_ah]
  have ll := bits_lt l
  split
  · rename_i h
    have : n.val = 44 := by rw [h]; rfl
    simp [extSize, nhFragment, this]
  rename_i h44
  have n44 : n.val ≠ 44 := fun e => h44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have : n.val = 51 := by rw [h]; rfl
    step as ⟨c, hc⟩
    step as ⟨c2, hc2⟩
    step as ⟨c3, hc3⟩
    simp only [extSize, nhFragment, nhAuth, n44, this, ↓reduceIte]
    rw [hc3, hc2, hc, U8.cast_Usize_val_eq]
    simp
  rename_i h51
  have n51 : n.val ≠ 51 := fun e => h51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  step as ⟨c, hc⟩
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  simp only [extSize, nhFragment, nhAuth, n44, n51, ↓reduceIte]
  rw [hc3, hc2, hc, U8.cast_Usize_val_eq]

theorem ahmis_eq (n : U8) (sz : Usize) :
    ipv6.ah_misaligned n sz ⦃ b => b = decide (n.val = 51 ∧ (sz.val < 12 ∨ sz.val % 8 ≠ 0)) ⦄ := by
  unfold ipv6.ah_misaligned
  step as ⟨m, hm⟩
  rw [k_ah]
  simp only [u8_eq_iff, lit]
  have : (12#usize : Usize).val = 12 := rfl
  by_cases h51 : n.val = 51 <;> simp [h51, hm, Nat.dvd_iff_mod_eq_zero]

theorem bounded_spec (p : Slice U8) (at' off e : Usize) (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.bounded p at' off e ⦃ x => x.val = byteAt (seg (wire p.val) at'.val e.val) off.val ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.bounded
  rw [byteAt_seg _ _ _ _ (by rw [hb]; exact he)]
  step as ⟨i, hi⟩
  split
  · rename_i h
    have h' : at'.val + off.val < e.val := by scalar_tac
    step as ⟨j, hj⟩
    simp only [h', ↓reduceIte]
    rw [← hj]
    exact idx_spec p j (by scalar_tac)
  · rename_i h
    have h' : ¬ at'.val + off.val < e.val := by scalar_tac
    simp [h']

/-! ## Upper-layer header sizes, for the node `cfg` -/

theorem at_least_spec (v : U64) (k : Usize) :
    ipv6.at_least v k ⦃ r => r.val = max v.val k.val ⦄ := by
  have hc := cast_usize_u64 k
  unfold ipv6.at_least
  simp only [lift, bind_ok]
  split
  · rename_i hg
    rw [WP.spec_ok]
    have h1 : k.val < v.val := by scalar_tac
    rw [Nat.max_def]
    split <;> omega
  · rename_i hg
    rw [WP.spec_ok, hc]
    have h1 : v.val ≤ k.val := by scalar_tac
    rw [Nat.max_def]
    split <;> omega

/-! ### `upperHeaderSize` unfolded for each Next Header value -/

theorem uhs_six (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 6) :
    upperHeaderSize cfg nh b = max 20 (4 * (byteAt b 12 / 16)) := by
  rw [upperHeaderSize, ite_yes _ _ h]

theorem uhs_17_50 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 17 ∨ nh = 50) :
    upperHeaderSize cfg nh b = 8 := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega), ite_yes _ _ h]

theorem uhs_58 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 58) :
    upperHeaderSize cfg nh b = (if byteAt b 0 = 1 ∨ byteAt b 0 = 2 ∨ byteAt b 0 = 3 ∨
      byteAt b 0 = 4 ∨ byteAt b 0 = 128 ∨ byteAt b 0 = 129 then 8 else max 4 (cfg.upperHeaderLen nh)) := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_yes _ _ h]

theorem uhs_4 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 4) :
    upperHeaderSize cfg nh b = max 20 (4 * (byteAt b 0 % 16)) := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ (show ¬ nh = 58 by omega), ite_yes _ _ h]

theorem uhs_41 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 41) :
    upperHeaderSize cfg nh b = 40 := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ (show ¬ nh = 58 by omega),
    ite_no _ _ (show ¬ nh = 4 by omega), ite_yes _ _ h]

theorem uhs_other (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h6 : nh ≠ 6) (h17 : nh ≠ 17)
    (h50 : nh ≠ 50) (h58 : nh ≠ 58) (h4 : nh ≠ 4) (h41 : nh ≠ 41) :
    upperHeaderSize cfg nh b = max 1 (cfg.upperHeaderLen nh) := by
  rw [upperHeaderSize, ite_no _ _ h6, ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ h58,
    ite_no _ _ h4, ite_no _ _ h41]

theorem upper_size_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.upper_size inst p next at' e ⦃ u =>
      u.val = min (upperHeaderSize cfg next.val (seg (wire p.val) at'.val e.val)) (2 ^ 64 - 1) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have b0 := byteAt_lt (seg (wire p.val) at'.val e.val) 0
  have b12 := byteAt_lt (seg (wire p.val) at'.val e.val) 12
  have e8 : (8#u64 : U64).val = 8 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have e40 : (40#u64 : U64).val = 40 := rfl
  have k4 : (4#usize : Usize).val = 4 := rfl
  have k1 : (1#usize : Usize).val = 1 := rfl
  obtain ⟨v, hv, hvv⟩ := hrep.2.2 next
  unfold ipv6.upper_size
  simp only [lift, bind_ok]
  split
  · -- next = 6
    step with bounded_spec p at' 12#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (seg (wire p.val) at'.val e.val) 12 / 16) := by
      rw [ho, U8.cast_U64_val_eq, hq, hx]
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_six cfg 6 _ rfl]
    split
    · rw [WP.spec_ok]
      have h20 : 20 < o.val := by scalar_tac
      rw [ov] at h20 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · rw [WP.spec_ok, e20]
      have h20 : o.val ≤ 20 := by scalar_tac
      rw [ov] at h20
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
  · -- next = 17
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_17_50 cfg 17 _ (Or.inl rfl), e8]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- next = 50
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_17_50 cfg 50 _ (Or.inr rfl), e8]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- next = 58
    step with bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    have hx' : x.val = byteAt (seg (wire p.val) at'.val e.val) 0 := hx
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_58 cfg 58 _ rfl, ← hx']
    split
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · rename_i m1 m2 m3 m4 m128 m129
      simp only [u8_eq_iff, lit] at m1 m2 m3 m4 m128 m129
      simp at m1 m2 m3 m4 m128 m129
      simp only [hv, bind_ok]
      apply WP.spec_mono (at_least_spec v 4#usize)
      intro r hr
      simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hvv
      rw [hr, k4, hvv]
      split_ifs with hc
      · omega
      · simp only [Nat.min_def, Nat.max_def]
        split_ifs <;> omega
  · -- next = 4
    step with bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (seg (wire p.val) at'.val e.val) 0 % 16) := by
      rw [ho, U8.cast_U64_val_eq, hq, hx]
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_4 cfg 4 _ rfl]
    split
    · rw [WP.spec_ok]
      have h20 : 20 < o.val := by scalar_tac
      rw [ov] at h20 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · rw [WP.spec_ok, e20]
      have h20 : o.val ≤ 20 := by scalar_tac
      rw [ov] at h20
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
  · -- next = 41
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_41 cfg 41 _ rfl, e40]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- default
    rename_i n6 n17 n50 n58 n4 n41
    simp only [u8_eq_iff, lit] at n6 n17 n50 n58 n4 n41
    simp at n6 n17 n50 n58 n4 n41
    simp only [hv, bind_ok]
    apply WP.spec_mono (at_least_spec v 1#usize)
    intro r hr
    rw [hr, k1, hvv, uhs_other cfg _ _ n6 n17 n50 n58 n4 n41]
    simp only [Nat.min_def, Nat.max_def]
    split_ifs <;> omega

#print axioms upper_size_spec

/-! ## The header chain of the node `cfg` -/

theorem chs_nonext_cfg (cfg : Ipv6Config) (l : Bytes) : chainHeaderSize cfg 59 l = some 0 := by
  rw [chainHeaderSize]; simp [nhNoNext]

theorem chs_short_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51) (hl : l.length < 2) :
    chainHeaderSize cfg nh l = none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  have : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51 := hx
  simp [this, hl]

theorem chs_ext_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51) (hl : ¬ l.length < 2) :
    chainHeaderSize cfg nh l =
      if nh = 51 ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0) then none
      else if extSize nh (byteAt l 1) ≤ l.length then
        (chainHeaderSize cfg (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))).map
          (extSize nh (byteAt l 1) + ·)
      else none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  simp only [hx, ↓reduceIte, hl, dite_eq_ite]
  rfl

theorem chs_upper_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51)) :
    chainHeaderSize cfg nh l =
      if upperHeaderSize cfg nh l ≤ l.length then some (upperHeaderSize cfg nh l) else none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  simp only [hx, ↓reduceIte]

theorem le_min_iff (uhs L M : Nat) (hL : L < M) : min uhs M ≤ L ↔ uhs ≤ L := by
  simp only [Nat.min_def]
  split <;> omega

/-- The comparison `ipv6::encode` makes, `u <= i` with `u` the capped header
size, is the spec's test whether the header fits. -/
theorem upper_branch_eq (u i : U64) (uhs L : Nat) (hu : u.val = min uhs (2 ^ 64 - 1))
    (hi : i.val = L) (hL : L < 2 ^ 64 - 1) :
    decide (u ≤ i) = (if uhs ≤ L then some uhs else none).isSome := by
  have key : u ≤ i ↔ uhs ≤ L := by
    rw [← le_min_iff uhs L (2 ^ 64 - 1) hL, ← hu, ← hi]
    constructor <;> intro h <;> scalar_tac
  by_cases h : uhs ≤ L
  · have : u ≤ i := key.mpr h
    simp [h, this]
  · have : ¬ u ≤ i := fun hh => h (key.mp hh)
    simp [h, this]

theorem chain_loop_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (e : Usize) (he : e.val ≤ p.length) :
    ∀ n (next : U8) (at' : Usize), e.val - at'.val ≤ n → at'.val ≤ e.val →
      e.val - at'.val < 2 ^ 64 - 1 →
      ipv6.chain_complete_loop inst p e next at' ⦃ b =>
        b = (chainHeaderSize cfg next.val (seg (wire p.val) at'.val e.val)).isSome ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hseg : ∀ a : Usize, (seg (wire p.val) a.val e.val).length = e.val - a.val :=
    fun a => seg_length _ _ _ (by rw [hb]; exact he)
  intro n
  induction n with
  | zero =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_loop]
    have hsl : (seg (wire p.val) at'.val e.val).length < 2 := by
      rw [hseg at']
      omega
    rw [k_nonext]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [chained_eq]
    simp only [bind_ok]
    split
    · rename_i hc
      have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51 := by
        simpa using hc
      step as ⟨i, hi⟩
      have hi2 : i.val < 2 := by omega
      have : i < 2#usize := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [chs_short_cfg cfg _ _ n59' hx hsl]
      rfl
    · rename_i hc
      have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) := by
        simpa using hc
      step with upper_size_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm
  | succ n ih =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_loop]
    rw [k_nonext]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [chained_eq]
    simp only [bind_ok]
    split
    · rename_i hc
      have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51 := by
        simpa using hc
      step as ⟨i, hi⟩
      have sl := hseg at'
      split
      · rename_i hs
        have hi2 : i.val < 2 := by scalar_tac
        rw [chs_short_cfg cfg _ _ n59' hx (by rw [sl]; omega)]
        simp
      rename_i hs
      rw [chs_ext_cfg cfg _ _ n59' hx (by rw [sl]; scalar_tac)]
      have hat1 : at'.val + 1 < e.val := by
        have : ¬ i.val < 2 := by scalar_tac
        omega
      have b1 : byteAt (seg (wire p.val) at'.val e.val) 1 =
          byteAt (wire p.val) (at'.val + 1) := by
        rw [byteAt_seg _ _ _ _ (by rw [hb]; exact he)]
        simp [hat1]
      have b0 : byteAt (seg (wire p.val) at'.val e.val) 0 =
          byteAt (wire p.val) at'.val := by
        rw [byteAt_seg _ _ _ _ (by rw [hb]; exact he)]
        simp [show at'.val < e.val by omega]
      rw [b1, b0]
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
      step with extsize_spec as ⟨sz, hsz⟩
      step with ahmis_eq as ⟨m, hm⟩
      rw [hl1, hi1] at hsz
      split
      · rename_i hmis
        rw [hm] at hmis
        have : next.val = 51 ∧ (extSize next.val (byteAt (wire p.val) (at'.val + 1)) < 12 ∨
            extSize next.val (byteAt (wire p.val) (at'.val + 1)) % 8 ≠ 0) := by
          rw [← hsz]
          simpa using hmis
        simp only [eq_true this, ↓reduceIte]
        simp
      rename_i hok
      rw [hm] at hok
      have nmis : ¬ (next.val = 51 ∧ (extSize next.val (byteAt (wire p.val) (at'.val + 1)) < 12 ∨
          extSize next.val (byteAt (wire p.val) (at'.val + 1)) % 8 ≠ 0)) := by
        rw [← hsz]
        simpa using hok
      simp only [nmis, ↓reduceIte]
      split
      · rename_i hbig
        have : ¬ extSize next.val (byteAt (wire p.val) (at'.val + 1)) ≤
            (seg (wire p.val) at'.val e.val).length := by
          rw [sl, ← hsz]
          scalar_tac
        simp [this]
      rename_i hfit
      have fit : extSize next.val (byteAt (wire p.val) (at'.val + 1)) ≤
          (seg (wire p.val) at'.val e.val).length := by
        rw [sl, ← hsz]
        scalar_tac
      simp only [fit, ↓reduceIte]
      step with idx_spec p at' (by omega) as ⟨n1, hn1⟩
      step as ⟨a1, ha1⟩
      have pos := extSize_pos next.val (byteAt (wire p.val) (at'.val + 1))
      have := ih n1 a1 (by omega) (by omega) (by omega)
      rw [hn1, ha1, hsz] at this
      rw [seg_drop, Option.isSome_map]
      exact this
    · rename_i hc
      have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) := by
        simpa using hc
      step with upper_size_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm

theorem chain_complete_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) (hsmall : e.val - at'.val < 2 ^ 64 - 1) :
    ipv6.chain_complete inst p next at' e ⦃ b =>
      b = chainComplete cfg next.val (seg (wire p.val) at'.val e.val) ⦄ := by
  unfold ipv6.chain_complete
  have h := chain_loop_spec inst cfg hrep p e he (e.val - at'.val) next at' le_rfl hae hsmall
  unfold chainComplete
  exact h

#print axioms chain_complete_spec


/-! ## The payload length: a jumbogram's Jumbo Payload Length -/

theorem jv_loop (p : Slice U8) (at' tE : Usize) (hae : at'.val ≤ tE.val) (he : tE.val ≤ p.length) :
    ∀ k (i : Usize) (value : U32), i.val + k = 4 → value.val < 2 ^ (8 * i.val) →
      ipv6.jumbo_value_loop p at' tE value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (seg (wire p.val) at'.val tE.val) (i.val + j))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [ipv6.jumbo_value_loop]
    have : ¬ i < 4#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [ipv6.jumbo_value_loop]
    have : i < 4#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step with bounded_spec p at' i tE hae he as ⟨x, hx⟩
    step as ⟨s0, hs0, _⟩
    step as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    have xl := bits_lt x
    have u : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    have i3 : i.val ≤ 3 := by omega
    have hv' : value.val < 2 ^ 24 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, u, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      rw [hv1, UScalar.val_or, sv, hc, U8.cast_U32_val_eq]
      exact lor_eq_add _ _ 8 (by simp) (by omega)
    have := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono this
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc j
    rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem jumbo_value_spec (p : Slice U8) (at' tE : Usize) (hae : at'.val ≤ tE.val) (he : tE.val ≤ p.length) :
    ipv6.jumbo_value p at' tE ⦃ v => v.val = be32 (seg (wire p.val) at'.val tE.val) 0 ⦄ := by
  unfold ipv6.jumbo_value
  apply WP.spec_mono (jv_loop p at' tE hae he 4 0#usize 0#u32 rfl (by simp))
  intro r hr
  rw [hr]
  simp [be32, beNat]

theorem fj_nil (pos : Nat) : findJumboPayload pos [] = none := by
  rw [findJumboPayload.eq_def]

theorem fj_pad (pos : Nat) (t : UInt8) (rest : Bytes) (h0 : t.toNat = 0) :
    findJumboPayload pos (t :: rest) = findJumboPayload (pos + 1) rest := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem fj_short (pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) : findJumboPayload pos [t] = none := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem fj_long (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    findJumboPayload pos (t :: len :: data) = none := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0, hl]

theorem fj_tlv (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (hl : len.toNat ≤ data.length) :
    findJumboPayload pos (t :: len :: data) =
      if t.toNat = 194 then (if len.toNat = 4 then some (pos, be32 data 0) else none)
      else findJumboPayload (pos + 2 + len.toNat) (data.drop len.toNat) := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0, Nat.not_lt.mpr hl]

/-- The Jumbo Payload option's value is the one `findJumboPayload` finds. -/
theorem find_jumbo_spec (p : Slice U8) (tE : Usize) (hto : tE.val ≤ p.length) :
    ∀ n (at' : Usize), tE.val - at'.val ≤ n → at'.val ≤ tE.val →
      ipv6.find_jumbo_loop p tE at' ⦃ r =>
        r.map (fun v => v.val) = (findJumboPayload at'.val (seg (wire p.val) at'.val tE.val)).map Prod.snd ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    rw [ipv6.find_jumbo_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [seg_nil _ _ _ (by omega), fj_nil]; simp
  | succ n ih =>
    intro at' hn hle
    rw [ipv6.find_jumbo_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) hlt']
      have t0 := byteAt_get (wire p.val) at'.val (by rw [hb]; omega)
      generalize (wire p.val)[at'.val]'(by rw [hb]; omega) = t at t0
      step with idx_spec p at' (by omega) as ⟨kind, hk⟩
      split
      · rename_i e0
        have k0 : t.toNat = 0 := by rw [t0, ← hk, e0]; rfl
        rw [fj_pad _ _ _ k0]
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        rw [ha1] at this
        exact this
      rename_i n0
      have k0 : t.toNat ≠ 0 := by
        rw [t0, ← hk]; intro e; exact n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      split
      · rename_i hshort
        rw [seg_nil _ (at'.val + 1) _ (by scalar_tac), fj_short _ _ k0]; simp
      rename_i hlong
      have h2 : at'.val + 1 < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) h2]
      have l0 := byteAt_get (wire p.val) (at'.val + 1) (by rw [hb]; omega)
      generalize (wire p.val)[at'.val + 1]'(by rw [hb]; omega) = len at l0
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨lb, hlb⟩
      step as ⟨data, hdata⟩
      have dv : data.val = len.toNat := by
        rw [hdata, U8.cast_Usize_val_eq, hlb, hi1, l0]
      step as ⟨i3, hi3⟩
      have dl : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length = tE.val - at'.val - 2 := by
        rw [seg_length _ _ _ (by rw [hb]; omega)]; omega
      split
      · rename_i hover
        have : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length < len.toNat := by
          rw [dl, ← dv]; scalar_tac
        rw [fj_long _ _ _ _ k0 this]; simp
      rename_i hfit
      have fit : len.toNat ≤ (seg (wire p.val) (at'.val + 1 + 1) tE.val).length := by
        rw [dl, ← dv]; scalar_tac
      rw [fj_tlv _ _ _ _ k0 fit, seg_drop]
      rw [k_jumbo]
      split
      · rename_i ej
        have : t.toNat = 194 := by rw [t0, ← hk, ej]; rfl
        simp only [this, ↓reduceIte]
        split
        · rename_i ed4
          have h4 : len.toNat = 4 := by rw [← dv, ed4]; rfl
          simp only [h4, ↓reduceIte]
          step as ⟨i4, hi4⟩
          step with jumbo_value_spec p i4 tE (by scalar_tac) hto as ⟨v, hv⟩
          simp only [Option.map_some]
          rw [hv, hi4]
        · rename_i nd4
          have h4 : len.toNat ≠ 4 := fun e => nd4 (UScalar.eq_of_val_eq (by rw [dv, e]; rfl))
          simp [h4]
      · rename_i nj
        have : t.toNat ≠ 194 := by
          rw [t0, ← hk]; intro e; exact nj (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [this, ↓reduceIte]
        step as ⟨i4, hi4⟩
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        have e : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
        rw [e] at this
        rw [show at'.val + 1 + 1 + len.toNat = at'.val + 2 + len.toNat by omega]
        exact this
    · rename_i hge
      simp only [WP.spec_ok]
      rw [seg_nil _ _ _ (by scalar_tac), fj_nil]; simp

theorem slice_seg (b : Bytes) (a l : Nat) : slice b a l = seg b a (a + l) := by
  unfold slice seg
  rw [List.drop_take]; simp

/-- `jumbo_field` is `v6JumboField`'s length. -/
theorem jumbo_field_spec (p : Slice U8) (h40 : 40 ≤ p.length) :
    ipv6.jumbo_field p ⦃ r => r.map (fun v => v.val) = (v6JumboField (wire p.val)).map Prod.snd ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.jumbo_field
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nh, hnh⟩
  rw [k_hbh, k_header]
  unfold v6JumboField v6NextHeader
  split
  · rename_i hne
    have : ¬ byteAt (wire p.val) 6 = 0 := by rw [← hnh]; simpa using hne
    simp [this]
  rename_i heq
  have h0 : byteAt (wire p.val) 6 = 0 := by rw [← hnh]; simpa using heq
  simp only [h0, true_and]
  step as ⟨i2, hi2⟩
  split
  · rename_i hs
    have hl : (wire p.val).length < 48 := by simp only [List.length_map]; scalar_tac
    have hn : ¬ (48 + 8 * byteAt (wire p.val) 41 ≤ p.val.length) := by
      simp only [List.length_map] at hl; omega
    simp [hn]
  rename_i hs
  step as ⟨i3, hi3⟩
  step with idx_spec p i3 (by scalar_tac) as ⟨l41, hl41⟩
  step as ⟨c, hc⟩
  step as ⟨i6, hi6⟩
  step as ⟨e, he⟩
  have ev : e.val = 48 + 8 * byteAt (wire p.val) 41 := by
    rw [he, hi6, hc, U8.cast_Usize_val_eq, hl41, hi3, hi2]
  split
  · rename_i hs2
    have hn : ¬ (48 + 8 * byteAt (wire p.val) 41 ≤ p.val.length) := by
      have : p.length < e.val := by scalar_tac
      rw [← ev]; simp [Slice.length] at this; omega
    simp [hn]
  rename_i hs2
  have : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [hb, ← ev]; scalar_tac
  simp only [this, and_self, ↓reduceIte]
  step as ⟨i8, hi8⟩
  unfold ipv6.find_jumbo
  have := find_jumbo_spec p e (by scalar_tac) (e.val - i8.val) i8 (le_refl _) (by scalar_tac)
  apply WP.spec_mono this
  intro r hr
  rw [hr, slice_seg, hi8, ev]
  congr 3
  omega

/-- `payload_length` is `v6PacketPayloadLength`. -/
theorem payload_length_spec (p : Slice U8) (base : Usize) (h40 : 40 ≤ p.length)
    (hbase : base.val = v6PayloadLength (wire p.val)) :
    ipv6.payload_length p base ⦃ r => r.val = v6PacketPayloadLength (wire p.val) ⦄ := by
  unfold ipv6.payload_length v6PacketPayloadLength v6ValidJumboField
  split
  · rename_i hne
    have hne' : base.val ≠ 0 := by simpa using hne
    have : v6PayloadLength (wire p.val) ≠ 0 := by rw [← hbase]; exact hne'
    simp [this, hbase]
  rename_i heq
  have : v6PayloadLength (wire p.val) = 0 := by
    rw [← hbase]; simpa using heq
  simp only [this, ↓reduceIte]
  apply WP.spec_bind (jumbo_field_spec p h40)
  intro o ho
  cases o with
  | none =>
    cases hfj : v6JumboField (wire p.val) with
    | none => simp
    | some j => rw [hfj] at ho; cases ho
  | some v =>
    cases hfj : v6JumboField (wire p.val) with
    | none => rw [hfj] at ho; cases ho
    | some j =>
      rw [hfj] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [lift, bind_ok, k_pmax]
      have hcast : (UScalar.cast .Usize v : Usize).val = v.val := U32.cast_Usize_val_eq v
      split
      · rename_i hgt
        have hj : 65535 < j.2 := by
          have : (65535#usize : Usize).val < (UScalar.cast .Usize v : Usize).val := by scalar_tac
          rw [hcast, ho] at this; exact this
        simp [Option.filter, hj, hcast, ho]
      · rename_i hle
        have hj : ¬ 65535 < j.2 := by
          have h1 : (UScalar.cast .Usize v : Usize).val ≤ (65535#usize : Usize).val := by scalar_tac
          have h2 : (65535#usize : Usize).val = 65535 := rfl
          rw [hcast, ho, h2] at h1; omega
        simp [Option.filter, hj]

/-! ## One step of the walk over the headers -/

/-- The spec's walk from the header `nh` at `pos`, named by the field at
`nhPos`, over the payload's octets from `pos`. -/
def WC (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nh nhPos : Nat) (first : Bool) (pos : Nat) : ChainWalk :=
  walkChain cfg bd.payload.val nh nhPos first pos (seg (wire p.val) pos bd.end.val) bd.base.val

/-- The spec's tail for a Rust tail: a fragment's data starts after its
header. -/
def tailSpec : ipv6.Tail → Ipv6Tail
  | .Upper pr a => .upper pr.val a.val
  | .Ipsec pr a => .ipsec pr.val a.val
  | .NoNext a => .noNext a.val
  | .Fragment a => .fragmentData (a.val + 8)

/-- The walk breaks the rule behind `e`. -/
def Refuses (cw : ChainWalk) (e : Ipv6Error) : Prop :=
  (e ∈ cw.soft ∨ ∃ es, cw.result = .error es ∧ e ∈ es) ∧ e ≠ .truncated ∧ e ≠ .badVersion

/-- A Rust refusal at the header `nh` at `pos` against the spec walk `cw`
from there: under a limit of the node, an options header the walk reaches is
over it (`Limited`); else the walk breaks the rule the refusal names. -/
def RefusedRel (cfg : Ipv6Config) (most : Bool → Usize) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk)
    (nh : Nat) (first : Bool) (pos : Nat) : ipv6.Error → Prop
  | .Truncated => Refuses cw .truncated
  | .BadVersion => Refuses cw .badVersion
  | .ExtOverrun q => Refuses cw (.extOverrun q.val)
  | .OptionOverrun q => Refuses cw (.optionOverrun q.val)
  | .OptionLimit q => Limited cfg bd.payload.val bd.base.val (fun b => (most b).val) nh first pos
      (seg (wire p.val) pos bd.end.val) q.val
  | .OptionUnrecognized q a => Refuses cw (.optionUnrecognized q.val a.val)
  | .HopByHopMisplaced q => Refuses cw (.hopByHopMisplaced q.val)
  | .RoutingUnrecognized q => Refuses cw (.routingUnrecognized q.val)
  | .FragmentMisaligned => Refuses cw .fragmentMisaligned
  | .FragmentTooLong q => Refuses cw (.fragmentTooLong q.val)
  | .FirstFragmentIncomplete => Refuses cw .firstFragmentIncomplete
  | .IpsecMalformed q => Refuses cw (.ipsecMalformed q.val)
  | .JumboMalformed q => Refuses cw (.jumboMalformed q.val)

/-- A Rust step at the header `nh` at `pos` against the spec walk `cw` from
there. A step on goes where `walkChain` goes on (`Continues`). -/
def StepRel (cfg : Ipv6Config) (most : Bool → Usize) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk)
    (nh : Nat) (first : Bool) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧
      (WC cfg p bd n.val f.val false a.val).result = cw.result ∧
      (∀ e ∈ (WC cfg p bd n.val f.val false a.val).soft, e ∈ cw.soft) ∧
      Continues cfg bd.payload.val bd.base.val nh first pos (seg (wire p.val) pos bd.end.val) (a.val - pos) ∧
      n.val = byteAt (seg (wire p.val) pos bd.end.val) 0
  | .End t => cw.result = .ok (tailSpec t)
  | .Refused e => RefusedRel cfg most p bd cw nh first pos e

theorem refusedRel_of {most : Bool → Usize} {p : Slice U8} {bd : ipv6.Bounds} {cw : ChainWalk}
    {nh : Nat} {first : Bool} {pos : Nat} {e : ipv6.Error} {x : Ipv6Error}
    (h : spec6 e = some x) (H : Refuses cw x) : RefusedRel cfg most p bd cw nh first pos e := by
  cases e <;> simp only [spec6, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact H

/-- A refusal for a rule of the RFC: the error it names. -/
theorem refusedRel_rfc {most : Bool → Usize} {p : Slice U8} {bd : ipv6.Bounds} {cw : ChainWalk}
    {nh : Nat} {first : Bool} {pos : Nat} {e : ipv6.Error} {x : Ipv6Error}
    (h : spec6 e = some x) (H : RefusedRel cfg most p bd cw nh first pos e) : Refuses cw x := by
  cases e <;> simp only [spec6, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact H

theorem refuses_one (cw : ChainWalk) (e : Ipv6Error) (hn : e ≠ .truncated ∧ e ≠ .badVersion)
    (h : cw.result = .error [e]) : Refuses cw e :=
  ⟨Or.inr ⟨[e], h, by simp⟩, hn⟩

theorem slice_seg2 (b : Bytes) (a e size : Nat) (he : e ≤ b.length) (h : a + size ≤ e) (h2 : 2 ≤ size) :
    slice (seg b a e) 2 (size - 2) = seg b (a + 2) (a + size) := by
  unfold slice
  rw [seg_drop, seg_take _ _ _ _ (by omega)]
  congr 1; omega

theorem byteAt_segk (b : Bytes) (a e k : Nat) (he : e ≤ b.length) (h : a + k < e) :
    byteAt (seg b a e) k = byteAt b (a + k) := by
  rw [byteAt_seg _ _ _ _ he]; simp [h]

include hrep hmost in
/-- A Hop-by-Hop Options, Destination Options or Routing header. -/
theorem ext_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val)
    (hx : next.val = 0 ∨ next.val = 60 ∨ next.val = 43) (hf : next.val = 0 → first = true) :
    ipv6.extension inst p bd next at' field ⦃ s =>
      StepRel cfg most p bd (WC cfg p bd next.val field.val first at'.val) next.val first at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have n59 : ¬ next.val = nhNoNext := by unfold nhNoNext; omega
  have hmis : ¬ (next.val = nhHopByHop ∧ ¬ first = true) := by
    unfold nhHopByHop; intro ⟨h0, h1⟩; exact h1 (hf h0)
  have hx' : next.val = nhHopByHop ∨ next.val = nhDestination ∨ next.val = nhRouting := by
    unfold nhHopByHop nhDestination nhRouting; omega
  generalize hcw : WC cfg p bd next.val field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp only [n59, ↓reduceIte, hmis, hx'] at hcw
  unfold ipv6.extension
  step as ⟨i, hi⟩
  split
  · rename_i hshort
    have : (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceIte] at hcw
    simp only [WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i hlong
  have hl2 : ¬ (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
  simp only [hl2, ↓reduceIte] at hcw
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 hE' (by scalar_tac)
  rw [b1] at hcw
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step as ⟨c, hc⟩
  step as ⟨i4, hi4⟩
  step as ⟨size, hsize⟩
  have sv : size.val = 8 + 8 * byteAt (wire p.val) (at'.val + 1) := by
    rw [hsize, hi4, hc, U8.cast_Usize_val_eq, hl1, hi1]
  split
  · rename_i hbig
    have : ¬ 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
      rw [sl, ← sv]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw
    simp only [WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6, hi1])
  rename_i hfit
  have fit : 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
    rw [sl, ← sv]; scalar_tac
  simp only [fit, ↓reduceDIte] at hcw
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 hE' (by scalar_tac)
  simp only [Nat.add_zero] at b0
  rw [b0, slice_seg2 _ _ _ _ hE' (by rw [← sv]; scalar_tac) (by omega), seg_drop] at hcw
  rw [← sv] at hcw
  have hfit' : at'.val + size.val ≤ bd.end.val := by scalar_tac
  have s8 : 8 ≤ size.val := by omega
  split
  · rename_i hr
    have k43 : next.val = nhRouting := by rw [hr, k_routing]; rfl
    simp only [k43, ↓reduceIte] at hcw
    have b3 := byteAt_segk (wire p.val) (at'.val + 2) (at'.val + size.val) 1 (by omega) (by omega)
    rw [b3] at hcw
    step as ⟨i5, hi5⟩
    step with idx_spec p i5 (by scalar_tac) as ⟨l3, hl3⟩
    rw [hi5] at hl3
    split
    · rename_i hne
      have : byteAt (wire p.val) (at'.val + 2 + 1) ≠ 0 := by
        rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using hne
      simp only [this, ↓reduceIte, ne_eq, not_false_eq_true] at hcw
      step as ⟨i7, hi7⟩
      simp only [StepRel, RefusedRel]
      rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6, hi7])
    rename_i heq
    have : byteAt (wire p.val) (at'.val + 2 + 1) = 0 := by
      rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using heq
    simp only [this, ↓reduceIte, ne_eq, not_true_eq_false] at hcw
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    step as ⟨i8, hi8⟩
    simp only [StepRel, RefusedRel]
    rw [← hcw]
    have b3' : byteAt (seg (wire p.val) at'.val bd.end.val) 3 = 0 := by
      rw [byteAt_segk _ _ _ _ hE' (by omega), show at'.val + 3 = at'.val + 2 + 1 by omega]; exact this
    refine ⟨by omega, by omega, ?_, ?_, ?_, by rw [hn0, b0]⟩
    · simp only [WC, hn0, hi8, seg_drop]
    · intro e he; simpa [WC, hn0, hi8, seg_drop] using he
    · unfold Continues; left
      exact ⟨Or.inr (Or.inr k43), by omega, by rw [hi8, b1]; omega, by rw [hi8]; omega,
        fun _ => b3', fun h => absurd k43 h⟩
  rename_i hnr
  have n43 : ¬ next.val = nhRouting := by
    intro e; apply hnr; rw [k_routing]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n43, ↓reduceIte] at hcw
  have hcar : ∃ carrier, (carrier = ipv6.Carrier.HopByHop ↔ next.val = nhHopByHop) ∧
      (if next = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
        (ok carrier : Result ipv6.Carrier) := by
    by_cases hh : next = ipv6.HOP_BY_HOP
    · refine ⟨ipv6.Carrier.HopByHop, ?_, by simp [hh]⟩
      rw [hh, k_hbh]; simp; rfl
    · refine ⟨ipv6.Carrier.Destination, ?_, by simp [hh]⟩
      simp only [reduceCtorEq, false_iff]
      unfold nhHopByHop
      intro e; apply hh; rw [k_hbh]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  obtain ⟨carrier, hc, hce⟩ := hcar
  rw [hce]; simp only [bind_ok]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hopt : ipv6.options inst p i5 i6 carrier bd.base ⦃ r => OptRel r (walkLinux cfg
        (decide (next.val = nhHopByHop)) bd.base.val (most (decide (next.val = nhHopByHop))).val (at'.val + 2) 0 0
        (seg (wire p.val) (at'.val + 2) (at'.val + size.val))) ⦄ := by
    unfold ipv6.options
    have h := options_loop_spec hrep p i6 bd.base (decide (next.val = nhHopByHop))
      (most (decide (next.val = nhHopByHop))) (by scalar_tac)
      (i6.val - i5.val) i5 0#usize 0#usize (le_refl _) (by scalar_tac) (by simp) (by simp [paddingMax])
    rw [hi5, hi6] at h
    simp only [show (0#usize : Usize).val = 0 from rfl] at h
    cases carrier with
    | HopByHop =>
      have : decide (next.val = nhHopByHop) = true := by simpa using hc.mp rfl
      simp only [bind_ok, hmost]
      rw [this] at h ⊢
      exact h
    | Destination =>
      have : decide (next.val = nhHopByHop) = false := by
        simp only [decide_eq_false_iff_not]; intro e; cases hc.mpr e
      simp only [bind_ok, hmost]
      rw [this] at h ⊢
      exact h
  have hcls : (next.val = nhHopByHop ∧ first = true) ∨ next.val = nhDestination ∨ next.val = nhRouting := by
    rcases hx' with h | h | h
    · exact Or.inl ⟨h, hf (by simpa [nhHopByHop] using h)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hw := walkLinux_walkOptions (cfg := cfg) (decide (next.val = nhHopByHop)) at'.val bd.base.val
    (most (decide (next.val = nhHopByHop))).val (size.val - 2) (at'.val + 2) 0 0
    (seg (wire p.val) (at'.val + 2) (at'.val + size.val)) (by rw [seg_length _ _ _ (by omega)]; omega)
  apply WP.spec_bind hopt
  intro r hr
  cases r with
  | Err e =>
    simp only [OptRel] at hr
    rw [hr] at hw
    have key : ∀ x, (walkOptions cfg (decide (next.val = nhHopByHop)) at'.val bd.base.val (at'.val + 2)
        (seg (wire p.val) (at'.val + 2) (at'.val + size.val))).stop = some x → Refuses cw x := by
      intro x hx
      have hn := wo_ne (cfg := cfg) (decide (next.val = nhHopByHop)) at'.val bd.base.val (size.val - 2) (at'.val + 2)
        (seg (wire p.val) (at'.val + 2) (at'.val + size.val)) (by rw [seg_length _ _ _ (by omega)]; omega)
      rw [hx] at hn
      rw [← hcw, hx]
      exact refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl
    simp only [WP.spec_ok, StepRel]
    cases hx : errOut e with
    | pass => cases e <;> simp [errOut] at hx
    | rfc x =>
      simp only [hx] at hw
      exact refusedRel_of (errOut_rfc hx) (key x hw)
    | limit q =>
      obtain ⟨q', rfl, hq⟩ := errOut_limit hx
      simp only [RefusedRel]
      rw [hq]
      have hcl : next.val = nhHopByHop ∧ first = true ∨ next.val = nhDestination := by
        rcases hcls with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h n43
      refine Limited.here hcl (by omega) (by rw [b1]; exact fit) ?_
      rw [b1, show 6 + 8 * byteAt (wire p.val) (at'.val + 1) = size.val - 2 by omega,
        slice_seg2 _ _ _ _ hE' (by omega) (by omega)]
      exact hr.trans hx
  | Ok u =>
    simp only [OptRel] at hr
    rw [hr] at hw
    simp only at hw
    simp only [bind_ok]
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    simp only [StepRel, RefusedRel]
    rw [← hcw, hw]
    refine ⟨by rw [hi6]; omega, by rw [hi6]; omega, ?_, ?_, ?_, by rw [hn0, b0]⟩
    · simp only [WC, hn0, hi6, seg_drop]
    · intro e he; simp only [List.mem_append]; right; simpa [WC, hn0, hi6, seg_drop] using he
    · unfold Continues; left
      refine ⟨hcls, by omega, by rw [hi6, b1]; omega, by rw [hi6]; omega, fun h => absurd h n43, fun _ => ?_⟩
      rw [hi6, show at'.val + size.val - at'.val - 2 = size.val - 2 by omega,
        slice_seg2 _ _ _ _ hE' (by omega) (by omega)]
      exact hw

theorem be16_segk (b : Bytes) (a e k : Nat) (he : e ≤ b.length) (h : a + k + 1 < e) :
    be16 (seg b a e) k = be16 b (a + k) := by
  rw [be16_eq, be16_eq, byteAt_segk _ _ _ _ he (by omega), byteAt_segk _ _ _ _ he (by omega)]
  rfl

theorem be32_segk (b : Bytes) (a e k : Nat) (he : e ≤ b.length) (h : a + k + 3 < e) :
    be32 (seg b a e) k = be32 b (a + k) := by
  rw [be32_eq, be32_eq, byteAt_segk _ _ _ _ he (by omega), byteAt_segk _ _ _ _ he (by omega),
    byteAt_segk _ _ _ _ he (by omega), byteAt_segk _ _ _ _ he (by omega)]
  simp only [Nat.add_assoc]

include hrep in
/-- A Fragment header. -/
theorem frag_spec (p : Slice U8) (bd : ipv6.Bounds) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.fragment inst p bd at' field ⦃ s =>
      StepRel cfg most p bd (WC cfg p bd nhFragment field.val first at'.val) nhFragment first at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhFragment field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment,
    ↓reduceIte, false_and, or_self] at hcw
  unfold ipv6.fragment
  rw [k_pmax]
  split
  · rename_i hj
    have : bd.payload.val > 65535 := by scalar_tac
    simp only [this, ↓reduceIte] at hcw
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i hj
  have hj' : ¬ bd.payload.val > 65535 := by scalar_tac
  simp only [hj', ↓reduceIte] at hcw
  step as ⟨i, hi⟩
  split
  · rename_i h8
    have : (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i h8
  have h8' : ¬ (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
  simp only [h8', ↓reduceDIte] at hcw
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 hE' (by scalar_tac)
  simp only [Nat.add_zero] at b0
  have w2 := be16_segk (wire p.val) at'.val bd.end.val 2 hE' (by scalar_tac)
  rw [b0, w2, seg_drop, sl] at hcw
  step with idx_spec p at' (by omega) as ⟨nx, hnx⟩
  step as ⟨i1, hi1⟩
  step with be16_spec p i1 (by scalar_tac) as ⟨word, hword⟩
  rw [hi1] at hword
  step as ⟨i2, hi2⟩
  step as ⟨offset, hoff⟩
  step as ⟨i3, hi3⟩
  have ov : offset.val = be16 (wire p.val) (at'.val + 2) / 8 := by
    rw [hoff, U16.cast_Usize_val_eq, hi2, hword]
  have mv : i3.val = be16 (wire p.val) (at'.val + 2) % 2 := by rw [hi3, hword]
  have eo : (offset = 0#usize) ↔ be16 (wire p.val) (at'.val + 2) / 8 = 0 := by
    rw [← ov]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have en : (nx = ipv6.HOP_BY_HOP) ↔ byteAt (wire p.val) at'.val = 0 := by
    rw [k_hbh, ← hnx]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have em : (i3 = 1#u16) ↔ be16 (wire p.val) (at'.val + 2) % 2 = 1 := by
    rw [← mv]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [eo, en, em]
  by_cases hh : be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at'.val = 0
  · obtain ⟨ho, hn⟩ := hh
    simp only [ho, hn, and_self, ↓reduceIte] at hcw
    simp only [ho, hn, decide_true, Bool.and_self, ↓reduceIte, WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  by_cases ha : be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at'.val + 2) % 2 = 1
  · obtain ⟨ho, hm⟩ := ha
    have hn : ¬ byteAt (wire p.val) at'.val = 0 := fun h => hh ⟨ho, h⟩
    simp only [ho, hn, hm, and_self, and_false, not_false_eq_true, ↓reduceIte] at hcw
    simp only [ho, hn, hm, decide_true, decide_false, Bool.and_false, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    step as ⟨i4, hi4⟩
    simp only [StepRel, RefusedRel]
    rw [← hcw]
    refine ⟨by rw [hi4]; omega, by rw [hi4]; scalar_tac, ?_, ?_, ?_, by rw [hnx, b0]⟩
    · simp only [WC, hnx, hi4]
    · intro e he; simpa [WC, hnx, hi4] using he
    · unfold Continues; right
      refine ⟨rfl, by omega, by omega, by rw [hi4]; omega, by rw [w2]; exact ho, by rw [w2]; exact hm,
        by rw [b0]; exact hn⟩
  simp only [hh, ha, ↓reduceIte] at hcw
  simp only [Bool.and_eq_true, decide_eq_true_eq, hh, ha, ↓reduceIte]
  step as ⟨length, hlen⟩
  step as ⟨bm, hbm⟩
  have lv : length.val = bd.end.val - at'.val - 8 := by rw [hlen, hi]
  simp only [hbm, lv]
  have Bl : be16 (wire p.val) (at'.val + 2) < 65536 := by
    rw [be16_eq]; have := byteAt_lt (wire p.val) (at'.val + 2)
    have := byteAt_lt (wire p.val) (at'.val + 2 + 1); omega
  have hpl : bd.payload.val ≤ 65535 := by omega
  by_cases hmis : be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ ¬ (bd.end.val - at'.val - 8) % 8 = 0
  · simp only [hmis, not_false_eq_true, and_self, ↓reduceIte, WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]
    obtain ⟨hm1, hm2⟩ := hmis
    simp [Refuses, spec6, hm1, hm2]
  simp only [hmis, ↓reduceIte]
  have hfine : be16 (wire p.val) (at'.val + 2) % 2 = 1 → (bd.end.val - at'.val - 8) % 8 = 0 := by
    intro h; by_contra h'; exact hmis ⟨h, h'⟩
  rw [k_header]
  step as ⟨before, hbv⟩
  have bl : before.val ≤ 65575 := by rw [hbv]; omega
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have i6v : i6.val = (at'.val - 40) +
      8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) := by
    rw [hi6, hi5, hi4, hbv, ov, lv]
  split
  · rename_i hbig
    have big : (at'.val - 40) +
        8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) > 65535 := by
      rw [← i6v]; scalar_tac
    simp only [WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]
    simp only [big, ↓reduceIte]
    simp [Refuses, spec6, hi1]
  rename_i hsmall
  have small : ¬ (at'.val - 40) +
      8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) > 65535 := by
    rw [← i6v]; scalar_tac
  simp only [small, ↓reduceIte] at hcw
  step as ⟨i7, hi7⟩
  have hlen := len_lt_u64 p
  step with chain_complete_spec inst cfg hrep p nx i7 bd.end (by scalar_tac) hE
    (by scalar_tac) as ⟨b1, hb1⟩
  rw [hi7, hnx] at hb1
  have hcc : chainComplete cfg (byteAt (wire p.val) at'.val) (seg (wire p.val) (at'.val + 8) bd.end.val) = b1 :=
    hb1.symm
  rw [hcc] at hcw
  split
  · rename_i hffi
    simp only [WP.spec_ok, StepRel, RefusedRel]
    rw [← hcw]
    refine ⟨Or.inl ?_, by simp [spec6], by simp [spec6]⟩
    split <;> simp [spec6, hffi]
  rename_i hok
  simp only [WP.spec_ok, StepRel, RefusedRel]
  rw [← hcw]
  have e1 : ¬ (be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ (bd.end.val - at'.val - 8) % 8 ≠ 0) := by
    intro ⟨h1, h2⟩; exact h2 (hfine h1)
  simp [e1, tailSpec]

/-- An Authentication Header. -/
theorem ah_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' ⦃ s => StepRel cfg most p bd (WC cfg p bd nhAuth nhPos first at'.val) nhAuth first at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhAuth nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment,
    nhAuth, ↓reduceIte, false_and, or_self] at hcw
  unfold ipv6.ah
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h12
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [ahMeaning, this, spec6])
  rename_i h12
  have l12 : (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 hE' (by omega)
  have b4 := be32_segk (wire p.val) at'.val bd.end.val 4 hE' (by omega)
  rw [k_ah]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step with extsize_spec as ⟨sz, hsz⟩
  step with ahmis_eq as ⟨m, hm⟩
  have szv : sz.val = (byteAt (seg (wire p.val) at'.val bd.end.val) 1 + 2) * 4 := by
    rw [hsz, b1, hl1, hi1]; simp [extSize, nhFragment, nhAuth]
  have k51 : (51#u8 : U8).val = 51 := rfl
  split
  · rename_i hmis
    rw [hm] at hmis
    have : sz.val < 12 ∨ sz.val % 8 ≠ 0 := by simpa [k51] using hmis
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    have hn : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = false := by
      simp only [ahMeaning, ← szv]
      rcases this with h | h
      · simp [show ¬ sz.val ≥ 12 by omega]
      · simp [h]
    simp [hn, spec6]
  rename_i hok
  rw [hm] at hok
  have hal : 12 ≤ sz.val ∧ sz.val % 8 = 0 := by
    simp [k51] at hok; omega
  split
  · rename_i hbig
    have : ¬ sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, ← szv, this, spec6]
  rename_i hfit
  have fit : sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  rw [hi3, ← b4] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 4 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, this, spec6]
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 4 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
  have hs : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp only [ahMeaning, ← szv]
    simp [l12, hal.1, fit, this, hal.2]
  simp [hs, tailSpec, nhAuth]

/-- An ESP header. -/
theorem esp_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' ⦃ s => StepRel cfg most p bd (WC cfg p bd 50 nhPos first at'.val) 50 first at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd 50 nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment,
    nhAuth, ↓reduceIte, false_and, or_self] at hcw
  unfold ipv6.esp
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h8
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h8
  have l8 : (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
  have b0 := be32_segk (wire p.val) at'.val bd.end.val 0 hE' (by omega)
  simp only [Nat.add_zero] at b0
  step with be32_spec p at' (by scalar_tac) as ⟨spi, hspi⟩
  rw [← b0] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 0 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 0 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel, RefusedRel]; rw [← hcw]
  have hs : (espMeaning (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp [espMeaning, l8, this]
  simp [hs, tailSpec, k_esp]

include hrep hup hmost in
/-- One step of the walk is one step of `walkChain`. -/
theorem step_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepRel cfg most p bd (WC cfg p bd next.val field.val first at'.val) next.val first at'.val s ⦄ := by
  unfold ipv6.step
  rw [k_nonext, k_hbh, k_dest, k_routing, k_frag, k_ah, k_esp]
  have nb := bits_lt next
  split
  · rename_i h
    have k : next.val = 59 := by rw [h]; rfl
    simp only [WP.spec_ok, StepRel, RefusedRel, WC]
    rw [walkChain]; simp [nhNoNext, k, tailSpec]
  rename_i n59
  have n59' : next.val ≠ 59 := fun e => n59 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨h0, hf⟩ := h
    have k : next.val = 0 := by rw [h0]; rfl
    simp only [WP.spec_ok, StepRel, RefusedRel, WC]
    rw [walkChain]
    exact refuses_one _ _ (by simp [spec6]) (by simp [nhNoNext, nhHopByHop, k, hf, spec6])
  rename_i hnot
  have hf : next.val = 0 → first = true := by
    intro k; by_contra hf
    apply hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨UScalar.eq_of_val_eq (by rw [k]; rfl), by simpa using hf⟩
  split
  · rename_i hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    have hx' : next.val = 0 ∨ next.val = 60 ∨ next.val = 43 := by
      rcases hx with (h | h) | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [h]; rfl
    exact ext_spec hrep hmost p bd next at' field first hE hpos hx' hf
  rename_i hnx
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnx
  obtain ⟨⟨n0, n60⟩, n43⟩ := hnx
  have n0' : next.val ≠ 0 := fun e => n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n60' : next.val ≠ 60 := fun e => n60 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n43' : next.val ≠ 43 := fun e => n43 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhFragment := by rw [h]; rfl
    rw [k]
    exact frag_spec hrep p bd at' field first hE h40 hpos hend
  rename_i n44
  have n44' : next.val ≠ 44 := fun e => n44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhAuth := by rw [h]; rfl
    rw [k]
    exact ah_spec p bd at' field.val first hE hpos
  rename_i n51
  have n51' : next.val ≠ 51 := fun e => n51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = 50 := by rw [h]; rfl
    rw [k]
    exact esp_spec p bd at' field.val first hE hpos
  rename_i n50
  have n50' : next.val ≠ 50 := fun e => n50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [WP.spec_ok, StepRel, RefusedRel, WC]
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, n59', n0', n60', n43', n44',
    n51', n50', tailSpec, hup]

theorem refuses_next {cw cw' : ChainWalk} {x : Ipv6Error} (hres : cw'.result = cw.result)
    (hsoft : ∀ e ∈ cw'.soft, e ∈ cw.soft) (h : Refuses cw' x) : Refuses cw x := by
  obtain ⟨hr, hn⟩ := h
  refine ⟨?_, hn⟩
  rcases hr with h | ⟨es, h1, h2⟩
  · exact Or.inl (hsoft _ h)
  · exact Or.inr ⟨es, by rw [← hres, h1], h2⟩

/-- A refusal after a step on is a refusal of the walk from before it. -/
theorem refusedRel_next (p : Slice U8) (bd : ipv6.Bounds) (nh nhPos : Nat) (first : Bool) (pos : Nat)
    (n' : U8) (a' f' : Usize) (e : ipv6.Error)
    (hrel : StepRel cfg most p bd (WC cfg p bd nh nhPos first pos) nh first pos (.Next n' a' f'))
    (h : RefusedRel cfg most p bd (WC cfg p bd n'.val f'.val false a'.val) n'.val false a'.val e) :
    RefusedRel cfg most p bd (WC cfg p bd nh nhPos first pos) nh first pos e := by
  simp only [StepRel] at hrel
  obtain ⟨hlt, hle', hres, hsoft, hcont, hn⟩ := hrel
  cases e with
  | OptionLimit q =>
    simp only [RefusedRel] at h ⊢
    refine Limited.next (size := a'.val - pos) hcont ?_
    rw [← hn, show pos + (a'.val - pos) = a'.val by omega, seg_drop,
      show pos + (a'.val - pos) = a'.val by omega]
    exact h
  | _ => simp only [RefusedRel] at h ⊢; exact refuses_next hres hsoft h

include hrep hup hmost in
/-- The walk's loop: each step after the first is `walkChain`'s next. -/
theorem loop_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nh nhPos : Nat) (first : Bool) (pos : Nat) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - pos ≤ n → 40 ≤ pos → pos ≤ bd.end.val →
      StepRel cfg most p bd (WC cfg p bd nh nhPos first pos) nh first pos going →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .Next _ _ _ => False
        | .End t => (WC cfg p bd nh nhPos first pos).result = .ok (tailSpec t)
        | .Refused e => RefusedRel cfg most p bd (WC cfg p bd nh nhPos first pos) nh first pos e ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
  | succ n ih =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      have hrel' := hrel
      simp only [StepRel] at hrel
      obtain ⟨hlt, hle', hres, hsoft, -, -⟩ := hrel
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_spec hrep hup hmost p bd n' a' f' false hE (by omega) hle' hend)
      intro g hg
      have := ih g n'.val f'.val false a'.val n' a' f' false (by omega) (by omega) hle' hg
      apply WP.spec_mono this
      intro r hr
      split
      · rename_i heq; rw [heq] at hr; exact hr
      · rename_i t heq; rw [heq] at hr; simp only at hr; rw [← hres, hr]
      · rename_i e heq; rw [heq] at hr; simp only at hr
        exact refusedRel_next p bd nh nhPos first pos n' a' f' e hrel' hr
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel

include hrep hup hmost in
/-- The walk over the headers after the fixed header is `walkChain` from the
IPv6 header's Next Header. -/
theorem walk_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, _) => (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).result = .ok (tailSpec t)
      | .Err e => RefusedRel cfg most p bd (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40)
          (byteAt (wire p.val) 6) true 40 e ⦄ := by
  unfold ipv6.walk
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nx, hnx⟩
  rw [k_header]
  apply WP.spec_bind (step_spec hrep hup hmost p bd nx 40#usize 6#usize true hE (by simp) (by simpa using h40) hend)
  intro g hg
  have := loop_spec hrep hup hmost p bd hE hend (bd.end.val - 40) g nx.val 6 true 40 nx 40#usize 6#usize true
    (by omega) (le_refl _) h40 (by simpa using hg)
  apply WP.spec_bind this
  intro r hr
  obtain ⟨fld, g1⟩ := r
  simp only at hr
  rw [hnx] at hr
  cases g1 with
  | Next _ _ _ => exact hr.elim
  | End t => simpa using hr
  | Refused e => simpa using hr

/-! ## The whole packet -/

theorem be128_loop_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ∀ k (i : Usize) (value : U128), i.val + k = 16 → value.val < 2 ^ (8 * i.val) →
      ipv6.be128_loop p at' value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (wire p.val) (at'.val + (i.val + j)))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : ¬ i < 16#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : i < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨s0, hs0, _⟩
    step as ⟨j, hj⟩
    step with idx_spec p j (by scalar_tac) as ⟨x, hx⟩
    step as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    have xl := bits_lt x
    have u : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    have hv' : value.val < 2 ^ 120 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, u, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      rw [hv1, UScalar.val_or, sv, hc, U8.cast_U128_val_eq]
      exact lor_eq_add _ _ 8 (by simp) (by omega)
    have := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono this
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hj, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc j
    rw [Nat.add_assoc i.val 1 j, Nat.add_comm 1 j]

theorem be128_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ipv6.be128 p at' ⦃ v => v.val = beNat (wire p.val) at'.val 16 ⦄ := by
  unfold ipv6.be128
  apply WP.spec_mono (be128_loop_spec p at' h 16 0#usize 0#u128 rfl (by simp))
  intro r hr
  rw [hr]
  simp [beNat]

theorem valid_none_iff (b : Bytes) (h : v6PayloadLength b = 0) :
    v6ValidJumboField b = none ↔ v6PacketPayloadLength b ≤ 65535 := by
  unfold v6PacketPayloadLength
  simp only [h, ↓reduceIte]
  unfold v6ValidJumboField
  cases v6JumboField b with
  | none => simp [Option.filter]
  | some j =>
    by_cases hj : 65535 < j.2
    · simp [Option.filter, hj]
    · simp [Option.filter, hj]

/-- The packet's errors: a walk that stops for a rule in the headers is an
error of the packet. -/
theorem hasError_of_refuses (b : Bytes) (x : Ipv6Error) (h40 : 40 ≤ b.length)
    (h1 : b.length ≥ 40 + v6PacketPayloadLength b)
    (h2 : v6Version b = 6) (h : Refuses (ipv6Walk cfg b) x) : Ipv6HasError cfg b x := by
  obtain ⟨h, n1, n2⟩ := h
  unfold Ipv6HasError
  split
  · exact absurd rfl n1
  · exact absurd rfl n2
  · exact ⟨h40, h2, Or.inr ⟨h1, h⟩⟩

theorem hasError_of_early (b : Bytes) (x : Ipv6Error) (h40 : 40 ≤ b.length)
    (h2 : v6Version b = 6) (h : v6EarlyHbhError cfg b = some x)
    (n1 : x ≠ .truncated) (n2 : x ≠ .badVersion) : Ipv6HasError cfg b x := by
  unfold Ipv6HasError
  split
  · exact absurd rfl n1
  · exact absurd rfl n2
  · exact ⟨h40, h2, Or.inl h⟩

/-- A refusal of `missing_jumbo`: the rule the walk breaks, or the limit the
Hop-by-Hop options are over. -/
def MissingRel (cfg : Ipv6Config) (most : Bool → Usize) (b : Bytes) (e : ipv6.Error) : Prop :=
  (∀ x, spec6 e = some x → Refuses (ipv6Walk cfg b) x) ∧
  (∀ q : Usize, e = .OptionLimit q → b.length ≥ 48 + 8 * byteAt b 41 ∧
    walkLinux cfg true 0 (most true).val 42 0 0 (slice b 42 (6 + 8 * byteAt b 41)) = .limit q.val)

theorem missingRel_rfc {most : Bool → Usize} {b : Bytes} {e : ipv6.Error} {x : Ipv6Error}
    (h : spec6 e = some x) (H : Refuses (ipv6Walk cfg b) x) : MissingRel cfg most b e := by
  refine ⟨fun y hy => ?_, fun q hq => ?_⟩
  · rw [h] at hy; cases hy; exact H
  · subst hq; simp [spec6] at h

include hrep hmost in
/-- A zero Payload Length with Hop-by-Hop Options first and no valid Jumbo
Payload option: the error of its options, or the missing option. -/
theorem missing_jumbo_spec (p : Slice U8) (h40 : 40 ≤ p.length)
    (hpl0 : v6PayloadLength (wire p.val) = 0) (hnh : v6NextHeader (wire p.val) = 0)
    (hv : v6ValidJumboField (wire p.val) = none) :
    ipv6.missing_jumbo inst p ⦃ e => MissingRel cfg most (wire p.val) e ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  obtain ⟨cw, hcw0⟩ : ∃ cw, ipv6Walk cfg (wire p.val) = cw := ⟨_, rfl⟩
  have hcw := hcw0
  unfold ipv6Walk at hcw
  simp only [hpl0, hnh, nhHopByHop, hv, and_self, ↓reduceIte] at hcw
  unfold ipv6.missing_jumbo
  rw [k_header]
  step as ⟨i1, hi1⟩
  split
  · rename_i hs
    have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
      have : p.length < 48 := by scalar_tac
      omega
    simp only [this, ↓reduceIte] at hcw
    rw [WP.spec_ok]
    refine missingRel_rfc rfl ?_
    rw [hcw0, ← hcw]; exact refuses_one _ _ (by simp) (by simp)
  rename_i hs
  step as ⟨i2, hi2⟩
  step with idx_spec p i2 (by scalar_tac) as ⟨l41, hl41⟩
  step as ⟨c, hc⟩
  step as ⟨i5, hi5⟩
  step as ⟨e, he⟩
  have ev : e.val = 48 + 8 * byteAt (wire p.val) 41 := by
    rw [he, hi5, hc, U8.cast_Usize_val_eq, hl41, hi2, hi1]
  split
  · rename_i hs2
    have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
      have : p.length < e.val := by scalar_tac
      omega
    simp only [this, ↓reduceIte] at hcw
    rw [WP.spec_ok]
    refine missingRel_rfc rfl ?_
    rw [hcw0, ← hcw]; exact refuses_one _ _ (by simp) (by simp)
  rename_i hs2
  have hfit : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
    have : e.val ≤ p.length := by scalar_tac
    omega
  simp only [hfit, ↓reduceIte] at hcw
  have hsl : slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) = seg (wire p.val) 42 e.val := by
    rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = e.val by omega]
  rw [hsl] at hcw
  step as ⟨i7, hi7⟩
  unfold ipv6.options
  simp only [bind_ok, hmost]
  have h := options_loop_spec hrep p e 0#usize true (most true) (by scalar_tac) (e.val - i7.val) i7
    0#usize 0#usize (le_refl _) (by scalar_tac) (by simp) (by simp [paddingMax])
  apply WP.spec_bind h
  intro r hr
  have hw := walkLinux_walkOptions (cfg := cfg) true 40 0 (most true).val (e.val - 42) 42 0 0
    (seg (wire p.val) 42 e.val) (by rw [seg_length _ _ _ (by omega)])
  have hn := wo_ne (cfg := cfg) true 40 0 (e.val - 42) 42 (seg (wire p.val) 42 e.val)
    (by rw [seg_length _ _ _ (by omega)])
  rw [hi7] at hr
  simp only [show (0#usize : Usize).val = 0 from rfl] at hr
  cases r with
  | Ok u =>
    simp only [OptRel] at hr
    rw [hr] at hw
    simp only at hw
    simp only [hw] at hcw
    simp only [WP.spec_ok]
    refine missingRel_rfc rfl ?_
    rw [hcw0, ← hcw]; exact refuses_one _ _ (by simp) (by simp)
  | Err x =>
    simp only [OptRel] at hr
    rw [hr] at hw
    simp only [WP.spec_ok]
    cases hx : errOut x with
    | pass => cases x <;> simp [errOut] at hx
    | rfc y =>
      simp only [hx] at hw
      rw [hw] at hcw hn
      refine missingRel_rfc (errOut_rfc hx) ?_
      rw [hcw0, ← hcw]
      exact refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl
    | limit q =>
      obtain ⟨q', rfl, hq⟩ := errOut_limit hx
      refine ⟨fun y hy => by simp [spec6] at hy, fun q'' hq'' => ?_⟩
      cases hq''
      refine ⟨hfit, ?_⟩
      rw [hsl, hq]
      exact hr.trans hx

theorem walk_eq (b : Bytes)
    (h : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none)) :
    ipv6Walk cfg b = walkChain cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
      (v6PayloadLength b) := by
  unfold ipv6Walk; simp only [h, ↓reduceIte]

include hrep hup hmost in
/-- The tail of `ipv6.decode` after early Hop-by-Hop option checking passed. -/
theorem decode_tail_spec (p : Slice U8) (base : Usize) (nh : U8)
    (h40' : 40 ≤ p.length) (v6 : v6Version (wire p.val) = 6)
    (bv : base.val = v6PayloadLength (wire p.val))
    (nv : nh.val = v6NextHeader (wire p.val))
    (hearly : v6EarlyHbhError cfg (wire p.val) = none) :
    ((do
      let payload ← ipv6.payload_length p base
      let i13 := Slice.len p
      let i14 ← i13 - ipv6.HEADER
      if i14 < payload
      then ok (core.result.Result.Err ipv6.Error.Truncated)
      else
        if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
        then let e ← ipv6.missing_jumbo inst p
             ok (core.result.Result.Err e)
        else
          let i15 ← ipv6.HEADER + payload
          let r1 ← ipv6.walk inst p { «end» := i15, payload, base }
          match r1 with
          | core.result.Result.Ok p1 =>
            let (tail, field) := p1
            let i16 ← ipv6.be128 p 8#usize
            let i17 ← ipv6.be128 p 24#usize
            ok (core.result.Result.Ok
              ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
          | core.result.Result.Err error => ok (core.result.Result.Err error)) :
      Result (core.result.Result ipv6.Packet ipv6.Error))
    ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none
      | .Err e => Refusal6 cfg (fun b => (most b).val) (wire p.val) e ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  rw [k_header, k_hbh, k_pmax]
  step with payload_length_spec p base h40' bv as ⟨payload, hpay⟩
  step as ⟨i14, hi14⟩
  split
  · rename_i ht
    have : (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) := by
      rw [hb, ← hpay]; scalar_tac
    simp only [WP.spec_ok, Refusal6, Ipv6HasError]
    exact Or.inr ⟨v6, hearly, this⟩
  rename_i ht
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := by
    rw [hb, ← hpay]; scalar_tac
  split
  · rename_i hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hb0, h6⟩, hp⟩ := hj
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = 0 := by rw [← nv, h6]; rfl
    have hvj : v6ValidJumboField (wire p.val) = none := by
      rw [valid_none_iff _ pl0, ← hpay]; scalar_tac
    apply WP.spec_bind (missing_jumbo_spec hrep hmost p h40' pl0 nh0 hvj)
    intro e he
    simp only [WP.spec_ok]
    obtain ⟨he1, he2⟩ := he
    cases e with
    | OptionLimit q =>
      obtain ⟨hl, hw⟩ := he2 q rfl
      simp only [Refusal6, Ipv6OptionLimited]
      exact ⟨by rw [hb]; exact h40', v6, Or.inl ⟨pl0, nh0, hl, hw⟩⟩
    | _ => exact refusal6_of rfl (hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 (he1 _ rfl))
  rename_i hj
  have hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro ⟨a, c, d⟩
    apply hj
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, a]; rfl), UScalar.eq_of_val_eq (by rw [nv, c]; rfl)⟩, ?_⟩
    have := (valid_none_iff _ a).mp d
    rw [← hpay] at this; scalar_tac
  step as ⟨i7, hi7⟩
  have weq : WC cfg p { «end» := i7, payload := payload, base := base } (byteAt (wire p.val) 6) 6 true 40 =
      ipv6Walk cfg (wire p.val) := by
    rw [walk_eq _ hnot]
    unfold WC v6Payload
    simp only [hpay, hi7, bv, slice_seg]
    congr
  apply WP.spec_bind (walk_spec hrep hup hmost p { «end» := i7, payload := payload, base := base }
    (by rw [hi7]; scalar_tac) (by rw [hi7]; omega) (by rw [hi7]))
  intro r hr
  rw [weq] at hr
  cases r with
  | Ok tf =>
    obtain ⟨t, fld⟩ := tf
    simp only at hr
    step with be128_spec p 8#usize (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega) as ⟨s8, hs8⟩
    step with be128_spec p 24#usize (by simp only [show (24#usize : Usize).val = 24 from rfl]; omega) as ⟨d24, hd24⟩
    exact ⟨hr, by omega, hfit, v6, by rw [hi7, hpay], hs8, hd24, hearly⟩
  | Err e =>
    simp only at hr
    simp only [WP.spec_ok]
    cases e with
    | OptionLimit q =>
      simp only [RefusedRel] at hr
      simp only [Refusal6, Ipv6OptionLimited]
      refine ⟨by rw [hb]; exact h40', v6, Or.inr ⟨hfit, hnot, ?_⟩⟩
      have e1 : v6Payload (wire p.val) = seg (wire p.val) 40 i7.val := by
        unfold v6Payload; rw [slice_seg, hi7, hpay]
      rw [e1, ← hpay, ← bv]
      exact hr
    | _ => exact refusal6_of rfl (hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 (refusedRel_rfc rfl hr))

include hrep hup hmost in
/-- `decode` against `ipv6Walk` and `ipv6Meaning`, in the package's own
terms. -/
theorem decode_spec (p : Slice U8) :
    ipv6.decode inst p ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none
      | .Err e => Refusal6 cfg (fun b => (most b).val) (wire p.val) e ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.decode
  simp only []
  split
  · rename_i h
    rw [k_header] at h
    have : (wire p.val).length < 40 := by rw [hb]; scalar_tac
    simp only [WP.spec_ok, Refusal6, Ipv6HasError]; exact Or.inl this
  rename_i h40
  rw [k_header] at h40
  have h40' : 40 ≤ p.length := by scalar_tac
  step with idx_spec p 0#usize (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega) as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have vv : i2.val = v6Version (wire p.val) := by
    rw [hi2, Nat.shiftRight_eq_div_pow, hi1]; rfl
  split
  · rename_i hv
    have : v6Version (wire p.val) ≠ 6 := by rw [← vv]; simpa using hv
    simp only [WP.spec_ok, Refusal6, Ipv6HasError]
    exact ⟨by rw [hb]; omega, this⟩
  rename_i hv
  have v6 : v6Version (wire p.val) = 6 := by rw [← vv]; simpa using hv
  step with be16_spec p 4#usize (by scalar_tac) as ⟨i3, hi3⟩
  step as ⟨base, hbase⟩
  have bv : base.val = v6PayloadLength (wire p.val) := by
    rw [hbase, U16.cast_Usize_val_eq, hi3]; rfl
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨i4, hi4⟩
  have nv : i4.val = v6NextHeader (wire p.val) := hi4
  have h48 : ipv6.HEADER + 8#usize = ok 48#usize := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 8#usize) (by rw [k_header]; scalar_tac))
    have : v = 48#usize := UScalar.eq_of_val_eq (by rw [hvv, k_header]; rfl)
    rw [hv, this]
  rw [h48]; simp only [bind_ok]
  split
  · rename_i hcand
    simp only [Bool.and_eq_true, decide_eq_true_eq, k_hbh] at hcand
    obtain ⟨⟨hb0, hnh0⟩, hge48⟩ := hcand
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = nhHopByHop := by rw [← nv, hnh0]; rfl
    have h41 : ipv6.HEADER + 1#usize = ok 41#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 1#usize) (by rw [k_header]; scalar_tac))
      have : v = 41#usize := UScalar.eq_of_val_eq (by rw [hvv, k_header]; rfl)
      rw [hv, this]
    rw [h41]; simp only [bind_ok]
    step with idx_spec p 41#usize (by scalar_tac) as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨hbh_end, hhbh⟩
    have hev : hbh_end.val = 48 + 8 * byteAt (wire p.val) 41 := by
      rw [hhbh, hi10, hi9, U8.cast_Usize_val_eq, hi8]
    split
    · rename_i hge
      have hfitH : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have h42 : ipv6.HEADER + 2#usize = ok 42#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 2#usize) (by rw [k_header]; scalar_tac))
        have : v = 42#usize := UScalar.eq_of_val_eq (by rw [hvv, k_header]; rfl)
        rw [hv, this]
      rw [h42]; simp only [bind_ok]
      unfold ipv6.options
      simp only [bind_ok, hmost]
      have hopt := options_loop_spec hrep p hbh_end 0#usize true (most true) (by scalar_tac)
        (hbh_end.val - 42) 42#usize 0#usize 0#usize (by simp) (by show 42 ≤ hbh_end.val; omega) (by simp)
        (by simp [paddingMax])
      apply WP.spec_bind hopt
      intro r hr
      have hseg : seg (wire p.val) 42 hbh_end.val = slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
        rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = hbh_end.val by omega]
      have hearly_eq : v6EarlyHbhError cfg (wire p.val) =
          (walkOptions cfg true 40 0 42 (seg (wire p.val) 42 hbh_end.val)).stop := by
        unfold v6EarlyHbhError
        simp only [pl0, nh0, hfitH, and_self, ↓reduceIte, hseg]
      have hw := walkLinux_walkOptions (cfg := cfg) true 40 0 (most true).val (hbh_end.val - 42) 42 0 0
        (seg (wire p.val) 42 hbh_end.val) (by rw [seg_length _ _ _ (by omega)])
      simp only [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
      cases r with
      | Ok _ =>
        simp only [OptRel] at hr
        rw [hr] at hw
        simp only at hw
        rw [hw] at hearly_eq
        exact decode_tail_spec hrep hup hmost p base i4 h40' v6 bv nv hearly_eq
      | Err e =>
        simp only [OptRel] at hr
        rw [hr] at hw
        simp only [WP.spec_ok]
        cases hx : errOut e with
        | pass => cases e <;> simp [errOut] at hx
        | rfc y =>
          simp only [hx] at hw
          rw [hw] at hearly_eq
          have hn := wo_ne (cfg := cfg) true 40 0 (hbh_end.val - 42) 42 (seg (wire p.val) 42 hbh_end.val)
            (by rw [seg_length _ _ _ (by omega)])
          rw [hw] at hn
          exact refusal6_of (errOut_rfc hx) (hasError_of_early _ _ (by rw [hb]; exact h40') v6 hearly_eq
            (fun h => hn.1 (by rw [h])) (fun h => hn.2 (by rw [h])))
        | limit q =>
          obtain ⟨q', rfl, hq⟩ := errOut_limit hx
          simp only [Refusal6, Ipv6OptionLimited]
          refine ⟨by rw [hb]; exact h40', v6, Or.inl ⟨pl0, nh0, hfitH, ?_⟩⟩
          rw [← hseg, hq]
          exact hr.trans hx
    · rename_i hlt
      have hshort : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
        unfold v6EarlyHbhError
        exact ite_eq_right_of_eq_false _ _ (eq_false fun hc => hshort hc.2.2)
      exact decode_tail_spec hrep hup hmost p base i4 h40' v6 bv nv hearly
  · rename_i hnocand
    have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
      unfold v6EarlyHbhError
      split
      · rename_i hc
        exfalso
        apply hnocand
        simp only [Bool.and_eq_true, decide_eq_true_eq, k_hbh]
        refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, hc.1]; rfl),
          UScalar.eq_of_val_eq (by rw [nv, hc.2.1]; rfl)⟩, ?_⟩
        have : 48 ≤ p.length := by rw [← hb]; omega
        scalar_tac
      · rfl
    exact decode_tail_spec hrep hup hmost p base i4 h40' v6 bv nv hearly

theorem k_omax : ipv6.OPTIONS_MAX = 8#usize := by unfold ipv6.OPTIONS_MAX; rfl

/-- The receiver takes at most eight options other than padding in a header
(`OPTIONS_MAX`, Linux's `max_hbh_opts_number` and `max_dst_opts_number`). -/
theorem receiver_most :
    ∀ b, ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes.options_max b = ok ((fun _ => 8#usize) b) := by
  intro b
  simp [ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes,
    ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes.options_max, k_omax]

/-- **The IPv6 packet over a slice.** `ipv6::decode` over the octets the link
hands up, for a node that recognizes no option beyond Pad1, PadN, Router
Alert and Jumbo Payload and hands every upper-layer protocol to its caller:
it refuses only a packet that breaks a rule of RFC 8200 sections 3 and 4
(RFC 2675, RFC 4302, RFC 4303, RFC 7112 for the headers they define), naming
that rule (`Ipv6HasError`: a packet cut short, a version other than 6, and
each error `ipv6Walk` stops at or records), or an options header it reaches
that is over Linux's limits, at the option at fault (`Ipv6OptionLimited`:
more than eight options other than padding, a run of more than seven octets
of padding, or PadN data not zero); and it accepts a packet only with its
meaning (`ipv6Meaning`), where the walk over its headers ends, the end of its
payload (a jumbogram's from its Jumbo Payload option) and its addresses. -/
theorem ipv6_packet_decode (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      match r with
      | .Ok k =>
        ∃ m, ipv6Meaning ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) = some m ∧
          m.tail = (match k.tail with
            | .Upper pr a => .upper pr.val a.val
            | .Ipsec pr a => .ipsec pr.val a.val
            | .NoNext a => .noNext a.val
            | .Fragment a => .fragmentData (a.val + 8)) ∧
          k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val)
      | .Err e =>
        match e with
        | .OptionLimit q =>
          Ipv6OptionLimited ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (fun _ => 8) (wire p.val) q.val
        | .Truncated => Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .truncated
        | .BadVersion => Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .badVersion
        | .ExtOverrun q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.extOverrun q.val)
        | .OptionOverrun q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.optionOverrun q.val)
        | .OptionUnrecognized q a =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val)
            (.optionUnrecognized q.val a.val)
        | .HopByHopMisplaced q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.hopByHopMisplaced q.val)
        | .RoutingUnrecognized q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.routingUnrecognized q.val)
        | .FragmentMisaligned =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .fragmentMisaligned
        | .FragmentTooLong q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.fragmentTooLong q.val)
        | .FirstFragmentIncomplete =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .firstFragmentIncomplete
        | .IpsecMalformed q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.ipsecMalformed q.val)
        | .JumboMalformed q =>
          Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.jumboMalformed q.val) ⦄ := by
  apply WP.spec_mono (decode_spec receiver_represents receiver_upper receiver_most p)
  intro r hr
  cases r with
  | Ok k =>
    obtain ⟨hres, h40, hfit, v6, he, hs, hd, -⟩ := hr
    have hc : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := ⟨h40, hfit, v6⟩
    unfold ipv6Meaning
    simp only [hc, and_self, ↓reduceIte]
    change ∃ m, (match (ipv6Walk C (wire p.val)).result with
      | .ok tail => some _
      | .error _ => none) = some m ∧ _
    rw [hres]
    refine ⟨_, rfl, ?_, he, hs, hd⟩
    rcases k with ⟨ke, kt, kf, ks, kd⟩
    cases kt <;> rfl
  | Err e =>
    cases e with
    | OptionLimit q =>
      have h8 : (8#usize : Usize).val = 8 := rfl
      simp only [Refusal6, h8] at hr
      exact hr
    | _ => exact hr

end Ipv6Walk
