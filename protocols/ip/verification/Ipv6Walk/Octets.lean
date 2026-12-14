import FictionetProtoIp
import Ip.Facts.ProtoSpec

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

theorem byteAt_seg (b : Bytes) (a e k : Nat) :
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
  simp [seg, List.drop_drop]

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
    have : p.val.length ≤ i.val := by have := h; simp [Slice.len] at this; scalar_tac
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

theorem be32_seg (b : Bytes) (a e : Nat) (h4 : a + 4 ≤ e) :
    be32 (seg b a e) 0 = be32 b a := by
  rw [be32_eq, be32_eq, byteAt_seg _ _ _ _, byteAt_seg _ _ _ _, byteAt_seg _ _ _ _,
    byteAt_seg _ _ _ _]
  simp [show a < e by omega, show a + 1 < e by omega, show a + 2 < e by omega, show a + 3 < e by omega]

end Ipv6Walk
