import FictionetLayerUdp
import CodecMeaning.Copy
import UdpDatagram
import Udp.Facts.HostSpec
import UdpLayer.Effect.BoundTo
import UdpLayer.Lemmas.Send
import UdpLayer.Lemmas.Ring
import UdpLayer.Effect.UdpAddresses
import UdpLayer.Top.HostAddress

/-! # Octets and addresses, translated and `rfc/udp`'s

The maps from translated octets and core's addresses to `rfc/udp`'s (`octs`,
`addrOcts`, `same`), with the facts the theorems against `rfc/udp` read
through them: `octs` and `addrOcts` are injective, `bound_to_spec` and
`udp_addresses_spec` read a socket's addresses. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem octs_inj {l l' : List U8} (h : octs l = octs l') : l = l' := by
  have hf : Function.Injective (fun b : U8 => (⟨b.bv⟩ : UInt8)) := by
    intro x y hxy
    have h := congrArg UInt8.toBitVec hxy
    cases x; cases y
    simp_all
  exact List.map_injective_iff.mpr hf h

theorem octs_length (l : List U8) : (octs l).length = l.length := List.length_map ..

theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Core's address, as octets. -/
def addrOcts : fictionet_core.addresses.Address → List UInt8
  | .V4 x => octs x.val
  | .V6 x => octs x.val

theorem array_ext {n : Usize} {x y : Std.Array U8 n} (h : octs x.val = octs y.val) : x = y :=
  Std.Array.ext _ _ (octs_inj h)

theorem addrOcts_inj {x y : fictionet_core.addresses.Address} (h : addrOcts x = addrOcts y) :
    x = y := by
  cases x <;> cases y <;> simp only [addrOcts] at h
  · rw [array_ext h]
  · have := congrArg List.length h; simp at this
  · have := congrArg List.length h; simp at this
  · rw [array_ext h]

theorem to_from_u32 (a : Std.Array U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes, CodecMeaning.u32_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem to_from_u128 (a : Std.Array U8 16#usize) :
    core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u128_to_be_bytes, CodecMeaning.u128_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

/-- Four octets or more, one by one. -/
theorem four_octets {quoted : Slice U8} (long : 4 ≤ quoted.length) :
    ∃ b0 b1 b2 b3 rest, quoted.val = b0 :: b1 :: b2 :: b3 :: rest := by
  have long' : 4 ≤ quoted.val.length := long
  generalize quoted.val = l at long'
  match l, long' with
  | b0 :: b1 :: b2 :: b3 :: rest, _ => exact ⟨b0, b1, b2, b3, rest, rfl⟩

/-- A socket's local address's octets. -/
def localOcts (o : Option fictionet_core.addresses.Address) : Option (List UInt8) :=
  o.map addrOcts

/-- The four octets of an IPv4 address, first to last. -/
structure Octets4 where
  /-- The first octet. -/
  b0 : U8
  /-- The second octet. -/
  b1 : U8
  /-- The third octet. -/
  b2 : U8
  /-- The fourth octet. -/
  b3 : U8

/-- The octets of an IPv4 address. -/
theorem v4_list (x : Std.Array U8 4#usize) : ∃ o : Octets4, x.val = [o.b0, o.b1, o.b2, o.b3] := by
  have hl : x.val.length = 4 := by simp
  match x.val, hl with
  | [b0, b1, b2, b3], _ => exact ⟨{ b0 := b0, b1 := b1, b2 := b2, b3 := b3 }, rfl⟩

/-- `a` holds the octets `o`, and `index_usize` reads each at its place. -/
structure V4Index (a : Std.Array U8 4#usize) (o : Octets4) : Prop where
  /-- `a` is the four octets. -/
  val : a.val = [o.b0, o.b1, o.b2, o.b3]
  /-- Index 0 reads the first. -/
  at0 : Array.index_usize a 0#usize = ok o.b0
  /-- Index 1 reads the second. -/
  at1 : Array.index_usize a 1#usize = ok o.b1
  /-- Index 2 reads the third. -/
  at2 : Array.index_usize a 2#usize = ok o.b2
  /-- Index 3 reads the fourth. -/
  at3 : Array.index_usize a 3#usize = ok o.b3

theorem v4_index (a : Std.Array U8 4#usize) : ∃ o, V4Index a o := by
  have hl : a.val.length = 4 := by simp
  obtain ⟨o, he⟩ := v4_list a
  have ix : ∀ (k : Usize) (h : k.val < 4), Array.index_usize a k = ok (a.val[k.val]'(by omega)) :=
    fun k h => by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Array.index_usize_spec a k (by simp; omega))
      rw [hv, hvv]
  refine ⟨o, { val := he, at0 := ?_, at1 := ?_, at2 := ?_, at3 := ?_ }⟩ <;>
  · rw [ix _ (by decide)]
    simp [he]

theorem u128_from_inj {x y : Std.Array U8 16#usize}
    (h : core.num.U128.from_be_bytes x = core.num.U128.from_be_bytes y) : x = y := by
  have hv := congrArg UScalar.val h
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_from_be_bytes] at hv
  have hx := Wire.beBytes_beNat x.val
  have hy := Wire.beBytes_beNat y.val
  have lx : x.val.length = 16 := by simp
  have ly : y.val.length = 16 := by simp
  rw [lx] at hx
  rw [ly] at hy
  apply Std.Array.ext
  rw [← hx, ← hy, hv]

theorem bound_to_spec (a : Option fictionet_core.addresses.Address)
    (d : fictionet_core.addresses.Address) :
    ∃ b, bound_to a d = ok b ∧ (b = true ↔ (a = none ∨ localOcts a = some (addrOcts d))) := by
  refine ⟨UdpEffect.boundToOf a d, UdpEffect.bound_to_eq a d, ?_⟩
  rcases a with _ | ⟨x⟩ | ⟨x⟩ <;> rcases d with ⟨y⟩ | ⟨y⟩
  · simp [UdpEffect.boundToOf]
  · simp [UdpEffect.boundToOf]
  · obtain ⟨xo, hxi⟩ := v4_index x
    obtain ⟨yo, hyi⟩ := v4_index y
    have hx := hxi.val
    have hy := hyi.val
    simp only [UdpEffect.boundToOf, hx, hy, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
      rw [e0, e1, e2, e3]
    · intro e
      have := octs_inj e
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨e0, e1, e2, e3⟩ := this
      exact ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
  · simp only [UdpEffect.boundToOf, localOcts, addrOcts, Option.map_some, Option.some.injEq,
      reduceCtorEq, false_or, Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · simp only [UdpEffect.boundToOf, localOcts, addrOcts, Option.map_some, Option.some.injEq,
      reduceCtorEq, false_or, Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · simp only [UdpEffect.boundToOf, localOcts, addrOcts, Option.map_some, Option.some.injEq,
      reduceCtorEq, false_or, decide_eq_true_eq]
    exact ⟨fun h => by rw [u128_from_inj h], fun h => by rw [array_ext h]⟩

set_option quotPrecheck false in
/-- The translated addresses are the spec's (as in `UdpDatagram`). -/
scoped notation:max "same " a:max addrs:max =>
  match (generalizing := false) a, addrs with
  | fictionet_proto_udp.datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | fictionet_proto_udp.datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | _, _ => False

theorem udp_addresses_spec (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs)
    (h : SameIp src dst A) : ∃ x, udp_addresses src dst = ok (some x) ∧ same x A := by
  match src, dst, A, h with
  | .V4 s, .V4 d, .v4 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V4 s d, UdpEffect.udp_addresses_v4 s d, hs, hd⟩
  | .V6 s, .V6 d, .v6 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V6 s d, UdpEffect.udp_addresses_v6 s d, hs, hd⟩

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

end UdpLayerRfc
