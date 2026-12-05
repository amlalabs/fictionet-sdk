import FictionetLayerUdp
import CodecMeaning.Copy
import UdpDatagram
import Udp.Facts.HostSpec
import UdpLayer.Lemmas.Send
import UdpLayer.Lemmas.Ring

/-! # Octets and addresses, translated and `rfc/udp`'s

The maps from translated octets and core's addresses to `rfc/udp`'s (`octs`,
`addrOcts`, `same`), with the facts the theorems against `rfc/udp` read
through them: `octs` and `addrOcts` are injective, `bound_to_spec` and
`udp_addresses_spec` read a socket's addresses. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
scoped notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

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

/-- Two translated addresses are the spec's IP addresses: one family, the
same octets. -/
def SameIp : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Udp.IpAddrs →
    Prop
  | .V4 s, .V4 d, .v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | .V6 s, .V6 d, .v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _, _ => False

/-- A socket's local address's octets. -/
def localOcts (o : Option fictionet_core.addresses.Address) : Option (List UInt8) :=
  o.map addrOcts

theorem sameIp_dst {s d : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp s d A) : A.dst = addrOcts d := by
  match s, d, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨_, hd⟩ => exact hd.symm
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨_, hd⟩ => exact hd.symm

theorem v4_index (a : Std.Array U8 4#usize) :
    ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] ∧ Array.index_usize a 0#usize = ok x0 ∧
      Array.index_usize a 1#usize = ok x1 ∧ Array.index_usize a 2#usize = ok x2 ∧
      Array.index_usize a 3#usize = ok x3 := by
  have hl : a.val.length = 4 := by simp
  obtain ⟨x0, x1, x2, x3, he⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    match a.val, hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have ix : ∀ (k : Usize) (h : k.val < 4), Array.index_usize a k = ok (a.val[k.val]'(by omega)) :=
    fun k h => by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Array.index_usize_spec a k (by simp; omega))
      rw [hv, hvv]
  refine ⟨x0, x1, x2, x3, he, ?_, ?_, ?_, ?_⟩ <;>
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
  unfold bound_to
  rcases a with _ | ⟨x⟩ | ⟨x⟩ <;> rcases d with ⟨y⟩ | ⟨y⟩
  · exact ⟨true, rfl, by simp⟩
  · exact ⟨true, rfl, by simp⟩
  · obtain ⟨x0, x1, x2, x3, hx, h0, h1, h2, h3⟩ := v4_index x
    obtain ⟨y0, y1, y2, y3, hy, g0, g1, g2, g3⟩ := v4_index y
    refine ⟨_, by simp only [h0, h1, h2, h3, g0, g1, g2, g3, bind_ok]; rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
      rw [hx, hy, e0, e1, e2, e3]
    · intro e
      have := octs_inj e
      rw [hx, hy] at this
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨e0, e1, e2, e3⟩ := this
      exact ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · refine ⟨_, by simp only [lift, bind_ok]; rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      decide_eq_true_eq]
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
  unfold udp_addresses
  match src, dst, A, h with
  | .V4 s, .V4 d, .v4 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V4 s d, rfl, hs, hd⟩
  | .V6 s, .V6 d, .v6 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V6 s d, rfl, hs, hd⟩

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

end UdpLayerRfc
