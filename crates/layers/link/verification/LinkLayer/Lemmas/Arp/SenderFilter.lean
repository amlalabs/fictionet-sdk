import LinkLayer.Effect.Arp
import Link.Spec.HostRules

/-! # The sender test of `Link::arp` is rfc/link's sender filter

`arpSenderUnusable` (the test `Link::arp` makes on the sender hardware
address) answers what rfc/link's `Arp.invalidSenderHw` answers for the
station's own address and the sender's (call 8, rfc/link DEVIATIONS.md):
a group address, all zero, or the station's own. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerArp

private theorem ofWire_toNat (a : U8) : (_root_.Link.ofWire a).toNat = a.val := rfl

private theorem ofWire_eq_iff (x y : U8) : _root_.Link.ofWire x = _root_.Link.ofWire y ↔ x = y := by
  constructor
  · intro h
    have bits : x.bv = y.bv := congrArg UInt8.toBitVec h
    cases x
    cases y
    cases bits
    rfl
  · intro h
    rw [h]

private theorem ofWire_beq (x y : U8) :
    (_root_.Link.ofWire x == _root_.Link.ofWire y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ofWire_eq_iff x y

private theorem map_ofWire_beq (l m : List U8) :
    (l.map _root_.Link.ofWire == m.map _root_.Link.ofWire) = (l == m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact List.map_injective_iff.mpr (fun x y e => (ofWire_eq_iff x y).mp e) h
  · intro h
    rw [h]

private theorem group_bit (a : U8) :
    ((a &&& 1#u8) != 0#u8) = ((_root_.Link.ofWire a).toNat % 2 == 1) := by
  have low : (a &&& 1#u8).val = a.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_one_is_mod a.val
  rw [ofWire_toNat]
  rcases Nat.mod_two_eq_zero_or_one a.val with even | odd
  · have zero : (a &&& 1#u8) = 0#u8 := UScalar.eq_of_val_eq (by rw [low, even]; rfl)
    simp [zero, even]
  · have nonzero : (a &&& 1#u8) ≠ 0#u8 := by
      intro e
      have v := congrArg UScalar.val e
      rw [low, odd] at v
      simp at v
    simp [nonzero, odd]

private theorem all_zero (l : List U8) :
    (l.map _root_.Link.ofWire).all (· == (0 : UInt8)) = (l == List.replicate l.length 0#u8) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    have head : (_root_.Link.ofWire x == (0 : UInt8)) = (x == 0#u8) := ofWire_beq x 0#u8
    simp only [List.map_cons, List.all_cons, List.length_cons, List.replicate_succ, List.cons_beq_cons,
      head, ih]

theorem senderUnusable_eq (senderLink own : Std.Array U8 6#usize) :
    LinkEffect.arpSenderUnusable senderLink own =
      _root_.Link.Arp.invalidSenderHw (own.val.map _root_.Link.ofWire)
        (senderLink.val.map _root_.Link.ofWire) := by
  have len : senderLink.val.length = 6 := senderLink.property
  have zeros : (Array.repeat 6#usize 0#u8).val = List.replicate 6 0#u8 := rfl
  simp only [LinkEffect.arpSenderUnusable, zeros]
  generalize senderLink.val = l at len ⊢
  match l, len with
  | a :: rest, len =>
    simp only [_root_.Link.Arp.invalidSenderHw, List.map_cons, List.getElem!_cons_zero]
    rw [show List.replicate 6 0#u8 = List.replicate (a :: rest).length 0#u8 by rw [len],
      ← all_zero, ← List.map_cons, map_ofWire_beq, group_bit]

end LinkLayerArp
