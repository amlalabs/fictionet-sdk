import FictionetLayerLink
import CallTime
import Library
import LinkLayer.Effect.Header
import RfcFormLinkStation

/-! # The link's send path against `rfc/link`

`wrap_sends`: on the Ethernet medium, for IP's unit to an IPv4 next hop
that `header` answered for, `wrap` writes the Ethernet header in front of
the unit and leaves the unit as it is, and the frame it makes, padded with
zero octets to the minimum as core's join pads it, is a frame
`Eth.SendsIpv4` allows for that datagram over every RFC 826 table that
holds the link's live cache entries: to the hardware address the table
gives the next hop, to broadcast for the limited or a configured directed
broadcast, or to the group's address (RFC 1112 section 6.4).

The octet facts (`six`, `be16`, the address comparison, `write_header`,
`to_be_bytes`) are adapted from the IP proof helper's `LinkLayerFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkStationSend

theorem getD_eq {α} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem six_spec (b : Slice U8) (a : Usize) (h : a.val + 5 < b.length) :
    six b a ⦃ v => v.val = (b.val.drop a.val).take 6 ⦄ := by
  unfold six
  step*
  simp only [Array.make]
  rw [List.drop_eq_getElem_cons (by scalar_tac), List.drop_eq_getElem_cons (by scalar_tac),
    List.drop_eq_getElem_cons (by scalar_tac), List.drop_eq_getElem_cons (by scalar_tac),
    List.drop_eq_getElem_cons (by scalar_tac), List.drop_eq_getElem_cons (by scalar_tac)]
  simp only [i_post, i2_post, i4_post, i6_post, i8_post, i10_post, i1_post, i3_post, i5_post,
    i7_post, i9_post, Nat.add_assoc, List.take_succ_cons, List.take_zero, Array.from_val]

theorem allM_zip_eq (l1 l2 : List U8) (h : l1.length = l2.length) :
    List.allM (fun (p : U8 × U8) => (ok (decide (p.1 = p.2)) : Result Bool)) (List.zip l1 l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons, List.cons.injEq]
      by_cases hxy : x = y
      · simp only [hxy, decide_true, bind_tc_ok, ↓reduceIte, ih ys h, true_and]
      · simp only [hxy, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, false_and]; rfl

theorem allM_zip_ne (l1 l2 : List U8) (h : l1.length = l2.length) :
    List.allM (fun (p : U8 × U8) => do
        let b ← core.cmp.PartialEqU8.ne p.1 p.2
        ok (decide (¬ b = true))) (List.zip l1 l2) = ok (decide (l1 = l2)) := by
  have hf : (fun (p : U8 × U8) => do
        let b ← core.cmp.PartialEqU8.ne p.1 p.2
        ok (decide (¬ b = true))) = (fun (p : U8 × U8) => (ok (decide (p.1 = p.2)) : Result Bool)) := by
    funext p
    simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
    exact ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
  rw [hf]
  exact allM_zip_eq l1 l2 h

theorem array_eq (a c : Std.Array U8 6#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a c = ok (decide (a.val = c.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have ha := a.property
  have hc := c.property
  simp only [Std.Array.length, ha, hc, ↓reduceIte]
  exact allM_zip_ne a.val c.val (by rw [ha, hc])

theorem array_ne (a c : Std.Array U8 6#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a c = ok (decide (a.val ≠ c.val)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [array_eq]
  simp

theorem cast_of_spec (d : Std.Array U8 6#usize) :
    cast_of d ⦃ c => c = (if d.val = BROADCAST.val then fictionet_interface_packets.LinkCast.Broadcast
      else if (d.val.getD 0 0#u8).val % 2 = 1 then .Multicast else .Unicast) ⦄ := by
  unfold cast_of
  simp only [array_eq]
  split
  · simp_all
  · rename_i hb
    simp only [hb]
    have hd := d.property
    have hand : ∀ x : U8, (x &&& 1#u8).val = x.val % 2 := by
      intro x
      simp only [UScalar.val_and]
      have : (1#u8).val = 2 ^ 1 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    step*
    all_goals
      have h0 : (d.val.getD 0 0#u8) = i := by rw [i_post, getD_eq _ _ _ (by simp [hd])]
      rw [h0]
    · have e := congrArg UScalar.val ‹i1 = 1#u8›
      rw [i1_post, hand] at e
      simp [show i.val % 2 = 1 by simpa using e]
    · have e : ¬ i.val % 2 = 1 := fun h => ‹¬ i1 = 1#u8› (UScalar.eq_of_val_eq (by rw [i1_post, hand]; simpa using h))
      simp [e]

theorem setSlice_eq {α} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  have : min s'.length (s.length - i) = s'.length := by omega
  rw [this, List.take_of_length_le (le_refl _)]

theorem write_header_spec (out : Slice U8) (dst src : Std.Array U8 6#usize) (k : U16) (h : 14 ≤ out.length) :
    write_header out dst src k ⦃ o => o.val = dst.val ++ src.val ++ (core.num.U16.to_be_bytes k).val ++ out.val.drop 14 ⦄ := by
  unfold write_header
  step*
  have hd : dst.val.length = 6 := dst.property
  have hs' : src.val.length = 6 := src.property
  have hk : a.val = (core.num.U16.to_be_bytes k).val := by
    rw [a_post]; simp only [core.num.U16.to_be_bytes, Std.Array.from_val]
  have ha : a.val.length = 2 := a.property
  have ho : 14 ≤ out.val.length := h
  simp only [s6_post2, s5_post, s4_post, s3_post2, s2_post, s1_post, s_post2, s8_post, s7_post,
    Slice.setSlice!, Slice.from_val, Std.Array.val_to_slice]
  rw [setSlice_eq _ _ _ (by simp; omega)]
  rw [setSlice_eq _ _ _ (by simp [hs']; omega)]
  rw [setSlice_eq _ _ _ (by simp [hd]; omega)]
  rw [← hk]
  have hd6 : List.drop 6 dst.val = [] := List.drop_of_length_le (by omega)
  have hs6 : List.drop 6 src.val = [] := List.drop_of_length_le (by omega)
  simp [hd, hs', ha, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]

theorem le16 (b : BitVec 16) : b.toLEBytes = [b.setWidth 8, ((b >>> 8).setWidth 8).setWidth 8] := by
  rw [BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (by decide), BitVec.toLEBytes,
    ite_eq_left_of_eq_true _ _ (by decide), BitVec.toLEBytes, ite_eq_right_of_eq_false _ _ (by decide)]

theorem u8_ext (x y : U8) (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

theorem to_be16 (n : U16) : (core.num.U16.to_be_bytes n).val = Wire.beBytes 2 n.val := by
  simp only [core.num.U16.to_be_bytes, Std.Array.from_val]
  rw [BitVec.toBEBytes, le16]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, Wire.beBytes, List.cons.injEq, and_true]
  constructor <;> apply u8_ext
  all_goals
    rw [Wire.byte_val]
    have hv : n.val = n.bv.toNat := rfl
    have hb := n.bv.isLt
    show (BitVec.setWidth 8 _).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv]
    omega

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

section Memory

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

/-- The address kept at place `j` of the cache `v`, resolved or not; none for an
empty place. -/
def addrAt (v : Slice Neighbour) (j : Nat) : Option U32 :=
  (v.val[j]?).bind fun n => match n.kept with
    | .Empty => none
    | _ => some n.address

private theorem neighbour_matches_spec (n : Neighbour) (addr : U32) :
    neighbour_matches n addr = ok (match n.kept with
      | .Empty => false
      | .Unresolved => decide (n.address = addr)
      | .Resolved => decide (n.address = addr)) := by
  unfold neighbour_matches
  cases n.kept <;> simp [Std.bind_ok]

theorem place_of_loop0_spec (used : Usize) (v : Slice Neighbour) (addr : U32) (a : Usize)
    (hused : used.val ≤ v.length) (ha : a.val ≤ used.val)
    (before : ∀ j, j < a.val → addrAt v j ≠ some addr) :
    Link.place_of_loop0 used addr v a ⦃ k =>
      (k.val < used.val ∧ addrAt v k.val = some addr ∧ ∀ j, j < k.val → addrAt v j ≠ some addr) ∨
      (k.val = v.length ∧ ∀ j, j < used.val → addrAt v j ≠ some addr) ⦄ := by
  have hl := Slice.len_val v
  generalize hm : used.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop0.eq_1]
    have hnot : ¬ a < used := by scalar_tac
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    exact Or.inr ⟨hl, fun j hj => before j (by omega)⟩
  | succ m ih =>
    rw [Link.place_of_loop0.eq_1]
    have hlt : a < used := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, en, n_post⟩ := ok_of_spec (Slice.index_usize_spec v a (by scalar_tac))
    have hget : v.val[a.val]? = some n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : a.val < v.val.length), n_post]
    simp only [en, Std.bind_ok, neighbour_matches_spec]
    cases hk : n.kept with
    | Empty =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hA : addrAt v a.val = none := by simp [addrAt, hget, hk]
      have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
        by_cases e : j = a.val
        · subst e; rw [hA]; simp
        · exact before j (by omega)
      obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea1, Std.bind_ok]
      exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)
    | Unresolved =>
      have hA : addrAt v a.val = some n.address := by simp [addrAt, hget, hk]
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, WP.spec_ok]
        exact Or.inl ⟨by scalar_tac, by rw [hA, heq], before⟩
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
          by_cases e : j = a.val
          · subst e; rw [hA]; simpa using heq
          · exact before j (by omega)
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok]
        exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)
    | Resolved =>
      have hA : addrAt v a.val = some n.address := by simp [addrAt, hget, hk]
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, WP.spec_ok]
        exact Or.inl ⟨by scalar_tac, by rw [hA, heq], before⟩
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
          by_cases e : j = a.val
          · subst e; rw [hA]; simpa using heq
          · exact before j (by omega)
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok]
        exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)

theorem place_of_loop1_spec (used : Usize) (v : Slice Neighbour) (addr : U32) (a : Usize)
    (hused : used.val ≤ v.length) (ha : a.val ≤ used.val)
    (before : ∀ j, j < a.val → addrAt v j ≠ some addr) :
    Link.place_of_loop1 used addr v a ⦃ k =>
      (k.val < used.val ∧ addrAt v k.val = some addr ∧ ∀ j, j < k.val → addrAt v j ≠ some addr) ∨
      (k.val = v.length ∧ ∀ j, j < used.val → addrAt v j ≠ some addr) ⦄ := by
  have hl := Slice.len_val v
  generalize hm : used.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop1.eq_1]
    have hnot : ¬ a < used := by scalar_tac
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    exact Or.inr ⟨hl, fun j hj => before j (by omega)⟩
  | succ m ih =>
    rw [Link.place_of_loop1.eq_1]
    have hlt : a < used := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, en, n_post⟩ := ok_of_spec (Slice.index_usize_spec v a (by scalar_tac))
    have hget : v.val[a.val]? = some n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : a.val < v.val.length), n_post]
    simp only [en, Std.bind_ok, neighbour_matches_spec]
    cases hk : n.kept with
    | Empty =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hA : addrAt v a.val = none := by simp [addrAt, hget, hk]
      have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
        by_cases e : j = a.val
        · subst e; rw [hA]; simp
        · exact before j (by omega)
      obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea1, Std.bind_ok]
      exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)
    | Unresolved =>
      have hA : addrAt v a.val = some n.address := by simp [addrAt, hget, hk]
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, WP.spec_ok]
        exact Or.inl ⟨by scalar_tac, by rw [hA, heq], before⟩
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
          by_cases e : j = a.val
          · subst e; rw [hA]; simpa using heq
          · exact before j (by omega)
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok]
        exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)
    | Resolved =>
      have hA : addrAt v a.val = some n.address := by simp [addrAt, hget, hk]
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, WP.spec_ok]
        exact Or.inl ⟨by scalar_tac, by rw [hA, heq], before⟩
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
          by_cases e : j = a.val
          · subst e; rw [hA]; simpa using heq
          · exact before j (by omega)
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok]
        exact ih a1 (by scalar_tac) (fun j hj => nb j (by scalar_tac)) (by scalar_tac)

theorem place_of_loop0_of_ok (used : Usize) (v : Slice Neighbour) (addr : U32) (a k : Usize)
    (h : Link.place_of_loop0 used addr v a = ok k) :
    k.val < v.length → addrAt v k.val = some addr := by
  generalize hm : used.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop0.eq_1] at h
    have hnot : ¬ a < used := by scalar_tac
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    subst h
    intro hlt
    have hl := Slice.len_val v
    omega
  | succ m ih =>
    rw [Link.place_of_loop0.eq_1] at h
    have hlt : a < used := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨n, hi, h⟩ := Library.bind_ok_inv h
    have hget : v.val[a.val]? = some n := by
      unfold Slice.index_usize at hi
      cases hopt : v.val[a.val]? with
      | none => simp [Slice.getElem?_Usize_eq, hopt] at hi
      | some n' => simp [Slice.getElem?_Usize_eq, hopt] at hi; rw [hi]
    simp only [neighbour_matches_spec, Std.bind_ok] at h
    cases hk : n.kept with
    | Empty =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea1, Std.bind_ok] at h
      exact ih a1 h (by scalar_tac)
    | Unresolved | Resolved =>
      simp only [hk] at h
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, ok.injEq] at h
        subst h; intro _; simp [addrAt, hget, hk, heq]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok] at h
        exact ih a1 h (by scalar_tac)

theorem place_of_loop1_of_ok (used : Usize) (v : Slice Neighbour) (addr : U32) (a k : Usize)
    (h : Link.place_of_loop1 used addr v a = ok k) :
    k.val < v.length → addrAt v k.val = some addr := by
  generalize hm : used.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop1.eq_1] at h
    have hnot : ¬ a < used := by scalar_tac
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    subst h
    intro hlt
    have hl := Slice.len_val v
    omega
  | succ m ih =>
    rw [Link.place_of_loop1.eq_1] at h
    have hlt : a < used := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨n, hi, h⟩ := Library.bind_ok_inv h
    have hget : v.val[a.val]? = some n := by
      unfold Slice.index_usize at hi
      cases hopt : v.val[a.val]? with
      | none => simp [Slice.getElem?_Usize_eq, hopt] at hi
      | some n' => simp [Slice.getElem?_Usize_eq, hopt] at hi; rw [hi]
    simp only [neighbour_matches_spec, Std.bind_ok] at h
    cases hk : n.kept with
    | Empty =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea1, Std.bind_ok] at h
      exact ih a1 h (by scalar_tac)
    | Unresolved | Resolved =>
      simp only [hk] at h
      by_cases heq : n.address = addr
      · simp only [heq, decide_true, ↓reduceIte, ok.injEq] at h
        subst h; intro _; simp [addrAt, hget, hk, heq]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a1, ea1, ha1⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        rw [ea1, Std.bind_ok] at h
        exact ih a1 h (by scalar_tac)

/-- `held` answers whether place `k` of the cache `v` is a resolved neighbour live at `now`. -/
theorem held_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (k : Usize) (now : U64) :
    Link.held mi s k now ⦃ b => b = true → k.val < v.length ∧ ∃ n, v.val[k.val]? = some n ∧
      n.kept = .Resolved ∧ now.val < n.until.val ⦄ := by
  have hl := Slice.len_val v
  unfold Link.held
  simp only [hv, Std.bind_ok]
  split
  · simp
  · rename_i hk
    have hkv : k.val < v.length := by scalar_tac
    obtain ⟨n, en, n_post⟩ := ok_of_spec (Slice.index_usize_spec v k (by scalar_tac))
    simp only [en, Std.bind_ok]
    have hget : v.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : k.val < v.val.length), n_post]
    cases hkept : n.kept <;> simp only [Std.bind_ok, WP.spec_ok, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, false_implies, decide_eq_true_eq]
    intro hlt
    exact ⟨hkv, n, hget, hkept, by scalar_tac⟩

theorem cached_link_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (addr : U32) (now : U64) :
    Link.cached_link mi s addr now ⦃ r => ∀ dst, r = some dst →
      ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧ now.val < n.until.val ∧ n.link = dst ⦄ := by
  unfold Link.cached_link
  by_cases ha : s.neighbour_hint.address = addr
  · rw [ite_eq_left ha]
    by_cases ht : now < s.neighbour_hint.until
    · rw [ite_eq_left ht]
      simp only [WP.spec_ok]
      rintro dst ⟨⟩
      have hnz : s.neighbour_hint.until ≠ 0#u64 := by
        intro hz
        have hlt : now.val < s.neighbour_hint.until.val := ht
        rw [hz] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨n, hget, hres, hna, hnl, hnu⟩ := hint_ok hnz
      exact ⟨n, List.mem_of_getElem? hget, hres, hna.trans ha, by rw [hnu]; exact ht, hnl⟩
    · rw [ite_eq_right ht]; simp
  · rw [ite_eq_right ha]; simp

theorem lookup_slot_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (used_le : s.neighbours_used.val ≤ v.length)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (addr : U32) (now : U64) :
    Link.lookup_slot mi s addr now ⦃ r => ∀ slot dst, r = some (slot, dst) →
      slot.val < v.length ∧ ∃ n, v.val[slot.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = addr ∧ now.val < n.until.val ∧ n.link = dst ⦄ := by
  unfold Link.lookup_slot Link.place_of
  simp only [hv, Std.bind_ok]
  have hplace : ∃ k,
      (if (s.neighbour_hint.until != 0#u64) = true then
        if s.neighbour_hint.address = addr then ok s.neighbour_hint.at
        else Link.place_of_loop0 s.neighbours_used addr v 0#usize
      else Link.place_of_loop1 s.neighbours_used addr v 0#usize) = ok k ∧
      (k.val < v.length → addrAt v k.val = some addr) := by
    by_cases hnz : s.neighbour_hint.until ≠ 0#u64
    · have hne : (s.neighbour_hint.until != 0#u64) = true := by simp [hnz]
      rw [ite_eq_left hne]
      by_cases ha : s.neighbour_hint.address = addr
      · rw [ite_eq_left ha]
        obtain ⟨n, hget, hres, hna, -, -⟩ := hint_ok hnz
        refine ⟨s.neighbour_hint.at, rfl, fun _ => ?_⟩
        simp [addrAt, hget, hres, hna, ha]
      · rw [ite_eq_right ha]
        obtain ⟨k, ek, hk⟩ := ok_of_spec
          (place_of_loop0_spec s.neighbours_used v addr 0#usize used_le (Nat.zero_le _) (by simp))
        refine ⟨k, ek, fun hlt => ?_⟩
        rcases hk with ⟨_, haddr, _⟩ | ⟨heq, _⟩
        · exact haddr
        · omega
    · have hzero : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
      have heq0 : (s.neighbour_hint.until != 0#u64) = false := by simp [hzero]
      rw [ite_eq_right (by simp [heq0])]
      obtain ⟨k, ek, hk⟩ := ok_of_spec
        (place_of_loop1_spec s.neighbours_used v addr 0#usize used_le (Nat.zero_le _) (by simp))
      refine ⟨k, ek, fun hlt => ?_⟩
      rcases hk with ⟨_, haddr, _⟩ | ⟨heq, _⟩
      · exact haddr
      · omega
  obtain ⟨k, ek, hk⟩ := hplace
  obtain ⟨b, eb, hb⟩ := ok_of_spec (held_spec mi s v hv k now)
  rw [ek, Std.bind_ok, eb, Std.bind_ok]
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hkv, n, hget, hres, hlt⟩ := hb rfl
    obtain ⟨n', en', n'_post⟩ := ok_of_spec (Slice.index_usize_spec v k (by scalar_tac))
    rw [en', Std.bind_ok]
    simp only [WP.spec_ok]
    rintro slot dst hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
    have e : n' = n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : k.val < v.val.length)] at hget
      simpa [n'_post] using hget
    subst e
    have ha := hk hkv
    simp only [addrAt, hget, Option.bind_some, hres] at ha
    exact ⟨hkv, n', hget, hres, by simpa using ha, hlt, rfl⟩

/-- `lookup` finds only a resolved neighbour of that address in the cache `v`
its arena holds, live at `now`. -/
theorem lookup_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (used_le : s.neighbours_used.val ≤ v.length)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (addr : U32) (now : U64) :
    Link.lookup mi s addr now ⦃ r => ∀ dst, r = some dst →
      ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧ now.val < n.until.val ∧ n.link = dst ⦄ := by
  unfold Link.lookup
  obtain ⟨oc, eoc, hoc⟩ := ok_of_spec (cached_link_spec mi s v hint_ok addr now)
  rw [eoc, Std.bind_ok]
  cases oc with
  | some d =>
    simp only [WP.spec_ok]
    exact hoc
  | none =>
    obtain ⟨os, eos, hos⟩ := ok_of_spec (lookup_slot_spec mi s v hv used_le hint_ok addr now)
    rw [eos, Std.bind_ok]
    cases os with
    | none => simp
    | some p =>
      obtain ⟨slot, d⟩ := p
      simp only [Std.uncurry_apply_pair, WP.spec_ok]
      rintro dst ⟨⟩
      obtain ⟨_, n, hget, hres, hna, hlt, hnl⟩ := hos slot d rfl
      exact ⟨n, List.mem_of_getElem? hget, hres, hna, hlt, hnl⟩


end Memory

end LinkStationSend
