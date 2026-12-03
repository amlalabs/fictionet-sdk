import FictionetLayerLink
import RfcFormLinkStation

/-! # The link's send path against `rfc/link`

`wrap_sends`: on the Ethernet medium, for IP's unit to an IPv4 next hop
that `header` answered for, `wrap` writes the Ethernet header in front of
the unit and leaves the unit as it is, changing only the neighbour the link
remembers, and the frame it makes, padded with zero octets to the minimum
as core's join pads it, is a frame `Eth.SendsIpv4` allows for that datagram
over every RFC 826 table that holds the link's live cache entries: to the
hardware address the table gives the next hop, to broadcast for the limited
or a configured directed broadcast, or to the group's address (RFC 1112
section 6.4). The remembered neighbour must agree with the cache
(`HintAgrees`): it is a copy of the place it names.

The octet facts (`six`, `be16`, the address comparison, `write_header`,
`to_be_bytes`) are adapted from the IP proof helper's `LinkLayerFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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
  | nil => cases l2 <;> simp_all [List.allM] <;> rfl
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
    simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne]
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
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · simp_all
  · rename_i hb
    simp only [hb, ↓reduceIte]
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
  rw [setSlice_eq _ _ _ (by simp [hd]; omega)]
  rw [setSlice_eq _ _ _ (by simp [hd, hs']; omega)]
  rw [setSlice_eq _ _ _ (by simp [hd, hs', ha]; omega)]
  rw [← hk]
  have hd6 : List.drop 6 dst.val = [] := List.drop_of_length_le (by omega)
  have hs6 : List.drop 6 src.val = [] := List.drop_of_length_le (by omega)
  simp [hd, hs', ha, List.take_append, List.drop_append, List.take_of_length_le, hd6, hs6, List.drop_of_length_le]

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

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

theorem index_ok {α : Type} (v : Slice α) (i : Usize) (n : α)
    (h : Slice.index_usize v i = ok n) : v.val[i.val]? = some n := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

theorem get_eq (v : Slice Neighbour) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Neighbour) v i = ok (v.val[i.val]?) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get]

theorem matches_ok (n : Neighbour) (addr : U32) (h : neighbour_matches n addr = ok true) :
    n.address = addr := by
  unfold neighbour_matches at h
  cases hk : n.kept <;> simp_all

/-- The neighbour the link remembers (`neighbour_hint`), while its time is
not zero, is a copy of the resolved place it names in the cache `v`: what
`remember_neighbour` writes, and what `forget_neighbour_hint` ends before
the place changes. -/
def HintAgrees (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour) : Prop :=
  s.neighbour_hint.until ≠ 0#u64 → ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧
    n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
    n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until

theorem place_of_loop0_ok (i : Usize) (addr : U32) (v : Slice Neighbour) (a k : Usize)
    (h : Link.place_of_loop0 i addr v a = ok k) (n : Neighbour) (hn : v.val[k.val]? = some n) :
    n.address = addr := by
  generalize hm : i.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop0.eq_1] at h
    have : ¬ a < i := by scalar_tac
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    simp [Slice.len] at hn
  | succ m ih =>
    rw [Link.place_of_loop0.eq_1] at h
    have hlt : a < i := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨a1', ea, va⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea, ok.injEq] at ha1
      subst ha1
      exact ih a1' h (by scalar_tac)
    · simp only [↓reduceIte, ok.injEq] at h
      subst h
      rw [index_ok v a x hx, Option.some.injEq] at hn
      subst hn
      exact matches_ok x addr hb

theorem place_of_loop1_ok (i : Usize) (addr : U32) (v : Slice Neighbour) (a k : Usize)
    (h : Link.place_of_loop1 i addr v a = ok k) (n : Neighbour) (hn : v.val[k.val]? = some n) :
    n.address = addr := by
  generalize hm : i.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop1.eq_1] at h
    have : ¬ a < i := by scalar_tac
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    simp [Slice.len] at hn
  | succ m ih =>
    rw [Link.place_of_loop1.eq_1] at h
    have hlt : a < i := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨a1', ea, va⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea, ok.injEq] at ha1
      subst ha1
      exact ih a1' h (by scalar_tac)
    · simp only [↓reduceIte, ok.injEq] at h
      subst h
      rw [index_ok v a x hx, Option.some.injEq] at hn
      subst hn
      exact matches_ok x addr hb

/-- `place_of` answers a place of the cache `v` that holds `addr`, or one
past it. -/
theorem place_of_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (hint : HintAgrees s v) (addr : U32) (k : Usize) (h : Link.place_of mi s addr = ok k)
    (n : Neighbour) (hn : v.val[k.val]? = some n) : n.address = addr := by
  unfold Link.place_of at h
  rw [hv, Std.bind_ok] at h
  split at h
  · rename_i hu
    split at h
    · rename_i ha
      simp only [ok.injEq] at h
      subst h
      obtain ⟨n', h1, -, h2, -⟩ := hint (by simpa using hu)
      rw [h1, Option.some.injEq] at hn
      subst hn
      rw [h2, ha]
    · exact place_of_loop0_ok _ _ _ _ _ h n hn
  · exact place_of_loop1_ok _ _ _ _ _ h n hn

/-- `lookup_slot` finds only a resolved neighbour of that address in the
cache `v`, live at `now`. -/
theorem lookup_slot_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (hint : HintAgrees s v) (addr : U32) (now : U64) (r : Option (Usize × Std.Array U8 6#usize))
    (h : Link.lookup_slot mi s addr now = ok r) :
    ∀ p, r = some p → ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧
      now.val < n.until.val ∧ n.link = p.2 := by
  unfold Link.lookup_slot at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  rw [hv, Std.bind_ok, get_eq, Std.bind_ok] at h
  intro p hp
  subst hp
  cases ho : v.val[k.val]? with
  | none => simp [ho] at h
  | some n =>
    simp only [ho] at h
    have ha := place_of_ok mi s v hv hint addr k hk n ho
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · rename_i hc
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hkept : n.kept = .Resolved := by
        cases hk' : n.kept <;> simp_all
      exact ⟨n, List.mem_of_getElem? ho, hkept, ha, by scalar_tac, rfl⟩
    · simp at h

/-- The remembered neighbour `cached_link` answers is a resolved neighbour
of that address in the cache `v`, live at `now`. -/
theorem cached_link_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hint : HintAgrees s v) (addr : U32) (now : U64) (r : Option (Std.Array U8 6#usize))
    (h : Link.cached_link mi s addr now = ok r) :
    ∀ l, r = some l → ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧
      now.val < n.until.val ∧ n.link = l := by
  unfold Link.cached_link at h
  intro l hl
  subst hl
  split at h
  · rename_i ha
    split at h
    · rename_i hlt
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      have hu : s.neighbour_hint.until ≠ 0#u64 := by
        intro e
        rw [e] at hlt
        scalar_tac
      obtain ⟨n, h1, h2, h3, h4, h5⟩ := hint hu
      exact ⟨n, List.mem_of_getElem? h1, h2, h3.trans ha, by rw [h5]; scalar_tac, h4⟩
    · simp at h
  · simp at h

/-- `held` answers whether place `k` of the cache `v` is a resolved neighbour live at `now`. -/
theorem held_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (k : Usize) (now : U64) :
    Link.held mi s k now ⦃ b => b = true → k.val < v.length ∧ ∃ n, v.val[k.val]? = some n ∧
      n.kept = .Resolved ∧ now.val < n.until.val ⦄ := by
  have hl := Slice.len_val v
  unfold Link.held
  simp only [hv, Std.bind_tc_ok, Std.bind_ok]
  split
  · simp
  · rename_i hk
    have hkv : k.val < v.length := by scalar_tac
    obtain ⟨n, en, n_post⟩ := ok_of_spec (Slice.index_usize_spec v k (by scalar_tac))
    simp only [en, Std.bind_tc_ok, Std.bind_ok]
    have hget : v.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : k.val < v.val.length), n_post]
    cases hkept : n.kept <;> simp only [Std.bind_tc_ok, Std.bind_ok, WP.spec_ok, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, false_implies, decide_eq_true_eq]
    intro hlt
    exact ⟨hkv, n, hget, hkept, by scalar_tac⟩

/-- `lookup` finds only a resolved neighbour of that address in the cache `v`
its arena holds, live at `now`: the remembered one or one it looks up. -/
theorem lookup_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (hint : HintAgrees s v) (addr : U32) (now : U64) (r : Option (Std.Array U8 6#usize))
    (h : Link.lookup mi s addr now = ok r) :
    ∀ dst, r = some dst →
      ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧ now.val < n.until.val ∧ n.link = dst := by
  unfold Link.lookup at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  intro dst hd
  subst hd
  cases o with
  | some l =>
    simp only [ok.injEq] at h
    exact cached_link_ok mi s v hint addr now _ ho dst (by rw [h])
  | none =>
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some p =>
      obtain ⟨k0, l0⟩ := p
      change ok (some l0) = ok (some dst) at h
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      obtain ⟨n, hn, h1, h2, h3, h4⟩ := lookup_slot_ok mi s v hv hint addr now _ ho1 (k0, l0) rfl
      exact ⟨n, hn, h1, h2, h3, h4⟩

/-- The limited broadcast and the directed broadcasts configured on the
link: the first `broadcasts_len` of `bs`, the addresses its arena holds. -/
def IsIpv4Broadcast (s : Link M A N O N6 R6 D6 W OU) (bs : Slice U32) (p : Link.Bytes) : Prop :=
  p = [255, 255, 255, 255] ∨
    ∃ a : Std.Array U8 4#usize, p = a.val.map Link.ofWire ∧
      let address := core.num.U32.from_be_bytes a
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bs.val.take s.broadcasts_len.val

theorem broadcast4_loop_ok (i : Usize) (address : U32) (a : Usize) (bs : Slice U32) (b : Bool)
    (h : Link.broadcast4_loop i address a bs = ok b) :
    b = true ↔ address ∈ (bs.val.take i.val).drop a.val := by
  generalize hm : i.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.broadcast4_loop.eq_1] at h
    have : ¬ a < i := by scalar_tac
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have rest : (bs.val.take i.val).drop a.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    simp [rest]
  | succ m ih =>
    rw [Link.broadcast4_loop.eq_1] at h
    have hlt : a < i := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    have hget := index_ok bs a e he
    have inside : a.val < (bs.val.take i.val).length := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_take]
      scalar_tac
    have hcons : (bs.val.take i.val).drop a.val = e :: (bs.val.take i.val).drop (a.val + 1) := by
      rw [List.drop_eq_getElem_cons inside]
      congr
      rw [List.getElem_take]
      exact (List.getElem?_eq_some_iff.mp hget).2
    rw [hcons]
    split at h
    · rename_i same
      simp only [ok.injEq] at h
      subst h
      simp [same]
    · rename_i different
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨a1', ea, va⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea, ok.injEq] at ha1
      subst ha1
      have hnext : a1'.val = a.val + 1 := by scalar_tac
      rw [ih a1' h (by scalar_tac), hnext]
      simp [Ne.symm different]

theorem broadcast4_loop_succeeds (i : Usize) (address : U32) (a : Usize) (bs : Slice U32)
    (hi : i.val ≤ bs.length) : ∃ b, Link.broadcast4_loop i address a bs = ok b := by
  generalize hm : i.val - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.broadcast4_loop.eq_1]
    have : ¬ a < i := by scalar_tac
    simp [this]
  | succ m ih =>
    rw [Link.broadcast4_loop.eq_1]
    have hlt : a < i := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨e, he, -⟩ := ok_of_spec (Slice.index_usize_spec bs a (by scalar_tac))
    rw [he, Std.bind_ok]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨a1', ea, va⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ea, Std.bind_ok]
      exact ih a1' (by scalar_tac)

theorem broadcast4_ok (s : Link M A N O N6 R6 D6 W OU) (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (address : U32) (b : Bool) (h : Link.broadcast4 mi s address = ok b) :
    b = true ↔ address = core.num.U32.MAX ∨
      (address &&& 3#u32) = 3#u32 ∧ address ∈ bs.val.take s.broadcasts_len.val := by
  unfold Link.broadcast4 at h
  by_cases hmax : address = core.num.U32.MAX
  · simp only [hmax, ↓reduceIte, ok.injEq] at h
    subst h
    simp [hmax]
  · simp only [hmax, ↓reduceIte, lift, Std.bind_ok] at h
    by_cases hlow : (address &&& 3#u32) = 3#u32
    · simp only [hlow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb, Std.bind_ok] at h
      rw [broadcast4_loop_ok _ _ _ _ _ h]
      simp [hmax, hlow]
    · simp only [bne_iff_ne, ne_eq, hlow, not_false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      simp [hmax, hlow]

/-- `broadcast4` recognizes the limited broadcast and the configured
directed broadcasts: the first `broadcasts_len` addresses of `bs`. -/
theorem broadcast4_spec (s : Link M A N O N6 R6 D6 W OU) (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (bl : s.broadcasts_len.val ≤ bs.length) (address : U32) :
    Link.broadcast4 mi s address ⦃ b => b = true ↔
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bs.val.take s.broadcasts_len.val ⦄ := by
  obtain ⟨b, e⟩ : ∃ b, Link.broadcast4 mi s address = ok b := by
    unfold Link.broadcast4
    split
    · exact ⟨_, rfl⟩
    · simp only [lift, Std.bind_ok]
      split
      · exact ⟨_, rfl⟩
      · rw [hb, Std.bind_ok]
        exact broadcast4_loop_succeeds _ _ _ _ bl
  rw [e]
  simp only [WP.spec_ok]
  exact broadcast4_ok mi s bs hb address b e

/-- The native ARP exclusion recognizes IPv4 multicast, the limited
broadcast, and configured directed broadcasts. -/
theorem arp_group4_spec (s : Link M A N O N6 R6 D6 W OU) (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (bl : s.broadcasts_len.val ≤ bs.length) (address : U32) :
    Link.arp_group4 mi s address ⦃ b => b = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bs.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.arp_group4
  obtain ⟨high, read, value, _⟩ := ok_of_spec
    (U32.ShiftRight_IScalar_spec address 28#i32 (by decide) (by decide))
  rw [read, bind_ok]
  have highValue : high.val = address.val / 2 ^ 28 := by
    rw [value, Nat.shiftRight_eq_div_pow]
    rfl
  have group : high = 14#u32 ↔ address.val / 2 ^ 28 = 14 := by
    rw [← highValue]
    exact ⟨congrArg UScalar.val, fun equal =>
      UScalar.eq_of_val_eq (show high.val = (14#u32 : U32).val from equal)⟩
  by_cases multicast : high = 14#u32
  · rw [ite_eq_left multicast]
    simp only [WP.spec_ok, group.mp multicast, true_or]
  · rw [ite_eq_right multicast]
    have unicast : address.val / 2 ^ 28 ≠ 14 := fun h => multicast (group.mpr h)
    simpa only [unicast, false_or] using broadcast4_spec mi s bs hb bl address

#print axioms arp_group4_spec

theorem arr4_index (a : Std.Array U8 4#usize) (x0 x1 x2 x3 : U8) (hx : a.val = [x0, x1, x2, x3]) :
    Array.index_usize a 0#usize = ok x0 ∧ Array.index_usize a 1#usize = ok x1 ∧
      Array.index_usize a 2#usize = ok x2 ∧ Array.index_usize a 3#usize = ok x3 := by
  simp [Array.index_usize, hx]

/-- The IPv4 destination `destination_slot` answers is broadcast, the
group's Ethernet address, or a live resolved neighbour in the cache: the
remembered one or one it looks up. -/
theorem destination_slot_v4_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (hint : HintAgrees s v) (a : Std.Array U8 4#usize) (o : Option (Std.Array U8 6#usize))
    (slot : Usize) (h : Link.destination_slot mi s (.V4 a) = ok (o, slot)) :
    ∀ dst, o = some dst →
      (IsIpv4Broadcast s bs (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
      ((a.val.getD 0 0#u8).val / 16 = 14 ∧
        dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
      (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
        s.now.val < n.until.val ∧ n.link = dst) := by
  have ha := a.property
  obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    match h : a.val, ha with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  obtain ⟨i0, i1, i2, i3⟩ := arr4_index a x0 x1 x2 x3 hx
  intro dst hd
  subst hd
  unfold Link.destination_slot at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | some l =>
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨n, hn, h1, h2, h3, h4⟩ := cached_link_ok mi s v hint _ s.now _ hc l rfl
    obtain ⟨rfl, -⟩ := h
    exact .inr (.inr ⟨n, hn, h2, h1, h3, h4⟩)
  | none =>
    simp only at h
    by_cases hmax : core.num.U32.from_be_bytes a = core.num.U32.MAX
    · simp only [hmax, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl ⟨Or.inr ⟨a, rfl, Or.inl hmax⟩, rfl⟩
    · simp only [hmax, ↓reduceIte, i0, Std.bind_ok] at h
      obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec x0 4#i32 (by decide) (by decide))
      rw [hz, Std.bind_ok] at h
      by_cases hm : z = 14#u8
      · simp only [hm, ↓reduceIte, i1, i2, i3, Std.bind_ok, ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := h
        right; left
        have e4 := congrArg UScalar.val hm
        rw [hzv, Nat.shiftRight_eq_div_pow] at e4
        refine ⟨by simpa [hx] using e4, ?_⟩
        simp [hx, Array.make]
      · simp only [hm, ↓reduceIte] at h
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        cases o1 with
        | some p =>
          obtain ⟨k0, l0⟩ := p
          change ok (some l0, k0) = ok (some dst, slot) at h
          simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨n, hn, h1, h2, h3, h4⟩ := lookup_slot_ok mi s v hv hint _ s.now _ ho1 (k0, l0) rfl
          exact .inr (.inr ⟨n, hn, h2, h1, h3, h4⟩)
        | none =>
          simp only [i3, Std.bind_ok] at h
          split at h
          · obtain ⟨b, eb, h⟩ := bind_eq_ok h
            have hbv := broadcast4_ok mi s bs hb _ b eb
            cases b
            · simp at h
            · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact .inl ⟨Or.inr ⟨a, rfl, hbv.mp rfl⟩, rfl⟩
          · simp at h

/-- The IPv4 destination `destination` answers is broadcast, the group's
Ethernet address, or a live resolved neighbour in the cache. -/
theorem destination_v4_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (hint : HintAgrees s v) (a : Std.Array U8 4#usize) (r : Option (Std.Array U8 6#usize))
    (h : Link.destination mi s (.V4 a) = ok r) :
    ∀ dst, r = some dst →
      (IsIpv4Broadcast s bs (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
      ((a.val.getD 0 0#u8).val / 16 = 14 ∧
        dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
      (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
        s.now.val < n.until.val ∧ n.link = dst) := by
  unfold Link.destination at h
  obtain ⟨⟨o, slot⟩, hs, h⟩ := bind_eq_ok h
  change ok o = ok r at h
  rw [ok.injEq] at h
  subst h
  exact destination_slot_v4_ok mi s v hv bs hb hint a o slot hs

theorem all_ones_bytes (l : List U8) (h : l = [255#u8, 255#u8, 255#u8, 255#u8]) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = 2 ^ 32 - 1 := by
  subst h
  rfl

/-- `destination` sends a frame to 255.255.255.255 to broadcast, unless the
neighbour the link remembers, live, is that address. -/
theorem destination_broadcast (s : Link M A N O N6 R6 D6 W OU) (a : Std.Array U8 4#usize)
    (hb : a.val = [255#u8, 255#u8, 255#u8, 255#u8])
    (hh : s.neighbour_hint.address ≠ core.num.U32.MAX ∨ s.neighbour_hint.until.val ≤ s.now.val) :
    Link.destination mi s (.V4 a) = ok (some BROADCAST) := by
  have hmax : core.num.U32.from_be_bytes a = core.num.U32.MAX := by
    apply UScalar.eq_of_val_eq
    have hv : (core.num.U32.from_be_bytes a).val = (BitVec.fromBEBytes (a.val.map U8.bv)).toNat := by
      simp only [core.num.U32.from_be_bytes, UScalar.val, BitVec.toNat_cast]
    rw [hv, all_ones_bytes _ hb]
    rfl
  have hc : Link.cached_link mi s core.num.U32.MAX s.now = ok none := by
    unfold Link.cached_link
    split
    · rename_i heq
      split
      · rename_i hlt
        exfalso
        rcases hh with hh | hh
        · exact hh heq
        · scalar_tac
      · rfl
    · rfl
  unfold Link.destination Link.destination_slot
  simp only [lift, Std.bind_ok, hmax, hc, ↓reduceIte]
  rfl

end Memory

theorem ofWire_toNat (x : U8) : (Link.ofWire x).toNat = x.val := rfl

theorem ofWire_and127 (y : U8) : Link.ofWire (y &&& 127#u8) = Link.ofWire y % 128 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_mod, ofWire_toNat, ofWire_toNat, UScalar.val_and]
  have : (127#u8).val = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Six octets of the translation as `rfc/link`'s MAC address. -/
def macOf (x : Std.Array U8 6#usize) : Link.Eth.Mac :=
  ⟨(x.val.map Link.ofWire).toArray, by simp [x.property]⟩

theorem macOf_toList (x : Std.Array U8 6#usize) : (macOf x).toList = x.val.map Link.ofWire := by
  simp [macOf]

/-- The header the link writes, as `rfc/link` reads it. -/
theorem header_bytes (dst src : Link.Eth.Mac) (d : Link.Bytes) :
    Link.Eth.header ⟨dst, src, none, .typed Link.Eth.etherTypeIPv4 d⟩ =
      dst.toList ++ src.toList ++ (core.num.U16.to_be_bytes IPV4).val.map Link.ofWire := by
  have e : (IPV4 : U16).val = Link.Eth.etherTypeIPv4 := by simp [IPV4, Link.Eth.etherTypeIPv4]
  simp only [Link.Eth.header, Link.Eth.Client.lengthType, List.append_nil, Link.u16, to_be16, e]


section Memory

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

theorem header_eth (s : Link M A N O N6 R6 D6 W OU) (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mi s rq =
      if rq.bytes > s.device_mtu then
        ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
      else
      (do
        let o ← Link.destination mi s (.V4 a)
        if core.option.Option.is_some o then
          ok (fictionet_core.layer.Sending.Now
            { len := HEADER, requested := (), least := MIN_FRAME })
        else do
          let failed ← Link.resolution_failed mi s (.V4 a)
          if failed then
            ok (fictionet_core.layer.Sending.Never
              fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else if s.addresses_len = 0#usize then
            ok (fictionet_core.layer.Sending.Never
              fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else ok fictionet_core.layer.Sending.Later) := by
  cases s
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  simp only [Link.mtu_for, hop, Std.bind_tc_ok, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
    Link.stale_would_fill_active]
  rfl

theorem with_medium (s : Link M A N O N6 R6 D6 W OU) (eth : s.medium = .Ethernet) :
    { s with medium := Medium.Ethernet } = s := by
  cases s
  simp only at eth
  subst eth
  rfl

/-- `destination_slot` answers a place of the cache `v`, or none
(`usize::MAX`). -/
theorem destination_slot_v4_slot (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (a : Std.Array U8 4#usize) (o : Option (Std.Array U8 6#usize)) (slot : Usize)
    (h : Link.destination_slot mi s (.V4 a) = ok (o, slot)) (hs : slot ≠ core.num.Usize.MAX) :
    slot.val < v.length := by
  have ha := a.property
  obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    match h : a.val, ha with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  obtain ⟨i0, i1, i2, i3⟩ := arr4_index a x0 x1 x2 x3 hx
  unfold Link.destination_slot at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | some l => simp only [ok.injEq, Prod.mk.injEq] at h; exact absurd h.2.symm hs
  | none =>
    simp only at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; exact absurd h.2.symm hs
    · simp only [i0, Std.bind_ok] at h
      obtain ⟨z, hz, -, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec x0 4#i32 (by decide) (by decide))
      rw [hz, Std.bind_ok] at h
      split at h
      · simp only [i1, i2, i3, Std.bind_ok, ok.injEq, Prod.mk.injEq] at h
        exact absurd h.2.symm hs
      · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        cases o1 with
        | some p =>
          obtain ⟨k0, l0⟩ := p
          change ok (some l0, k0) = ok (o, slot) at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          unfold Link.lookup_slot at ho1
          obtain ⟨k, -, ho1⟩ := bind_eq_ok ho1
          rw [hv, Std.bind_ok, get_eq, Std.bind_ok] at ho1
          cases hg : v.val[k.val]? with
          | none => simp [hg] at ho1
          | some n =>
            simp only [hg] at ho1
            have hk : k.val < v.val.length := (List.getElem?_eq_some_iff.mp hg).1
            obtain ⟨b, -, ho1⟩ := bind_eq_ok ho1
            split at ho1
            · simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at ho1
              obtain ⟨rfl, -⟩ := ho1
              exact hk
            · simp at ho1
        | none =>
          simp only [i3, Std.bind_ok] at h
          split at h
          · obtain ⟨b, -, h⟩ := bind_eq_ok h
            split at h <;> simp only [ok.injEq, Prod.mk.injEq] at h <;> exact absurd h.2.symm hs
          · simp only [ok.injEq, Prod.mk.injEq] at h; exact absurd h.2.symm hs

/-- `destination_for_send` answers what `destination_slot` does and
changes only the neighbour the link remembers. -/
theorem destination_for_send_v4 (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (a : Std.Array U8 4#usize) (o : Option (Std.Array U8 6#usize)) (slot : Usize)
    (h : Link.destination_slot mi s (.V4 a) = ok (o, slot)) :
    ∃ hint, Link.destination_for_send mi s (.V4 a) = ok (o, { s with neighbour_hint := hint }) := by
  unfold Link.destination_for_send
  rw [h, Std.bind_ok]
  by_cases hne : slot = core.num.Usize.MAX
  · subst hne
    have hc : (core.num.Usize.MAX != core.num.Usize.MAX) = false := by simp
    show ∃ hint, (if (core.num.Usize.MAX != core.num.Usize.MAX) = true then _ else ok (o, s)) = _
    rw [hc]
    exact ⟨s.neighbour_hint, rfl⟩
  · have hlt := destination_slot_v4_slot mi s v hv a o slot h hne
    have hc : (slot != core.num.Usize.MAX) = true := by simpa using hne
    obtain ⟨n, en, -⟩ := ok_of_spec (Slice.index_usize_spec v slot (by scalar_tac))
    show ∃ hint, (if (slot != core.num.Usize.MAX) = true then
        (do let self1 ← Link.remember_neighbour mi s slot; ok (o, self1)) else ok (o, s)) = _
    rw [ite_eq_left hc]
    unfold Link.remember_neighbour
    rw [hv, Std.bind_ok, en, Std.bind_ok, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem call_time_ok (now : U64) : ∃ t, fictionet_core.layer.call_time now = ok t := by
  unfold fictionet_core.layer.call_time
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨t, et, -⟩ := ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by simp [core.num.U64.MAX, U64.rMax]))
    exact ⟨t, et⟩

/-- On the Ethernet medium, for a unit to an IPv4 next hop whose
destination is `dst`, `wrap` writes the Ethernet header to `dst` from the
link's address, and changes only the neighbour the link remembers. -/
theorem wrap_eth (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (out : Slice U8) (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (dst : Std.Array U8 6#usize) (slot : Usize)
    (hs : Link.destination_slot mi s (.V4 a) = ok (some dst, slot)) :
    ∃ hint, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
      (do
        let out1 ← write_header out dst s.address IPV4
        ok ({ s with neighbour_hint := hint }, out1)) := by
  obtain ⟨hint, hd⟩ := destination_for_send_v4 mi s v hv a _ slot hs
  obtain ⟨t, et⟩ := call_time_ok now
  refine ⟨hint, ?_⟩
  cases s
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved
  simp [hop, hd, et, ether_type]

end Memory

/-- On the Ethernet medium, `wrap` at any time `now` for a unit to an IPv4
next hop that `header` answered for writes the Ethernet header in front of
the unit, and changes only the neighbour the link remembers; `header` asks
for at least 60 octets, and the frame, padded with zero octets to that least
length as core's join pads it, is one `Eth.SendsIpv4` allows for the
datagram over every RFC 826 table holding the cache entries live at the
link's own time: the cache `v` that its neighbour arena holds, in any memory
`mi`, whose remembered neighbour agrees with it (`HintAgrees`). The
broadcast reading includes the link's configured directed broadcasts, the
first `broadcasts_len` of the addresses `bs` its arena holds. -/
theorem wrap_sends {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)
    (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bs : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bs)
    (hint : HintAgrees s v)
    (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (out : Slice U8) (st : Link.Arp.Station) (tbl : Link.Arp.Table)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (answered : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mi s rq =
      ok (.Now hd))
    (room : hd.len.val ≤ out.length) (fits : out.length ≤ 1514)
    (hrd : st.hrd = Link.Arp.hrdEthernet) (hw : st.hw = s.address.val.map Link.ofWire)
    (individual : (s.address.val.getD 0 0#u8).val % 2 = 0)
    (cache : ∀ n ∈ v.val, n.kept = .Resolved → s.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈ tbl) :
    ∃ hint' out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
        ok ({ s with neighbour_hint := hint' }, out') ∧ hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4 st tbl ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧ address ∈ bs.val.take s.broadcasts_len.val) := by
  rw [header_eth mi s rq a eth hop] at answered
  by_cases big : rq.bytes > s.device_mtu
  · simp [big] at answered
  simp only [big, ↓reduceIte] at answered
  obtain ⟨r, er, answered⟩ := bind_eq_ok answered
  have hr := destination_v4_spec mi s v hv bs hb hint a r er
  cases r with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at answered
    obtain ⟨failed, -, answered⟩ := bind_eq_ok answered
    split_ifs at answered <;> simp at answered
  | some x =>
    simp only [core.option.Option.is_some, Option.isSome_some,
      ↓reduceIte, Result.ok.injEq, fictionet_core.layer.Sending.Now.injEq] at answered
    subst answered
    unfold Link.destination at er
    obtain ⟨⟨o, slot⟩, hs, er⟩ := bind_eq_ok er
    change ok o = ok (some x) at er
    rw [ok.injEq] at er
    subst er
    obtain ⟨hint', hwrap⟩ := wrap_eth mi s v hv now rq out a eth hop x slot hs
    have h14 : (HEADER : Usize).val = 14 := by simp [HEADER]
    have h60 : (MIN_FRAME : Usize).val = 60 := by simp [MIN_FRAME]
    simp only [h14, h60] at room ⊢
    obtain ⟨out', ew, hw'⟩ := ok_of_spec (write_header_spec out x s.address IPV4 room)
    have hx6 : x.val.length = 6 := x.property
    have ha6 : s.address.val.length = 6 := s.address.property
    have hb2 : (core.num.U16.to_be_bytes IPV4).val.length = 2 := (core.num.U16.to_be_bytes IPV4).property
    have hol : 14 ≤ out.val.length := room
    have hlen : out'.val.length = out.val.length := by
      rw [hw']; simp only [List.length_append, List.length_drop, hx6, ha6, hb2]; omega
    have hdrop : out'.val.drop 14 = out.val.drop 14 := by
      rw [hw', List.drop_append, List.drop_append, List.drop_append]
      simp [hx6, ha6, hb2]
    refine ⟨hint', out', ?_, by simp, by simp, hlen, hdrop, ?_⟩
    · rw [hwrap, ew, Std.bind_ok]
    · refine ⟨hrd, macOf x, macOf s.address, by rw [macOf_toList, hw], ?_, ?_⟩
      · obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
          have ha := a.property
          match h : a.val, ha with
          | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
        rcases hr x rfl with ⟨hbc, rfl⟩ | ⟨hm, hxv⟩ | ⟨n, hn, hna, h0, hnt, rfl⟩
        · right; left
          refine ⟨hbc, ?_⟩
          apply Vector.toList_inj.mp
          rw [macOf_toList]
          simp [BROADCAST, Array.repeat, Link.Eth.broadcast]
          rfl
        · right; right
          refine ⟨Link.ofWire x0, Link.ofWire x1, Link.ofWire x2, Link.ofWire x3, by simp [hx], ?_, ?_⟩
          · rw [ofWire_toNat]; simpa [hx] using hm
          · apply Vector.toList_inj.mp
            rw [macOf_toList, hxv]
            simp [hx, ofWire_and127]
            and_intros <;> rfl
        · left
          exact ⟨_, cache n hn h0 hnt a hna.symm, rfl, rfl, by rw [macOf_toList]⟩
      · have hd : ((out.val.drop 14).map Link.ofWire).length = out.length - 14 := by
          simp [Slice.length]
        have hframe : out'.val.map Link.ofWire ++ List.replicate (60 - out.length) 0 =
            Link.Eth.header ⟨macOf x, macOf s.address, none,
              .typed Link.Eth.etherTypeIPv4 ((out.val.drop 14).map Link.ofWire)⟩ ++
              (out.val.drop 14).map Link.ofWire ++ List.replicate (60 - out.length) 0 := by
          rw [header_bytes, macOf_toList, macOf_toList, hw']
          simp
        refine ⟨by rw [hd]; simp only [Link.Eth.maxClientData]; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨List.replicate (60 - out.length) 0, ?_, hframe⟩⟩,
          ⟨List.replicate (60 - out.length) 0, by simp, hframe⟩⟩
        · have e0 : (macOf s.address)[0] = Link.ofWire (s.address.val.getD 0 0#u8) := by
            simp [macOf, getD_eq _ _ _ (by omega : 0 < s.address.val.length)]
          simp only [Link.Eth.isGroup, beq_eq_false_iff_ne, e0, ofWire_toNat]
          omega
        · rw [header_bytes, macOf_toList, macOf_toList]
          simp only [List.length_append, List.length_map, hx6, ha6, hb2, hd,
            Link.Eth.FrameLimit.withoutFcs, Link.Eth.Client.data]
          omega
        · intro d h; cases h
        · intro et d h
          simp only [Link.Eth.Client.typed.injEq] at h
          obtain ⟨rfl, -⟩ := h
          decide
        · intro _ d h
          simp only [Link.Eth.Client.typed.injEq] at h
          exact absurd h.1 (by decide)
        · intro t h; cases h
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hd, List.length_replicate,
            Link.Eth.padLengthOk, Link.Eth.minFrameNoFcs, Link.Eth.Client.data]
          omega

end LinkStationSend

#print axioms LinkStationSend.wrap_sends
