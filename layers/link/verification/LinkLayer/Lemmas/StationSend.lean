import FictionetLayerLink
import CallTime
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

theorem place_of_loop_spec (v : Slice Neighbour) (addr : U32) (a : Usize) (ha : a.val ≤ v.length)
    (before : ∀ j, j < a.val → addrAt v j ≠ some addr) :
    Link.place_of_loop addr v a ⦃ k => k.val ≤ v.length ∧
      (k.val < v.length → addrAt v k.val = some addr) ∧ ∀ j, j < k.val → addrAt v j ≠ some addr ⦄ := by
  have hl := Slice.len_val v
  generalize hm : v.length - a.val = m
  induction m generalizing a with
  | zero =>
    rw [Link.place_of_loop.eq_1]
    have : ¬ a < Slice.len v := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    refine ⟨by omega, fun h => absurd h (by omega), fun j hj => before j (by omega)⟩
  | succ m ih =>
    rw [Link.place_of_loop.eq_1]
    have hlt : a < Slice.len v := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, en, n_post⟩ := ok_of_spec (Slice.index_usize_spec v a (by scalar_tac))
    have hget : v.val[a.val]? = some n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : a.val < v.val.length), n_post]
    simp only [en, Std.bind_ok]
    cases hk : n.kept <;> simp only [Std.bind_ok, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    · -- an empty place: go on
      have hA : addrAt v a.val = none := by simp [addrAt, hget, hk]
      have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
        by_cases e : j = a.val
        · subst e; rw [hA]; simp
        · exact before j (by omega)
      step*
    all_goals
      have hA : addrAt v a.val = some n.address := by simp [addrAt, hget, hk]
      split
      · rename_i h
        simp only [WP.spec_ok]
        exact ⟨ha, fun _ => by rw [hA, h], before⟩
      · rename_i h
        have nb : ∀ j, j < a.val + 1 → addrAt v j ≠ some addr := fun j hj => by
          by_cases e : j = a.val
          · subst e; rw [hA]; simpa using h
          · exact before j (by omega)
        step*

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

/-- `lookup` finds only a resolved neighbour of that address in the cache `v`
its arena holds, live at `now`. -/
theorem lookup_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (addr : U32) (now : U64) :
    Link.lookup mi s addr now ⦃ r => ∀ dst, r = some dst →
      ∃ n ∈ v.val, n.kept = .Resolved ∧ n.address = addr ∧ now.val < n.until.val ∧ n.link = dst ⦄ := by
  have hl := Slice.len_val v
  unfold Link.lookup Link.place_of
  simp only [hv, Std.bind_ok]
  obtain ⟨k, ek, hk1, hk2, -⟩ := ok_of_spec (place_of_loop_spec v addr 0#usize (by simp) (by simp))
  obtain ⟨b, eb, hb⟩ := ok_of_spec (held_spec mi s v hv k now)
  simp only [ek, eb, Std.bind_ok]
  split
  · rename_i hbt
    obtain ⟨hkv, n, hget, hres, hlt⟩ := hb hbt
    obtain ⟨n', en', n'_post⟩ := ok_of_spec (Slice.index_usize_spec v k (by scalar_tac))
    simp only [en', Std.bind_ok, WP.spec_ok]
    rintro dst ⟨⟩
    have e : n' = n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : k.val < v.val.length)] at hget
      simpa [n'_post] using hget
    subst e
    have ha := hk2 hkv
    simp only [addrAt, hget, Option.bind_some, hres] at ha
    refine ⟨n', List.mem_of_getElem? hget, hres, by simpa using ha, hlt, rfl⟩
  · simp

/-- The limited broadcast and the active prefix of directed broadcasts
configured on the link's broadcast arena. -/
def IsIpv4Broadcast (bcast : Slice U32) (len : Usize) (p : Link.Bytes) : Prop :=
  p = [255, 255, 255, 255] ∨
    ∃ a : Std.Array U8 4#usize, p = a.val.map Link.ofWire ∧
      let address := core.num.U32.from_be_bytes a
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take len.val

private theorem broadcast4_loop_spec (len : Usize) (address : U32) (bcast : Slice U32)
    (at_ : Usize) :
    Link.broadcast4_loop len address bcast at_ ⦃ b => b = true ↔
      address ∈ (bcast.val.take len.val).drop at_.val ⦄ := by
  have hl := Slice.len_val bcast
  have htakeLen : (bcast.val.take len.val).length = min len.val bcast.val.length :=
    List.length_take
  generalize hf : min len.val bcast.val.length - at_.val = fuel
  induction fuel generalizing at_ with
  | zero =>
    rw [Link.broadcast4_loop.eq_1]
    have hge : ¬ ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨h1, h2⟩
      have : at_.val < len.val := h1
      have : at_.val < bcast.val.length := by simpa [hl] using (h2 : at_.val < (Slice.len bcast).val)
      omega
    have rest : (bcast.val.take len.val).drop at_.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [ite_eq_right hge]
    simp [rest]
  | succ fuel ih =>
    rw [Link.broadcast4_loop.eq_1]
    have hlt1 : at_.val < len.val := by omega
    have hlt2 : at_.val < bcast.val.length := by omega
    have hcond : ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt1, by simpa [hl] using hlt2⟩
    simp only [hcond, ↓reduceIte]
    obtain ⟨entry, he, heval⟩ := ok_of_spec (Slice.index_usize_spec bcast at_ hlt2)
    rw [he, bind_ok]
    have hinside : at_.val < (bcast.val.take len.val).length := by omega
    have hgetTake : (bcast.val.take len.val)[at_.val]'hinside = entry := by
      rw [List.getElem_take]
      exact heval.symm
    split
    · rename_i same
      simp [List.drop_eq_getElem_cons hinside, hgetTake, same]
    · rename_i different
      obtain ⟨next, hnext, hnextval⟩ := ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [hnext, bind_ok]
      have tail : min len.val bcast.val.length - next.val = fuel := by scalar_tac
      have nextAt : next.val = at_.val + 1 := by scalar_tac
      simpa [nextAt, List.drop_eq_getElem_cons hinside, hgetTake, different, Ne.symm different] using
        ih next tail

theorem broadcast4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.broadcast4 mi s address ⦃ b => b = true ↔
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.broadcast4
  by_cases hmax : address = core.num.U32.MAX
  · simp [hmax]
  · simp only [hmax, ↓reduceIte, lift, bind_ok]
    by_cases hlow : (address &&& 3#u32) = 3#u32
    · simp only [hlow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb, bind_ok]
      simpa [hlow] using broadcast4_loop_spec s.broadcasts_len address bcast 0#usize
    · simp [hlow]

/-- With a zero-length broadcast arena or zero active broadcasts, `broadcast4`
still recognizes the limited broadcast `255.255.255.255` and rejects every
other address. -/
theorem broadcast4_zero_capacity (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (hzero : s.broadcasts_len.val = 0 ∨ bcast.val.length = 0) (address : U32) :
    Link.broadcast4 mi s address = ok (decide (address = core.num.U32.MAX)) := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  have hnil : bcast.val.take s.broadcasts_len.val = [] := by
    rcases hzero with h0 | h0
    · simp [h0]
    · simp [List.eq_nil_of_length_eq_zero h0]
  rw [hnil] at hr
  simp only [List.not_mem_nil, and_false, or_false] at hr
  rw [er]
  cases r <;> by_cases hmax : address = core.num.U32.MAX <;> simp_all

/-- Any stale entry residing past `s.broadcasts_len` in the physical tail of
the broadcast arena is ignored by `broadcast4` whenever it is not also in the
live prefix and is not the limited broadcast. -/
theorem broadcast4_ignores_physical_tail (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) (hnotMax : address ≠ core.num.U32.MAX)
    (hnotLive : address ∉ bcast.val.take s.broadcasts_len.val) :
    Link.broadcast4 mi s address = ok false := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  rw [er]
  cases r with
  | false => rfl
  | true =>
    rcases hr.mp rfl with hmax | ⟨_, hmem⟩
    · exact absurd hmax hnotMax
    · exact absurd hmem hnotLive

/-- The native ARP exclusion recognizes IPv4 multicast, the limited
broadcast, and the active prefix of configured directed broadcasts. -/
theorem arp_group4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.arp_group4 mi s address ⦃ b => b = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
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
    simpa only [unicast, false_or] using broadcast4_spec mi s bcast hb address

/-- The IPv4 destination is broadcast, the group's Ethernet address,
or the live resolved neighbour in the cache. -/
theorem destination_v4_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (a : Std.Array U8 4#usize) :
    Link.destination mi s (.V4 a) ⦃ r => ∀ dst, r = some dst →
      (IsIpv4Broadcast bcast s.broadcasts_len (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
      ((a.val.getD 0 0#u8).val / 16 = 14 ∧
        dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
      (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
        s.now.val < n.until.val ∧ n.link = dst) ⦄ := by
  unfold Link.destination
  have ha := a.property
  obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    match h : a.val, ha with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  step*
  · rintro dst ⟨⟩
    left
    refine ⟨Or.inl ?_, rfl⟩
    simp only [hx, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i1_post i2_post i3_post
    subst i_post i1_post i2_post i3_post
    simp_all [Link.ofWire]
  · rintro dst ⟨⟩
    right; left
    simp only [hx, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i1_post i2_post i3_post
    subst i_post i1_post i2_post i3_post
    have e4 := congrArg UScalar.val ‹i4 = 14#u8›
    rw [i4_post, Nat.shiftRight_eq_div_pow] at e4
    have e5 : i5 = i1 &&& 127#u8 := UScalar.eq_of_val_eq i5_post
    refine ⟨by simpa [hx] using e4, ?_⟩
    simp [hx, Array.make, e5]
  · have haddress : address = core.num.U32.from_be_bytes a := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val, address_post]
      rfl
    subst address
    obtain ⟨r, er, hr⟩ := ok_of_spec (lookup_spec mi s v hv (core.num.U32.from_be_bytes a) s.now)
    rw [er, bind_ok]
    cases r with
    | some d =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rintro dst ⟨⟩
      obtain ⟨n, hn, hres, hna, hnt, hnl⟩ := hr d rfl
      exact .inr (.inr ⟨n, hn, hna, hres, hnt, hnl⟩)
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, lift, bind_ok]
      split
      · obtain ⟨b, eb, hb'⟩ :=
          ok_of_spec (broadcast4_spec mi s bcast hb (core.num.U32.from_be_bytes a))
        rw [eb, bind_ok]
        split
        · rename_i ht
          simp only [WP.spec_ok]
          rintro dst ⟨⟩
          exact .inl ⟨Or.inr ⟨a, rfl, hb'.mp ht⟩, rfl⟩
        · simp
      · simp

/-- `destination` sends a frame to 255.255.255.255 to broadcast. -/
theorem destination_broadcast (s : Link M A N O N6 R6 D6 W OU) (a : Std.Array U8 4#usize)
    (hb : a.val = [255#u8, 255#u8, 255#u8, 255#u8]) :
    Link.destination mi s (.V4 a) = ok (some BROADCAST) := by
  have sp : Link.destination mi s (.V4 a) ⦃ r => r = some BROADCAST ⦄ := by
    unfold Link.destination
    have ha := a.property
    step*
    all_goals simp only [hb, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i1_post i2_post i3_post
    all_goals subst i_post i1_post i2_post i3_post
    all_goals simp_all
  obtain ⟨r, er, rfl⟩ := ok_of_spec sp
  exact er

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

theorem wrap_eth (s : Link M A N O N6 R6 D6 W OU) (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (out : Slice U8) (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
      (do
        let o ← Link.destination mi s (.V4 a)
        match o with
        | none => ok (s, out)
        | some dst => do
          let i ← ether_type (.V4 a)
          let out1 ← write_header out dst s.address i
          ok (s, out1)) := by
  cases s
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved
  simp [hop, Std.bind_ok, Machines.call_time_eq]
  rfl

/-- On the Ethernet medium, `wrap` at any time `now` for a unit to an IPv4
next hop that `header` answered for writes the Ethernet header in front of
the unit; `header` asks for at least 60 octets, and the frame, padded with
zero octets to that least length as core's join pads it, is one
`Eth.SendsIpv4` allows for the datagram over every RFC 826 table holding
the cache entries live at the link's own time: the cache `v` that its
neighbour arena holds, in any memory `mi`. The broadcast reading includes
the link's configured directed broadcasts. -/
theorem wrap_sends (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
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
    ∃ out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
        ok (s, out') ∧ hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4 st tbl ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val) := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (destination_v4_spec mi s v hv bcast hb a)
  have resolved : ∃ x, r = some x ∧ hd = LinkEffect.resolvedHeader := by
    cases (LinkEffect.header_effect mi s rq _).mp answered with
    | bare _ ip => rw [eth] at ip; cases ip
    | v4 _ _ hop' send =>
      rw [hop] at hop'
      cases hop'
      cases send with
      | resolved dest _ =>
        rw [er] at dest
        cases Result.ok_injective dest
        exact ⟨_, rfl, rfl⟩
    | v6 _ _ hop' _ => rw [hop] at hop'; cases hop'
  obtain ⟨x, rfl, rfl⟩ := resolved
  · have h14 : (HEADER : Usize).val = 14 := by simp [HEADER]
    have h60 : (MIN_FRAME : Usize).val = 60 := by simp [MIN_FRAME]
    simp only [LinkEffect.resolvedHeader, h14, h60] at room ⊢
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
    refine ⟨out', ?_, by simp, by simp, hlen, hdrop, ?_⟩
    · rw [wrap_eth mi s now rq out a eth hop, er]
      simp only [ether_type, Std.bind_ok, ew]
    · refine ⟨hrd, macOf x, macOf s.address, by rw [macOf_toList, hw], ?_, ?_⟩
      · obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
          have ha := a.property
          match h : a.val, ha with
          | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
        rcases hr x rfl with ⟨hb, rfl⟩ | ⟨hm, hxv⟩ | ⟨n, hn, hna, h0, hnt, rfl⟩
        · right; left
          refine ⟨hb, ?_⟩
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
            simp [macOf]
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

end Memory

end LinkStationSend

