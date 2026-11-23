import DhcpOptionKind
import DhcpDecode
import DhcpDerived

/-! # Soundness of the DHCP message encoder and reply option ordering

Proves the pure `#![no_std]` wire encoder (`write_fixed`, `validate_options`,
`emit_direct`, `emit_allocated`, `encode_message_padded`, `encode_message`)
and reply option ordering (`order_reply_options`) in `protocols/dhcp/src/dhcp.rs`
against the wire format, encoding, and reply ordering rules of `DhcpProtoSpec`:

* `encode_message_padded_sound` / `encode_message_sound`: any payload emitted by
  `encode_message_padded` or `encode_message` satisfies `Dhcp.Conforms`,
  `Dhcp.EncodeOk`, `Dhcp.PadsAfterEnd`, and `Dhcp.DatagramSizeOk`.
* On the direct path (in particular whenever `fixed.overload = .None`), the
  emitted payload additionally satisfies `Dhcp.Whole` for every option of length
  ≤ 255, `Dhcp.SplitsOnlyForced`, and (when `Dhcp.TextNulFree`) `Dhcp.EncodingShould`.
* `order_reply_options_spec`: `order_reply_options` permutes `options` without
  changing any entry's code or bytes, places subnet mask (option 1) before router
  (option 3) when both exist, and places requested options in
  `Dhcp.normalizePrl` order — yielding `Dhcp.InRequestedOrder`,
  `Dhcp.ServerBytesMust`, `Dhcp.ServerOrderMust`, and `Dhcp.ReplyOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Generic slice, array, and list helpers -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases hm : x.match with
  | ok a =>
    have hx : x = ok a := Result.match.isOk.mp hm
    rw [hx, bind_ok] at h
    exact ⟨a, hx, h⟩
  | vis e k =>
    have hx : x = .vis e k := Result.match.isVis.mp hm
    rw [hx, bind_vis] at h
    have := congrArg Result.match h
    simp only [Result.match.vis, Result.match.ok] at this
    cases this
  | div =>
    have hx : x = .div := Result.match.isDiv.mp hm
    rw [hx, bind_div] at h
    have := congrArg Result.match h
    simp only [Result.match.div, Result.match.ok] at this
    cases this

theorem fail_ne_ok {α : Type} (e : Error) (y : α) : (Result.fail e : Result α) ≠ ok y := by
  intro h
  have := congrArg Result.match h
  simp only [Result.match.fail, Result.match.ok] at this
  cases this

theorem usize_add_of_ok {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have he := UScalar.add_equiv x y
  rw [h, Result.match.ok] at he
  exact he.2.1

theorem usize_mul_of_ok {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  have he := UScalar.mul_equiv x y
  have h' : UScalar.mul x y = ok z := h
  rw [h', Result.match.ok] at he
  exact he.2.1

theorem slice_idx {α : Type _} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem slice_update_ok {α : Type} (s : Slice α) (i : Usize) (v : α)
    (h : i.val < s.val.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.val = s.val.set i.val v := by
  obtain ⟨s', hs', hs'v⟩ := Library.ok_of_spec (Slice.update_spec s i v (by simpa using h))
  exact ⟨s', hs', by rw [hs'v]; simp⟩

theorem slice_index_mut_ok {α : Type} (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧
      x = s.val[i.val]'h ∧ ∀ v, (back v).val = s.val.set i.val v := by
  obtain ⟨p, hm, hxv, hbv⟩ := Library.ok_of_spec
    (Slice.index_mut_usize_spec s i (by simpa using h))
  exact ⟨p.1, p.2, hm, by simpa using hxv, fun v => by rw [hbv]; simp⟩

theorem array_idx {α : Type _} {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact h)) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

theorem array_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (h : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  obtain ⟨a', ha', ha'v⟩ := Library.ok_of_spec (Array.update_spec a i v (by simpa using hi))
  exact ⟨a', ha', by rw [ha'v]; simp⟩

theorem array_index_mut_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = ok (x, back) ∧
      x = a.val[i.val]'(by rw [a.property]; exact h) ∧
      ∀ v, (back v).val = a.val.set i.val v := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  obtain ⟨p, hm, hxv, hbv⟩ := Library.ok_of_spec
    (Array.index_mut_usize_spec a i (by simpa using hi))
  exact ⟨p.1, p.2, hm, by simpa using hxv, fun v => by rw [hbv]; simp⟩

theorem range_to_index (s : Slice U8) (b : Usize) (hb : b.val ≤ s.val.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
        { «end» := b } = ok r ∧ r.val = s.val.take b.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact ⟨_, rfl, by simp [List.slice]⟩
  · rename_i hn
    exact absurd hb hn

theorem copy_from_slice_ok (dst src : Slice U8) (heq : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
  unfold core.slice.Slice.copy_from_slice
  have hlen : Slice.len dst = Slice.len src := UScalar.eq_of_val_eq heq
  simp [hlen]

theorem slice_fill_ok (dst : Slice U8) (v : U8) :
    ∃ r, core.slice.Slice.fill core.clone.CloneU8 dst v = ok r ∧
      r.val = List.replicate dst.val.length v := by
  have hclone : core.clone.CloneU8.clone v ⦃ fun v' => v' = v ⦄ :=
    (WP.spec_ok v).mpr rfl
  obtain ⟨r, hr, -, hval⟩ := Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 dst v hclone)
  exact ⟨r, hr, hval⟩

theorem setSlice_eq_append {α : Type _} (l sub : List α) (a : Nat)
    (h : a + sub.length ≤ l.length) :
    List.setSlice! l a sub = l.take a ++ sub ++ l.drop (a + sub.length) := by
  apply List.ext_getElem
  · simp [List.length_setSlice!]; omega
  · intro i hi1 hi2
    rw [List.length_setSlice!] at hi1
    have hi_set : i < (List.setSlice! l a sub).length := by rw [List.length_setSlice!]; exact hi1
    have hopt : ∀ x : α, (List.setSlice! l a sub)[i]? = some x → (List.setSlice! l a sub)[i]'hi_set = x := by
      intro x hx
      rw [List.getElem?_eq_getElem hi_set, Option.some.injEq] at hx
      exact hx
    by_cases h1 : i < a
    · apply hopt
      rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), List.getElem?_eq_getElem hi1]
      congr 1
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · by_cases h2 : i < a + sub.length
      · apply hopt
        rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega⟩,
          List.getElem?_eq_getElem (by omega : i - a < sub.length)]
        congr 1
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [Nat.min_eq_left (by omega : a ≤ l.length)]
      · apply hopt
        rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega), List.getElem?_eq_getElem hi1]
        congr 1
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : a ≤ l.length),
          List.getElem_drop]
        congr 1; omega

theorem slice_append_mid {α : Type _} (pre mid suf : List α) :
    (pre ++ mid ++ suf).slice pre.length (pre.length + mid.length) = mid := by
  simp only [List.slice, List.append_assoc, List.drop_left]
  have hsub : pre.length + mid.length - pre.length = mid.length := by omega
  rw [hsub, List.take_left]

theorem slice_append_left {α : Type _} (l sub : List α) (a p q : Nat)
    (h : a + sub.length ≤ l.length) (hq : q ≤ a) :
    (l.take a ++ sub ++ l.drop (a + sub.length)).slice p q = l.slice p q := by
  simp only [List.slice]
  by_cases hp : p ≤ q
  · have hlen : (l.take a).length = a := by simp; omega
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hlen]; omega), List.take_drop]
    have hmin : min (p + (q - p)) a = p + (q - p) := Nat.min_eq_left (by omega)
    rw [List.take_take, hmin, List.take_drop]
  · have : q - p = 0 := by omega
    simp [this]

theorem slice_append_right {α : Type _} (l sub : List α) (a p q : Nat)
    (h : a + sub.length ≤ l.length) (hp : a + sub.length ≤ p) :
    (l.take a ++ sub ++ l.drop (a + sub.length)).slice p q = l.slice p q := by
  simp only [List.slice]
  have hlen : (l.take a ++ sub).length = a + sub.length := by simp; omega
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; exact hp), List.nil_append,
    hlen, List.drop_drop]
  have : a + sub.length + (p - (a + sub.length)) = p := by omega
  rw [this]

theorem set_preserves_slice_left {α : Type _} (l : List α) (k : Nat) (v : α) (p q : Nat)
    (hq : q ≤ k) : (l.set k v).slice p q = l.slice p q := by
  apply List.ext_getElem
  · simp [List.slice]
  · intro i h1 h2
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    have hlt : p + i < k := by
      simp only [List.slice, List.length_take, List.length_drop, List.length_set] at h1
      omega
    rw [List.getElem_set_ne (by omega)]

theorem set_preserves_slice_right {α : Type _} (l : List α) (k : Nat) (v : α) (p q : Nat)
    (hp : k < p) : (l.set k v).slice p q = l.slice p q := by
  apply List.ext_getElem
  · simp [List.slice]
  · intro i h1 h2
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

theorem slice_eq_of_getElem {α : Type _} (l1 l2 : List α) (p q : Nat)
    (hl1 : q ≤ l1.length) (hl2 : q ≤ l2.length)
    (heq : ∀ i (_ : p ≤ i) (_ : i < q), l1[i]'(by omega) = l2[i]'(by omega)) :
    l1.slice p q = l2.slice p q := by
  apply List.ext_getElem
  · simp [List.slice]; omega
  · intro i h1 h2
    simp only [List.slice, List.length_take, List.length_drop] at h1
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    exact heq (p + i) (by omega) (by omega)

theorem drop_eq_of_getElem {α : Type _} (l1 l2 : List α) (p : Nat)
    (hlen : l1.length = l2.length)
    (heq : ∀ i (hi : i < l1.length), p ≤ i → l1[i]'hi = l2[i]'(by omega)) :
    l1.drop p = l2.drop p := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_drop]
    exact heq (p + i) (by simp at h1; omega) (by omega)

theorem take_eq_of_getElem {α : Type _} (l1 l2 : List α) (q : Nat)
    (hq1 : q ≤ l1.length) (hq2 : q ≤ l2.length)
    (heq : ∀ i (_ : i < q), l1[i]'(by omega) = l2[i]'(by omega)) :
    l1.take q = l2.take q := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hq1, Nat.min_eq_left hq2]
  · intro i h1 h2
    simp only [List.getElem_take]
    exact heq i (by simp at h1; omega)

theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-! ## `write_be16`, `write_be32`, and `no_nul` -/

theorem write_be16_spec (out : Slice U8) (pos : Usize) (v : U16)
    (h : pos.val + 2 ≤ out.val.length) :
    ∃ out', dhcp.write_be16 out pos v = ok out' ∧
      out'.val.length = out.val.length ∧
      (out'.val[pos.val]!).val = v.val / 256 ∧
      (out'.val[pos.val + 1]!).val = v.val % 256 ∧
      (∀ j (_ : j < out.val.length), j ≠ pos.val → j ≠ pos.val + 1 →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.write_be16
  obtain ⟨hi, hhi, hhiv⟩ := Library.ok_of_spec
    (U16.ShiftRight_IScalar_spec (x := v) (y := 8#i32) (by decide) (by decide))
  rw [hhi, bind_ok, lift, bind_ok]
  obtain ⟨out1, hout1, hout1v⟩ := slice_update_ok out pos (UScalar.cast .U8 hi) (by omega)
  rw [hout1, bind_ok]
  obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
  rw [hp1, bind_ok, lift, bind_ok]
  obtain ⟨out2, hout2, hout2v⟩ := slice_update_ok out1 p1 (UScalar.cast .U8 v)
    (by rw [hout1v, List.length_set]; omega)
  rw [hout2]
  have hlen1 : out1.val.length = out.val.length := by rw [hout1v, List.length_set]
  have hlen : out2.val.length = out.val.length := by rw [hout2v, List.length_set, hlen1]
  have hvlt : v.val < 65536 := by
    have := v.hmax; simpa [UScalarTy.numBits] using this
  have hhiv' : hi.val = v.val / 256 := by
    have h1 : hi.val = v.val >>> 8 := hhiv.1
    rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have hset_ne : ∀ (l : List U8) (k j : Nat) (x : U8), k ≠ j → j < l.length → (l.set k x)[j]! = l[j]! := by
    intro l k j x hne hj
    rw [getElem!_pos (l.set k x) j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne, ← getElem!_pos l j hj]
  have hset_self : ∀ (l : List U8) (k : Nat) (x : U8), k < l.length → (l.set k x)[k]! = x := by
    intro l k x hk
    rw [getElem!_pos (l.set k x) k (by rw [List.length_set]; exact hk), List.getElem_set_self]
  refine ⟨out2, rfl, hlen, ?_, ?_, ?_⟩
  · rw [hout2v, hset_ne _ _ _ _ (by omega) (by omega), hout1v, hset_self _ _ _ (by omega),
      UScalar.cast_val_eq, hhiv']
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  · rw [hout2v, ← hp1v', hset_self _ _ _ (by omega), UScalar.cast_val_eq]
    simp [UScalarTy.numBits]
  · intro j hj h0 h1
    rw [hout2v, hset_ne _ _ _ _ (by omega) (by omega), hout1v, hset_ne _ _ _ _ (by omega) hj]

theorem write_be32_spec (out : Slice U8) (pos : Usize) (v : U32)
    (h : pos.val + 4 ≤ out.val.length) :
    ∃ out', dhcp.write_be32 out pos v = ok out' ∧
      out'.val.length = out.val.length ∧
      (out'.val[pos.val]!).val = v.val / 2 ^ 24 ∧
      (out'.val[pos.val + 1]!).val = (v.val / 2 ^ 16) % 256 ∧
      (out'.val[pos.val + 2]!).val = (v.val / 2 ^ 8) % 256 ∧
      (out'.val[pos.val + 3]!).val = v.val % 256 ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos.val + 4 ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.write_be32
  obtain ⟨r24, hr24, hr24v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 24#i32) (by decide) (by decide))
  obtain ⟨r16, hr16, hr16v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 16#i32) (by decide) (by decide))
  obtain ⟨r8, hr8, hr8v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 8#i32) (by decide) (by decide))
  obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 3#usize) (by scalar_tac))
  have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
  have hp2v' : p2.val = pos.val + 2 := by simpa using hp2v
  have hp3v' : p3.val = pos.val + 3 := by simpa using hp3v
  obtain ⟨out1, hout1, hout1v⟩ := slice_update_ok out pos (UScalar.cast .U8 r24) (by omega)
  have hlen1 : out1.val.length = out.val.length := by rw [hout1v, List.length_set]
  obtain ⟨out2, hout2, hout2v⟩ := slice_update_ok out1 p1 (UScalar.cast .U8 r16) (by omega)
  have hlen2 : out2.val.length = out.val.length := by rw [hout2v, List.length_set, hlen1]
  obtain ⟨out3, hout3, hout3v⟩ := slice_update_ok out2 p2 (UScalar.cast .U8 r8) (by omega)
  have hlen3 : out3.val.length = out.val.length := by rw [hout3v, List.length_set, hlen2]
  obtain ⟨out4, hout4, hout4v⟩ := slice_update_ok out3 p3 (UScalar.cast .U8 v) (by omega)
  have hlen : out4.val.length = out.val.length := by rw [hout4v, List.length_set, hlen3]
  rw [hr24, bind_ok, lift, bind_ok, hout1, bind_ok, hr16, bind_ok, hp1, bind_ok, lift, bind_ok,
    hout2, bind_ok, hr8, bind_ok, hp2, bind_ok, lift, bind_ok, hout3, bind_ok, hp3, bind_ok,
    lift, bind_ok, hout4]
  have hvlt : v.val < 2 ^ 32 := by
    have := v.hmax; simpa [UScalarTy.numBits] using this
  have h24 : r24.val = v.val / 2 ^ 24 := by
    have h1 : r24.val = v.val >>> 24 := hr24v.1; rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have h16 : r16.val = v.val / 2 ^ 16 := by
    have h1 : r16.val = v.val >>> 16 := hr16v.1; rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have h8 : r8.val = v.val / 2 ^ 8 := by
    have h1 : r8.val = v.val >>> 8 := hr8v.1; rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have hset_ne : ∀ (l : List U8) (k j : Nat) (x : U8), k ≠ j → j < l.length → (l.set k x)[j]! = l[j]! := by
    intro l k j x hne hj
    rw [getElem!_pos (l.set k x) j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne, ← getElem!_pos l j hj]
  have hset_self : ∀ (l : List U8) (k : Nat) (x : U8), k < l.length → (l.set k x)[k]! = x := by
    intro l k x hk
    rw [getElem!_pos (l.set k x) k (by rw [List.length_set]; exact hk), List.getElem_set_self]
  refine ⟨out4, rfl, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hout4v, hset_ne _ _ _ _ (by omega) (by omega), hout3v, hset_ne _ _ _ _ (by omega) (by omega),
      hout2v, hset_ne _ _ _ _ (by omega) (by omega), hout1v, hset_self _ _ _ (by omega),
      UScalar.cast_val_eq, h24]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  · rw [hout4v, hset_ne _ _ _ _ (by omega) (by omega), hout3v, hset_ne _ _ _ _ (by omega) (by omega),
      hout2v, ← hp1v', hset_self _ _ _ (by omega), UScalar.cast_val_eq, h16]
    simp [UScalarTy.numBits]
  · rw [hout4v, hset_ne _ _ _ _ (by omega) (by omega), hout3v, ← hp2v',
      hset_self _ _ _ (by omega), UScalar.cast_val_eq, h8]
    simp [UScalarTy.numBits]
  · rw [hout4v, ← hp3v', hset_self _ _ _ (by omega), UScalar.cast_val_eq]
    simp [UScalarTy.numBits]
  · intro j hj hout
    rw [hout4v, hset_ne _ _ _ _ (by omega) (by omega), hout3v, hset_ne _ _ _ _ (by omega) (by omega),
      hout2v, hset_ne _ _ _ _ (by omega) (by omega), hout1v, hset_ne _ _ _ _ (by omega) (by omega)]

theorem w16_of_bytes (l : List U8) (pos : Nat) (v : U16) (h : pos + 2 ≤ l.length)
    (h0 : (l[pos]!).val = v.val / 256)
    (h1 : (l[pos + 1]!).val = v.val % 256) :
    w16 l pos = v.val := by
  unfold w16
  rw [getD_eq l pos (by omega), getD_eq l (pos + 1) (by omega),
    ← getElem!_pos l pos (by omega), ← getElem!_pos l (pos + 1) (by omega), h0, h1]
  omega

theorem w32_of_bytes (l : List U8) (pos : Nat) (v : U32) (h : pos + 4 ≤ l.length)
    (h0 : (l[pos]!).val = v.val / 2 ^ 24)
    (h1 : (l[pos + 1]!).val = (v.val / 2 ^ 16) % 256)
    (h2 : (l[pos + 2]!).val = (v.val / 2 ^ 8) % 256)
    (h3 : (l[pos + 3]!).val = v.val % 256) :
    w32 l pos = v.val := by
  unfold w32 w16
  rw [getD_eq l pos (by omega), getD_eq l (pos + 1) (by omega),
    getD_eq l (pos + 2) (by omega), getD_eq l (pos + 3) (by omega),
    ← getElem!_pos l pos (by omega), ← getElem!_pos l (pos + 1) (by omega),
    ← getElem!_pos l (pos + 2) (by omega), ← getElem!_pos l (pos + 3) (by omega),
    h0, h1, h2, h3]
  omega

private theorem no_nul_loop_spec (s : Slice U8) :
    ∀ k (i : Usize), s.val.length - i.val = k → i.val ≤ s.val.length →
      dhcp.no_nul_loop s i = ok (decide (∀ j (hj : j < s.val.length), i.val ≤ j → s.val[j]'hj ≠ 0#u8)) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [dhcp.no_nul_loop]
    have hnot : ¬ (i < Slice.len s) := by change ¬ (i.val < s.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq]
    symm; exact decide_eq_true (fun j hj hge => by omega)
  | succ k ih =>
    intro i hk hi
    have hlt : i.val < s.val.length := by omega
    have hlt_u : i < Slice.len s := hlt
    rw [dhcp.no_nul_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [slice_idx s i hlt, bind_ok]
    by_cases h0 : s.val[i.val]'hlt = 0#u8
    · simp only [h0, ↓reduceIte, Result.ok.injEq]
      symm; exact decide_eq_false (fun hall => hall i.val hlt (Nat.le_refl _) h0)
    · simp only [h0, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), Result.ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hall j hj hge
        by_cases hji : j = i.val
        · subst hji; exact h0
        · exact hall j hj (by omega)
      · intro hall j hj hge
        exact hall j hj (by omega)

theorem no_nul_spec (s : Slice U8) :
    dhcp.no_nul s = ok (decide (0 ∉ wire s)) := by
  unfold dhcp.no_nul
  rw [no_nul_loop_spec s s.val.length 0#usize (by simp) (by simp), Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hall hmem
    rw [wire, List.mem_map] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    apply hall j hj (by simp)
    apply (DhcpArea.u8_eq_iff _ _).mpr
    exact congrArg UInt8.toNat hxeq
  · intro hnot j hj _ heq
    apply hnot
    rw [wire, List.mem_map]
    refine ⟨s.val[j]'hj, List.getElem_mem hj, ?_⟩
    rw [heq]; rfl

/-! ## `write_header_bytes` and `write_fixed` -/

/-- The fixed header bytes of `out` match `fixed`, `sname`, `file`, and the magic cookie. -/
structure HeaderWritten (fixed : dhcp.Fixed) (sname file : Slice U8) (l : List U8) : Prop where
  len : 240 ≤ l.length
  hdr : HeaderIs l fixed.header
  chaddr : l.slice 28 44 = fixed.chaddr.val
  sname_text : fixed.overload = .None ∨ fixed.overload = .File →
    l.slice 44 108 = sname.val ++ List.replicate (64 - sname.val.length) 0#u8
  file_text : fixed.overload = .None ∨ fixed.overload = .Sname →
    l.slice 108 236 = file.val ++ List.replicate (128 - file.val.length) 0#u8
  cookie : l.slice 236 240 = [99#u8, 130#u8, 83#u8, 99#u8]

theorem overload_sname_spec (ov : dhcp.Overload) :
    dhcp.Overload.sname ov = ok (Dhcp.usesSname (ovOf ov)) := by
  cases ov <;> rfl

theorem overload_file_spec (ov : dhcp.Overload) :
    dhcp.Overload.file ov = ok (Dhcp.usesFile (ovOf ov)) := by
  cases ov <;> rfl

theorem overload_octet_spec (ov : dhcp.Overload) :
    dhcp.overload_octet ov = ok (match ov with
      | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8) := by
  cases ov <;> rfl

private theorem copy_text_field_step (buf txt : Slice U8) (start : Usize) (fieldEnd : Nat)
    (hstart : start.val + txt.val.length ≤ fieldEnd) (hend : fieldEnd ≤ buf.val.length)
    (hzero : buf.val.slice (start.val + txt.val.length) fieldEnd =
      List.replicate (fieldEnd - start.val - txt.val.length) 0#u8) :
    ∃ out',
      (let i := Slice.len txt
       do
       let i1 ← start + i
       let (s5, back2) ← core.slice.index.Slice.index_mut
         (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
         { start := start, «end» := i1 }
       let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 txt
       ok (back2 s6)) = ok out' ∧
      out'.val.length = buf.val.length ∧
      out'.val.take start.val = buf.val.take start.val ∧
      out'.val.drop fieldEnd = buf.val.drop fieldEnd ∧
      out'.val.slice start.val fieldEnd =
        txt.val ++ List.replicate (fieldEnd - start.val - txt.val.length) 0#u8 := by
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := start) (y := Slice.len txt) (by scalar_tac))
  have hi1v' : i1.val = start.val + txt.val.length := by
    have h1 : i1.val = start.val + txt.val.length := hi1v; exact h1
  obtain ⟨s5, back2, hmut2, hs5v, hback2⟩ :=
    DhcpValues.range_index_mut buf start i1 (by omega) (by omega)
  have hs5_len : s5.val.length = txt.val.length := by
    rw [hs5v, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hcp2 := copy_from_slice_ok s5 txt hs5_len
  obtain ⟨out', hout_eq⟩ : ∃ x, x = back2 txt := ⟨_, rfl⟩
  have houtv : out'.val = buf.val.take start.val ++ txt.val ++ buf.val.drop (start.val + txt.val.length) := by
    have h1 := hback2 txt; rw [← hout_eq] at h1
    rw [h1, setSlice_eq_append _ _ start.val (by omega)]
  have hlen : out'.val.length = buf.val.length := by
    rw [houtv, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨out', ?_, hlen, ?_, ?_, ?_⟩
  · simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut2
    simp [hi1, hmut2, hcp2, hout_eq]
  · rw [houtv, List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_self]
  · have hlen_pre : (buf.val.take start.val ++ txt.val).length = start.val + txt.val.length := by
      rw [List.length_append, List.length_take]; omega
    rw [houtv, List.drop_append, List.drop_eq_nil_of_le (by rw [hlen_pre]; omega),
      List.nil_append, hlen_pre, List.drop_drop]
    congr 1; omega
  · have hlA : (out'.val.slice start.val (start.val + txt.val.length)).length = txt.val.length := by
      rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
    have hlB : (out'.val.slice (start.val + txt.val.length) fieldEnd).length =
        fieldEnd - start.val - txt.val.length := by
      rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
    have hslice : out'.val.slice start.val fieldEnd =
        out'.val.slice start.val (start.val + txt.val.length) ++
          out'.val.slice (start.val + txt.val.length) fieldEnd := by
      apply List.ext_getElem
      · rw [List.length_append, hlA, hlB, DhcpValues.slice_length _ _ _ (by omega)]; omega
      · intro j hj1 hj2
        rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
        by_cases hlt : j < txt.val.length
        · rw [List.getElem_append_left (by omega)]
          simp only [List.slice, List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by omega)]
          simp only [List.slice, List.getElem_take, List.getElem_drop]
          congr 1
          have hlA' : (List.take (start.val + txt.val.length - start.val) (List.drop start.val out'.val)).length =
              txt.val.length := hlA
          omega
    rw [hslice, houtv]
    have hmid : (buf.val.take start.val ++ txt.val ++ buf.val.drop (start.val + txt.val.length)).slice
        start.val (start.val + txt.val.length) = txt.val := by
      have h1 := slice_append_mid (buf.val.take start.val) txt.val (buf.val.drop (start.val + txt.val.length))
      have hlt : (buf.val.take start.val).length = start.val := by rw [List.length_take]; omega
      simpa only [hlt] using h1
    rw [hmid, slice_append_right _ _ start.val (start.val + txt.val.length) fieldEnd (by omega) (le_refl _), hzero]

theorem write_header_bytes_spec (fixed : dhcp.Fixed) (sname file out : Slice U8)
    (hlen : 240 ≤ out.val.length)
    (hsname : Dhcp.usesSname (ovOf fixed.overload) = false → sname.val.length ≤ 63)
    (hfile : Dhcp.usesFile (ovOf fixed.overload) = false → file.val.length ≤ 127) :
    ∃ out', dhcp.write_header_bytes fixed sname file out = ok out' ∧
      out'.val.length = out.val.length ∧
      HeaderWritten fixed sname file out'.val ∧
      (∀ j (_ : j < out.val.length), 240 ≤ j → out'.val[j]! = out.val[j]!) := by
  obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out 0#usize fixed.header.op (by simp; omega)
  have hl1 : o1.val.length = out.val.length := by rw [ho1v, List.length_set]
  obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 1#usize fixed.header.htype (by simp; omega)
  have hl2 : o2.val.length = out.val.length := by rw [ho2v, List.length_set, hl1]
  obtain ⟨o3, ho3, ho3v⟩ := slice_update_ok o2 2#usize fixed.header.hlen (by simp; omega)
  have hl3 : o3.val.length = out.val.length := by rw [ho3v, List.length_set, hl2]
  obtain ⟨o4, ho4, ho4v⟩ := slice_update_ok o3 3#usize fixed.header.hops (by simp; omega)
  have hl4 : o4.val.length = out.val.length := by rw [ho4v, List.length_set, hl3]
  obtain ⟨o5, ho5, hl5, hx0, hx1, hx2, hx3, hxp⟩ :=
    write_be32_spec o4 4#usize fixed.header.xid (by simp; omega)
  obtain ⟨o6, ho6, hl6, hs0, hs1, hsp⟩ :=
    write_be16_spec o5 8#usize fixed.header.secs (by simp; omega)
  obtain ⟨o7, ho7, hl7, hf0, hf1, hfp⟩ :=
    write_be16_spec o6 10#usize fixed.header.flags (by simp; omega)
  obtain ⟨o8, ho8, hl8, hc0, hc1, hc2, hc3, hcp⟩ :=
    write_be32_spec o7 12#usize fixed.header.ciaddr (by simp; omega)
  obtain ⟨o9, ho9, hl9, hy0, hy1, hy2, hy3, hyp⟩ :=
    write_be32_spec o8 16#usize fixed.header.yiaddr (by simp; omega)
  obtain ⟨o10, ho10, hl10, hsi0, hsi1, hsi2, hsi3, hsip⟩ :=
    write_be32_spec o9 20#usize fixed.header.siaddr (by simp; omega)
  obtain ⟨o11, ho11, hl11, hg0, hg1, hg2, hg3, hgp⟩ :=
    write_be32_spec o10 24#usize fixed.header.giaddr (by simp; omega)
  have hl11' : o11.val.length = out.val.length := by omega
  have hch_at : dhcp.CHADDR_AT.val = 28 := by simp [dhcp.CHADDR_AT]
  have hsn_at : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
  have hfi_at : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  obtain ⟨s, back, hmut, hsv, hback⟩ :=
    DhcpValues.range_index_mut o11 dhcp.CHADDR_AT dhcp.SNAME_AT (by omega) (by omega)
  have hs_len : s.val.length = (Array.to_slice fixed.chaddr).val.length := by
    rw [hsv, DhcpValues.slice_length _ _ _ (by omega), Array.val_to_slice, fixed.chaddr.property]
    simp [hch_at, hsn_at]
  have hcopy := copy_from_slice_ok s (Array.to_slice fixed.chaddr) hs_len
  obtain ⟨o12, ho12_eq⟩ : ∃ x, x = back (Array.to_slice fixed.chaddr) := ⟨_, rfl⟩
  have ho12v : o12.val = o11.val.take 28 ++ fixed.chaddr.val ++ o11.val.drop 44 := by
    have h1 := hback (Array.to_slice fixed.chaddr)
    rw [← ho12_eq, Array.val_to_slice, hch_at] at h1
    rw [h1, setSlice_eq_append _ _ 28 (by rw [fixed.chaddr.property]; simp; omega)]
    rw [fixed.chaddr.property]; simp
  have hl12 : o12.val.length = out.val.length := by
    rw [ho12v, List.length_append, List.length_append, List.length_take, List.length_drop,
      fixed.chaddr.property]; simp; omega
  obtain ⟨s3, back1, hmut1, hs3v, hback1⟩ :=
    DhcpValues.range_index_mut o12 dhcp.SNAME_AT dhcp.OPTIONS_AT (by omega) (by omega)
  obtain ⟨s4, hs4, hs4v⟩ := slice_fill_ok s3 0#u8
  have hs3_len : s3.val.length = 192 := by
    rw [hs3v, DhcpValues.slice_length _ _ _ (by omega)]; omega
  obtain ⟨o12z, ho12z_eq⟩ : ∃ x, x = back1 s4 := ⟨_, rfl⟩
  have ho12zv : o12z.val = o12.val.take 44 ++ List.replicate 192 0#u8 ++ o12.val.drop 236 := by
    have h1 := hback1 s4
    rw [← ho12z_eq, hs4v, hs3_len, hsn_at] at h1
    rw [h1, setSlice_eq_append _ _ 44 (by rw [List.length_replicate]; omega), List.length_replicate]
  have hl12z : o12z.val.length = out.val.length := by
    rw [ho12zv, List.length_append, List.length_append, List.length_take, List.length_replicate,
      List.length_drop]; omega
  have ho12z_zero : ∀ p q, 44 ≤ p → p ≤ q → q ≤ 236 →
      o12z.val.slice p q = List.replicate (q - p) 0#u8 := by
    intro p q hp hpq hq
    apply List.ext_getElem
    · rw [DhcpValues.slice_length _ _ _ (by omega), List.length_replicate]
    · intro j hj1 hj2
      rw [List.length_replicate] at hj2
      simp only [List.slice, List.getElem_take, List.getElem_drop, List.getElem_replicate]
      rw [← getElem!_pos _ _ (by omega), ho12zv,
        getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
        List.getElem_append_right (by rw [List.length_take]; omega),
        List.getElem_replicate]
  -- sname branch
  have hstep_sn : ∃ o13,
      (if Dhcp.usesSname (ovOf fixed.overload) = true then ok o12z
       else do
         let i := Slice.len sname
         let i1 ← dhcp.SNAME_AT + i
         let (s5, back2) ← core.slice.index.Slice.index_mut
           (core.slice.index.SliceIndexRangeUsizeSlice U8) o12z
           { start := dhcp.SNAME_AT, «end» := i1 }
         let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 sname
         ok (back2 s6)) = ok o13 ∧
      o13.val.length = out.val.length ∧
      o13.val.take 44 = o12z.val.take 44 ∧
      o13.val.drop 108 = o12z.val.drop 108 ∧
      (Dhcp.usesSname (ovOf fixed.overload) = false →
        o13.val.slice 44 108 = sname.val ++ List.replicate (64 - sname.val.length) 0#u8) := by
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true => exact ⟨o12z, rfl, hl12z, rfl, rfl, fun h => by cases h⟩
    | false =>
      have hsn_le := hsname hsu
      have hzero_sn : o12z.val.slice (44 + sname.val.length) 108 =
          List.replicate (108 - 44 - sname.val.length) 0#u8 := by
        have hz := ho12z_zero (44 + sname.val.length) 108 (by omega) (by omega) (by omega)
        have hsub : 108 - (44 + sname.val.length) = 108 - 44 - sname.val.length := by omega
        rwa [hsub] at hz
      obtain ⟨o13, ho13, hl13, hpre, hsuf, hsl⟩ := copy_text_field_step o12z sname dhcp.SNAME_AT 108
        (by omega) (by omega) (by rw [hsn_at]; exact hzero_sn)
      rw [hsn_at] at hpre hsl
      exact ⟨o13, by simpa only [Bool.false_eq_true, ↓reduceIte] using ho13,
        by omega, hpre, hsuf, fun _ => hsl⟩
  obtain ⟨o13, ho13, hl13, ho13_pre, ho13_suf, ho13_sn⟩ := hstep_sn
  -- file branch
  have hstep_fi : ∃ o14,
      (if Dhcp.usesFile (ovOf fixed.overload) = true then ok o13
       else do
         let i := Slice.len file
         let i1 ← dhcp.FILE_AT + i
         let (s5, back2) ← core.slice.index.Slice.index_mut
           (core.slice.index.SliceIndexRangeUsizeSlice U8) o13
           { start := dhcp.FILE_AT, «end» := i1 }
         let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 file
         ok (back2 s6)) = ok o14 ∧
      o14.val.length = out.val.length ∧
      o14.val.take 108 = o13.val.take 108 ∧
      o14.val.drop 236 = o13.val.drop 236 ∧
      (Dhcp.usesFile (ovOf fixed.overload) = false →
        o14.val.slice 108 236 = file.val ++ List.replicate (128 - file.val.length) 0#u8) := by
    cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
    | true => exact ⟨o13, rfl, hl13, rfl, rfl, fun h => by cases h⟩
    | false =>
      have hfi_le := hfile hfu
      have hzero_fi : o13.val.slice (108 + file.val.length) 236 =
          List.replicate (128 - file.val.length) 0#u8 := by
        have hsame : o13.val.slice (108 + file.val.length) 236 =
            o12z.val.slice (108 + file.val.length) 236 := by
          simp only [List.slice]
          have h1 : o13.val.drop (108 + file.val.length) = (o13.val.drop 108).drop file.val.length := by
            rw [List.drop_drop]
          have h2 : o12z.val.drop (108 + file.val.length) = (o12z.val.drop 108).drop file.val.length := by
            rw [List.drop_drop]
          rw [h1, h2, ho13_suf]
        rw [hsame]
        have hz := ho12z_zero (108 + file.val.length) 236 (by omega) (by omega) (by omega)
        have hsub : 236 - (108 + file.val.length) = 128 - file.val.length := by omega
        rwa [hsub] at hz
      obtain ⟨o14, ho14, hl14, hpre, hsuf, hsl⟩ := copy_text_field_step o13 file dhcp.FILE_AT 236
        (by omega) (by omega) (by rw [hfi_at]; exact hzero_fi)
      rw [hfi_at] at hpre hsl
      exact ⟨o14, by simpa only [Bool.false_eq_true, ↓reduceIte] using ho14,
        by omega, hpre, hsuf, fun _ => hsl⟩
  obtain ⟨o14, ho14, hl14, ho14_pre, ho14_suf, ho14_fi⟩ := hstep_fi
  -- Magic cookie
  obtain ⟨o15, ho15, ho15v⟩ := slice_update_ok o14 dhcp.OPTIONS_AT 99#u8 (by omega)
  obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 1#usize) (by rw [hop_at]; scalar_tac))
  obtain ⟨c2, hc2, hc2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 2#usize) (by rw [hop_at]; scalar_tac))
  obtain ⟨c3, hc3, hc3v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 3#usize) (by rw [hop_at]; scalar_tac))
  have hc1v' : c1.val = 237 := by have h1 : c1.val = dhcp.OPTIONS_AT.val + 1 := hc1v; omega
  have hc2v' : c2.val = 238 := by have h1 : c2.val = dhcp.OPTIONS_AT.val + 2 := hc2v; omega
  have hc3v' : c3.val = 239 := by have h1 : c3.val = dhcp.OPTIONS_AT.val + 3 := hc3v; omega
  obtain ⟨o16, ho16, ho16v⟩ := slice_update_ok o15 c1 130#u8 (by rw [ho15v, List.length_set]; omega)
  obtain ⟨o17, ho17, ho17v⟩ := slice_update_ok o16 c2 83#u8 (by rw [ho16v, ho15v, List.length_set, List.length_set]; omega)
  obtain ⟨o18, ho18, ho18v⟩ := slice_update_ok o17 c3 99#u8 (by rw [ho17v, ho16v, ho15v, List.length_set, List.length_set, List.length_set]; omega)
  have hl18 : o18.val.length = out.val.length := by
    rw [ho18v, ho17v, ho16v, ho15v, List.length_set, List.length_set, List.length_set, List.length_set]; exact hl14
  have heval : dhcp.write_header_bytes fixed sname file out = ok o18 := by
    unfold dhcp.write_header_bytes
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut hmut1 ho13 ho14
    simp [ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hmut,
      lift, hcopy, ← ho12_eq, hmut1, hs4, ← ho12z_eq, overload_sname_spec, ho13,
      overload_file_spec, ho14, ho15, hc1, ho16, hc2, ho17, hc3, ho18]
  rw [heval]
  have hset_ne : ∀ (l : List U8) (k j : Nat) (v : U8), j < l.length → j ≠ k →
      (l.set k v)[j]! = l[j]! := by
    intro l k j v hj hne
    rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne.symm,
      ← getElem!_pos l j hj]
  -- Pointwise agreement helpers (using getElem!)
  have hpre28 : ∀ j (_ : j < 28), o18.val[j]! = o11.val[j]! := by
    intro j hj
    have hl15 : o15.val.length = out.val.length := by rw [ho15v, List.length_set, hl14]
    have hl16 : o16.val.length = out.val.length := by rw [ho16v, List.length_set, hl15]
    have hl17 : o17.val.length = out.val.length := by rw [ho17v, List.length_set, hl16]
    have h18 : o18.val[j]! = o14.val[j]! := by
      rw [ho18v, hset_ne _ _ _ _ (by omega) (by omega),
        ho17v, hset_ne _ _ _ _ (by omega) (by omega),
        ho16v, hset_ne _ _ _ _ (by omega) (by omega),
        ho15v, hset_ne _ _ _ _ (by omega) (by omega)]
    have h14 : o14.val[j]! = o13.val[j]! := by
      have := congrArg (fun l => l[j]?) ho14_pre
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_take, if_pos (by omega),
        List.getElem?_eq_getElem (by omega : j < o14.val.length),
        List.getElem?_eq_getElem (by omega : j < o13.val.length), Option.some.injEq] at this
      rw [getElem!_pos o14.val j (by omega), getElem!_pos o13.val j (by omega)]; exact this
    have h13 : o13.val[j]! = o12z.val[j]! := by
      have := congrArg (fun l => l[j]?) ho13_pre
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_take, if_pos (by omega),
        List.getElem?_eq_getElem (by omega : j < o13.val.length),
        List.getElem?_eq_getElem (by omega : j < o12z.val.length), Option.some.injEq] at this
      rw [getElem!_pos o13.val j (by omega), getElem!_pos o12z.val j (by omega)]; exact this
    rw [h18, h14, h13, ho12zv,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o12.val j (by omega), ho12v,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o11.val j (by omega)]
  have hpre11 : ∀ j (_ : j < 4), o11.val[j]! = o4.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega),
      hfp j (by omega) (by simp; omega) (by simp; omega),
      hsp j (by omega) (by simp; omega) (by simp; omega), hxp j (by omega) (by simp; omega)]
  have hpre4_8 : ∀ j (_ : 4 ≤ j ∧ j < 8), o11.val[j]! = o5.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega),
      hfp j (by omega) (by simp; omega) (by simp; omega),
      hsp j (by omega) (by simp; omega) (by simp; omega)]
  have hpre8_10 : ∀ j (_ : 8 ≤ j ∧ j < 10), o11.val[j]! = o6.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega),
      hfp j (by omega) (by simp; omega) (by simp; omega)]
  have hpre10_12 : ∀ j (_ : 10 ≤ j ∧ j < 12), o11.val[j]! = o7.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega)]
  have hpre12_16 : ∀ j (_ : 12 ≤ j ∧ j < 16), o11.val[j]! = o8.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega)]
  have hpre16_20 : ∀ j (_ : 16 ≤ j ∧ j < 20), o11.val[j]! = o9.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega)]
  have hpre20_24 : ∀ j (_ : 20 ≤ j ∧ j < 24), o11.val[j]! = o10.val[j]! := by
    intro j hj
    rw [hgp j (by omega) (by simp; omega)]
  refine ⟨o18, rfl, hl18, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- HeaderIs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_eq _ 0 (by omega), ← getElem!_pos _ _ (by omega), hpre28 0 (by omega), hpre11 0 (by omega),
        ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp),
        ← getElem!_pos _ _ (by omega), ho3v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by simp), ← getElem!_pos _ _ (by omega), ho2v,
        getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp),
        ← getElem!_pos _ _ (by omega), ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_self]
    · rw [getD_eq _ 1 (by omega), ← getElem!_pos _ _ (by omega), hpre28 1 (by omega), hpre11 1 (by omega),
        ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp),
        ← getElem!_pos _ _ (by omega), ho3v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by simp), ← getElem!_pos _ _ (by omega), ho2v,
        getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
    · rw [getD_eq _ 2 (by omega), ← getElem!_pos _ _ (by omega), hpre28 2 (by omega), hpre11 2 (by omega),
        ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp),
        ← getElem!_pos _ _ (by omega), ho3v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_self]
    · rw [getD_eq _ 3 (by omega), ← getElem!_pos _ _ (by omega), hpre28 3 (by omega), hpre11 3 (by omega),
        ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
    · symm; apply w32_of_bytes _ 4 _ (by omega)
      · rw [hpre28 4 (by omega), hpre4_8 4 (by omega)]; exact hx0
      · rw [hpre28 5 (by omega), hpre4_8 5 (by omega)]; exact hx1
      · rw [hpre28 6 (by omega), hpre4_8 6 (by omega)]; exact hx2
      · rw [hpre28 7 (by omega), hpre4_8 7 (by omega)]; exact hx3
    · symm; apply w16_of_bytes _ 8 _ (by omega)
      · rw [hpre28 8 (by omega), hpre8_10 8 (by omega)]; exact hs0
      · rw [hpre28 9 (by omega), hpre8_10 9 (by omega)]; exact hs1
    · symm; apply w16_of_bytes _ 10 _ (by omega)
      · rw [hpre28 10 (by omega), hpre10_12 10 (by omega)]; exact hf0
      · rw [hpre28 11 (by omega), hpre10_12 11 (by omega)]; exact hf1
    · symm; apply w32_of_bytes _ 12 _ (by omega)
      · rw [hpre28 12 (by omega), hpre12_16 12 (by omega)]; exact hc0
      · rw [hpre28 13 (by omega), hpre12_16 13 (by omega)]; exact hc1
      · rw [hpre28 14 (by omega), hpre12_16 14 (by omega)]; exact hc2
      · rw [hpre28 15 (by omega), hpre12_16 15 (by omega)]; exact hc3
    · symm; apply w32_of_bytes _ 16 _ (by omega)
      · rw [hpre28 16 (by omega), hpre16_20 16 (by omega)]; exact hy0
      · rw [hpre28 17 (by omega), hpre16_20 17 (by omega)]; exact hy1
      · rw [hpre28 18 (by omega), hpre16_20 18 (by omega)]; exact hy2
      · rw [hpre28 19 (by omega), hpre16_20 19 (by omega)]; exact hy3
    · symm; apply w32_of_bytes _ 20 _ (by omega)
      · rw [hpre28 20 (by omega), hpre20_24 20 (by omega)]; exact hsi0
      · rw [hpre28 21 (by omega), hpre20_24 21 (by omega)]; exact hsi1
      · rw [hpre28 22 (by omega), hpre20_24 22 (by omega)]; exact hsi2
      · rw [hpre28 23 (by omega), hpre20_24 23 (by omega)]; exact hsi3
    · symm; apply w32_of_bytes _ 24 _ (by omega)
      · rw [hpre28 24 (by omega)]; exact hg0
      · rw [hpre28 25 (by omega)]; exact hg1
      · rw [hpre28 26 (by omega)]; exact hg2
      · rw [hpre28 27 (by omega)]; exact hg3
  · -- chaddr
    rw [ho18v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho17v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho16v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho15v, set_preserves_slice_left _ _ _ _ _ (by omega)]
    have h1 : o14.val.slice 28 44 = o12.val.slice 28 44 := by
      apply slice_eq_of_getElem _ _ 28 44 (by omega) (by omega)
      intro j hj1 hj2
      have ha : o14.val[j]'(by omega) = o13.val[j]'(by omega) := by
        have := congrArg (fun l => l[j]?) ho14_pre
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_take, if_pos (by omega),
          List.getElem?_eq_getElem (by omega : j < o14.val.length),
          List.getElem?_eq_getElem (by omega : j < o13.val.length), Option.some.injEq] at this
        exact this
      have hb : o13.val[j]'(by omega) = o12z.val[j]'(by omega) := by
        have := congrArg (fun l => l[j]?) ho13_pre
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_take, if_pos (by omega),
          List.getElem?_eq_getElem (by omega : j < o13.val.length),
          List.getElem?_eq_getElem (by omega : j < o12z.val.length), Option.some.injEq] at this
        exact this
      rw [ha, hb, ← getElem!_pos _ _ (by omega), ho12zv,
        getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    rw [h1, ho12v]
    have hm := slice_append_mid (o11.val.take 28) fixed.chaddr.val (o11.val.drop 44)
    have hlt28 : (o11.val.take 28).length = 28 := by rw [List.length_take]; omega
    have hch16 : fixed.chaddr.val.length = 16 := fixed.chaddr.property
    simpa only [hlt28, hch16] using hm
  · -- sname_text
    intro hov
    have hsf : Dhcp.usesSname (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [ho18v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho17v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho16v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho15v, set_preserves_slice_left _ _ _ _ _ (by omega)]
    have h1 : o14.val.slice 44 108 = o13.val.slice 44 108 := by
      apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
      intro j hj1 hj2
      have := congrArg (fun l => l[j]?) ho14_pre
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_take, if_pos (by omega),
        List.getElem?_eq_getElem (by omega : j < o14.val.length),
        List.getElem?_eq_getElem (by omega : j < o13.val.length), Option.some.injEq] at this
      exact this
    rw [h1]; exact ho13_sn hsf
  · -- file_text
    intro hov
    have hff : Dhcp.usesFile (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [ho18v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho17v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho16v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho15v, set_preserves_slice_left _ _ _ _ _ (by omega)]
    exact ho14_fi hff
  · -- cookie
    apply List.ext_getElem
    · rw [DhcpValues.slice_length _ _ _ (by omega)]; simp
    · intro j hj1 hj2
      simp only [List.length_cons, List.length_nil] at hj2
      simp only [List.slice, List.getElem_take, List.getElem_drop]
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [ho18v, List.getElem_set_ne (by omega : c3.val ≠ 236),
          ho17v, List.getElem_set_ne (by omega : c2.val ≠ 236),
          ho16v, List.getElem_set_ne (by omega : c1.val ≠ 236),
          ho15v, ← hop_at, List.getElem_set_self]; rfl
      · simp only [ho18v, List.getElem_set_ne (by omega : c3.val ≠ 237),
          ho17v, List.getElem_set_ne (by omega : c2.val ≠ 237),
          ho16v, ← hc1v', List.getElem_set_self]; rfl
      · simp only [ho18v, List.getElem_set_ne (by omega : c3.val ≠ 238),
          ho17v, ← hc2v', List.getElem_set_self]; rfl
      · simp only [ho18v, ← hc3v', List.getElem_set_self]; rfl
  · -- tail preserved for j ≥ 240
    intro j hj hge
    have h18 : o18.val[j]! = o14.val[j]! := by
      rw [ho18v, getElem!_pos _ _ (by rw [List.length_set, ho17v, List.length_set, ho16v, List.length_set, ho15v, List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos _ _ (by rw [ho17v, List.length_set, ho16v, List.length_set, ho15v, List.length_set]; omega),
        ho17v, getElem!_pos _ _ (by rw [List.length_set, ho16v, List.length_set, ho15v, List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos _ _ (by rw [ho16v, List.length_set, ho15v, List.length_set]; omega),
        ho16v, getElem!_pos _ _ (by rw [List.length_set, ho15v, List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos _ _ (by rw [ho15v, List.length_set]; omega),
        ho15v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos _ _ (by omega)]
    have h14 : o14.val[j]! = o13.val[j]! := by
      have := congrArg (fun l => l[j - 236]?) ho14_suf
      rw [List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : 236 + (j - 236) < o14.val.length),
        List.getElem?_eq_getElem (by omega : 236 + (j - 236) < o13.val.length),
        Option.some.injEq] at this
      have heq : 236 + (j - 236) = j := by omega
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simpa only [heq] using this
    have h13 : o13.val[j]! = o12z.val[j]! := by
      have := congrArg (fun l => l[j - 108]?) ho13_suf
      rw [List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : 108 + (j - 108) < o13.val.length),
        List.getElem?_eq_getElem (by omega : 108 + (j - 108) < o12z.val.length),
        Option.some.injEq] at this
      have heq : 108 + (j - 108) = j := by omega
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simpa only [heq] using this
    have h12z : o12z.val[j]! = o12.val[j]! := by
      rw [ho12zv, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
      simp only [List.length_append, List.length_take, List.length_replicate,
        Nat.min_eq_left (by omega : 44 ≤ o12.val.length), List.getElem_drop]
      rw [← getElem!_pos _ _ (by omega)]; congr 1; omega
    have h12 : o12.val[j]! = o11.val[j]! := by
      rw [ho12v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega)]
      simp only [List.length_append, List.length_take, fixed.chaddr.property,
        Nat.min_eq_left (by omega : 28 ≤ o11.val.length), List.getElem_drop]
      rw [← getElem!_pos _ _ (by omega)]; congr 1; simp; omega
    rw [h18, h14, h13, h12z, h12,
      hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega),
      hfp j (by omega) (by simp; omega) (by simp; omega),
      hsp j (by omega) (by simp; omega) (by simp; omega),
      hxp j (by omega) (by simp; omega),
      ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp; omega),
      ← getElem!_pos _ _ (by omega), ho3v, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (by simp; omega), ← getElem!_pos _ _ (by omega), ho2v,
      getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp; omega),
      ← getElem!_pos _ _ (by omega), ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (by simp; omega), ← getElem!_pos _ _ hj]

/-- Preconditions checked by `write_fixed`. -/
structure FixedInputsOk (fixed : dhcp.Fixed) (sname file out : Slice U8) : Prop where
  room : 240 ≤ out.val.length
  op : fixed.header.op.val = 1 ∨ fixed.header.op.val = 2
  hlen : fixed.header.hlen.val ≤ 16
  sname : Dhcp.usesSname (ovOf fixed.overload) = false → sname.val.length ≤ 63 ∧ 0 ∉ wire sname
  file : Dhcp.usesFile (ovOf fixed.overload) = false → file.val.length ≤ 127 ∧ 0 ∉ wire file

theorem write_fixed_spec (fixed : dhcp.Fixed) (sname file out : Slice U8) :
    ∃ r out', dhcp.write_fixed fixed sname file out = ok (r, out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () => FixedInputsOk fixed sname file out ∧
          HeaderWritten fixed sname file out'.val ∧
          (∀ j (_ : j < out.val.length), 240 ≤ j → out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ FixedInputsOk fixed sname file out := by
  unfold dhcp.write_fixed
  have hmin : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  by_cases h1 : Slice.len out < dhcp.MIN_MESSAGE
  · have hlt : out.val.length < 240 := by
      have := (UScalar.lt_equiv _ _).mp h1; rw [hmin] at this; exact this
    simp only [h1, ↓reduceIte]
    exact ⟨_, out, rfl, rfl, fun hf => by have := hf.room; omega⟩
  have hroom : 240 ≤ out.val.length := by
    have : ¬ out.val.length < dhcp.MIN_MESSAGE.val := fun h => h1 ((UScalar.lt_equiv _ _).mpr h)
    omega
  simp only [h1, ↓reduceIte, known_op_spec, bind_ok]
  by_cases hop : fixed.header.op.val = 1 ∨ fixed.header.op.val = 2
  · simp only [hop, decide_true, ↓reduceIte]
    by_cases hh : fixed.header.hlen > 16#u8
    · have hgt : 16 < fixed.header.hlen.val := hh
      simp only [hh, ↓reduceIte]
      exact ⟨_, out, rfl, rfl, fun hf => by have := hf.hlen; omega⟩
    have hhle : fixed.header.hlen.val ≤ 16 := by
      have : ¬ 16 < fixed.header.hlen.val := hh; omega
    simp only [hh, ↓reduceIte, overload_sname_spec, bind_ok]
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true =>
      simp only [↓reduceIte, overload_file_spec, bind_ok]
      cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
          (fun h => by rw [hsu] at h; cases h) (fun h => by rw [hfu] at h; cases h)
        rw [hout', bind_ok]
        exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun h => by rw [hsu] at h; cases h),
          (fun h => by rw [hfu] at h; cases h)⟩, hhdr, htail⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hfl : Slice.len file > 127#usize
        · have hgt : 127 < file.val.length := hfl
          simp only [hfl, ↓reduceIte]
          exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.file hfu).1; omega⟩
        have hfle : file.val.length ≤ 127 := by
          have : ¬ 127 < file.val.length := hfl; omega
        simp only [hfl, ↓reduceIte, no_nul_spec, bind_ok]
        by_cases hfn : 0 ∉ wire file
        · simp only [decide_eq_true hfn, ↓reduceIte]
          obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
            (fun h => by rw [hsu] at h; cases h) (fun _ => hfle)
          rw [hout', bind_ok]
          exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun h => by rw [hsu] at h; cases h),
            (fun _ => ⟨hfle, hfn⟩)⟩, hhdr, htail⟩
        · simp only [decide_eq_false hfn, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, out, rfl, rfl, fun hf => hfn (hf.file hfu).2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsl : Slice.len sname > 63#usize
      · have hgt : 63 < sname.val.length := hsl
        simp only [hsl, ↓reduceIte]
        exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.sname hsu).1; omega⟩
      have hsle : sname.val.length ≤ 63 := by
        have : ¬ 63 < sname.val.length := hsl; omega
      simp only [hsl, ↓reduceIte, no_nul_spec, bind_ok]
      by_cases hsn : 0 ∉ wire sname
      · simp only [decide_eq_true hsn, ↓reduceIte, overload_file_spec, bind_ok]
        cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
            (fun _ => hsle) (fun h => by rw [hfu] at h; cases h)
          rw [hout', bind_ok]
          exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun _ => ⟨hsle, hsn⟩),
            (fun h => by rw [hfu] at h; cases h)⟩, hhdr, htail⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hfl : Slice.len file > 127#usize
          · have hgt : 127 < file.val.length := hfl
            simp only [hfl, ↓reduceIte]
            exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.file hfu).1; omega⟩
          have hfle : file.val.length ≤ 127 := by
            have : ¬ 127 < file.val.length := hfl; omega
          simp only [hfl, ↓reduceIte]
          by_cases hfn : 0 ∉ wire file
          · simp only [decide_eq_true hfn, ↓reduceIte]
            obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
              (fun _ => hsle) (fun _ => hfle)
            rw [hout', bind_ok]
            exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun _ => ⟨hsle, hsn⟩),
              (fun _ => ⟨hfle, hfn⟩)⟩, hhdr, htail⟩
          · simp only [decide_eq_false hfn, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, out, rfl, rfl, fun hf => hfn (hf.file hfu).2⟩
      · simp only [decide_eq_false hsn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, out, rfl, rfl, fun hf => hsn (hf.sname hsu).2⟩
  · simp only [hop, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, out, rfl, rfl, fun hf => hop hf.op⟩

/-! ## TLV and chunk encoding + scan properties -/

/-- Minimum wire cost (tag + length + data) for an option value of length `n`. -/
def minTlvCost (n : Nat) : Nat :=
  if n = 0 then 2 else n + 2 * ((n - 1) / 255 + 1)

theorem min_tlv_cost_spec (len : Usize) (h : minTlvCost len.val ≤ Usize.max) :
    ∃ r, dhcp.min_tlv_cost len = ok r ∧ r.val = minTlvCost len.val := by
  unfold dhcp.min_tlv_cost minTlvCost
  by_cases h0 : len = 0#usize
  · simp only [h0, ↓reduceIte]
    exact ⟨2#usize, rfl, by simp⟩
  · have hpos : 0 < len.val := by
      have : len.val ≠ 0 := fun he => h0 ((usize_eq_iff _ _).mpr he); omega
    have hne0 : ¬ len.val = 0 := by omega
    simp only [h0, hne0, ↓reduceIte]
    unfold minTlvCost at h
    simp only [hne0, ↓reduceIte] at h
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by change 1 ≤ len.val; omega))
    have hiv' : i.val = len.val - 1 := by have h1 := hiv.1; change i.val = len.val - 1 at h1; exact h1
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec (x := i) (y := 255#usize) (by decide))
    have hi1v' : i1.val = (len.val - 1) / 255 := by
      have h1 : i1.val = i.val / 255 := hi1v; omega
    obtain ⟨ch, hch, hchv⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
    have hchv' : ch.val = (len.val - 1) / 255 + 1 := by simpa [hi1v'] using hchv
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := ch) (by scalar_tac))
    have hi2v' : i2.val = 2 * ((len.val - 1) / 255 + 1) := by simpa [hchv'] using hi2v
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := len) (y := i2) (by scalar_tac))
    rw [hi, bind_ok, hi1, bind_ok, hch, bind_ok, hi2, bind_ok, hr]
    exact ⟨r, rfl, by simpa [hi2v'] using hrv⟩

/-- Wire bytes of a single TLV option (for `chunk.length ≤ 255`). -/
def tlvBytes (code : UInt8) (chunk : Dhcp.Bytes) : Dhcp.Bytes :=
  code :: UInt8.ofNat chunk.length :: chunk

theorem tlvBytes_length (code : UInt8) (chunk : Dhcp.Bytes) :
    (tlvBytes code chunk).length = chunk.length + 2 := by
  simp [tlvBytes]

theorem scan_tlv_append (code : UInt8) (chunk tail : Dhcp.Bytes)
    (h0 : code ≠ 0) (h255 : code ≠ 255) (hle : chunk.length ≤ 255) :
    Dhcp.scan (tlvBytes code chunk ++ tail) =
      ⟨(code, chunk) :: (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  unfold tlvBytes
  simp only [List.cons_append]
  rw [scan_option code (UInt8.ofNat chunk.length) (chunk ++ tail) h0 h255]
  have hlen : (UInt8.ofNat chunk.length).toNat = chunk.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hle' : chunk.length ≤ (chunk ++ tail).length := by simp
  simp only [hlen, hle', ↓reduceIte, List.take_left, List.drop_left]

/-- Split a non-empty value into chunks of at most 255 bytes (RFC 3396). -/
def splitChunks : Dhcp.Bytes → List Dhcp.Bytes
  | [] => []
  | b :: rest =>
    let v := b :: rest
    v.take 255 :: splitChunks (v.drop 255)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Instances emitted by `write_chunks` for `(code, v)`. -/
def chunksInsts (code : UInt8) (v : Dhcp.Bytes) : List (UInt8 × Dhcp.Bytes) :=
  if v.isEmpty then [(code, [])]
  else (splitChunks v).map (fun c => (code, c))

/-- Wire bytes emitted by `write_chunks` for `(code, v)`. -/
def chunksBytes (code : UInt8) (v : Dhcp.Bytes) : Dhcp.Bytes :=
  (chunksInsts code v).flatMap (fun p => tlvBytes p.1 p.2)

theorem splitChunks_props (v : Dhcp.Bytes) :
    (∀ c ∈ splitChunks v, c.length ≤ 255) ∧
    (splitChunks v).flatten = v ∧
    (v ≠ [] → (splitChunks v).length = (v.length - 1) / 255 + 1) ∧
    (splitChunks v).length ≤ (v.length + 254) / 255 := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases v with
    | nil => simp [splitChunks]
    | cons b rest =>
      have hdrop_lt : ((b :: rest).drop 255).length < n := by
        rw [List.length_drop, ← hn]; simp
      obtain ⟨ih_le, ih_flat, ih_len, ih_ub⟩ := ih _ hdrop_lt _ rfl
      rw [splitChunks]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · simp
        · exact ih_le c hmem
      · simp only [List.flatten_cons, ih_flat, List.take_append_drop]
      · intro _
        simp only [List.length_cons]
        by_cases hle : (b :: rest).length ≤ 255
        · have hdrop : (b :: rest).drop 255 = [] := List.drop_eq_nil_of_le hle
          rw [hdrop, splitChunks]; simp; omega
        · have hne : (b :: rest).drop 255 ≠ [] := by
            intro he
            have := congrArg List.length he
            rw [List.length_drop, List.length_nil] at this; omega
          rw [ih_len hne, List.length_drop, hn]
          omega
      · simp only [List.length_cons]
        have hdl : ((b :: rest).drop 255).length = n - 255 := by rw [List.length_drop, hn]
        rw [hdl] at ih_ub
        omega

theorem splitChunks_short (v : Dhcp.Bytes) (hne : v ≠ []) (hle : v.length ≤ 255) :
    splitChunks v = [v] := by
  cases v with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [splitChunks]
    have htake : (b :: rest).take 255 = b :: rest := List.take_of_length_le hle
    have hdrop : (b :: rest).drop 255 = [] := List.drop_eq_nil_of_le hle
    rw [htake, hdrop, splitChunks]

theorem chunksInsts_short (code : UInt8) (v : Dhcp.Bytes) (hle : v.length ≤ 255) :
    chunksInsts code v = [(code, v)] := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    simp only [chunksInsts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [splitChunks_short _ (by simp) hle]
    rfl

theorem chunksInsts_nonempty (code : UInt8) (v : Dhcp.Bytes) :
    chunksInsts code v ≠ [] := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    simp [chunksInsts, splitChunks]

theorem chunksInsts_codes (code : UInt8) (v : Dhcp.Bytes) :
    ∀ p ∈ chunksInsts code v, p.1 = code ∧ p.2.length ≤ 255 := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    intro p hp
    simp only [chunksInsts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    exact ⟨rfl, (splitChunks_props (b :: rest)).1 c hc⟩

theorem chunksBytes_length (code : UInt8) (v : Dhcp.Bytes) :
    (chunksBytes code v).length = minTlvCost v.length := by
  cases v with
  | nil => simp [chunksBytes, chunksInsts, tlvBytes, minTlvCost]
  | cons b rest =>
    have hprops := splitChunks_props (b :: rest)
    have hflat_len : ((splitChunks (b :: rest)).map List.length).sum = (b :: rest).length := by
      rw [← List.length_flatten, hprops.2.1]
    have hsum : ∀ cs : List Dhcp.Bytes,
        (cs.flatMap (fun c => tlvBytes code c)).length = (cs.map List.length).sum + 2 * cs.length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, tlvBytes_length, ih,
          List.map_cons, List.sum_cons, List.length_cons]
        omega
    unfold chunksBytes chunksInsts minTlvCost
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatMap_map,
      List.length_cons, Nat.add_one_ne_zero]
    change ((splitChunks (b :: rest)).flatMap (fun c => tlvBytes code c)).length = _
    rw [hsum, hflat_len, hprops.2.2.1 (by simp)]
    simp

theorem scan_insts_flatMap_append (insts : List (UInt8 × Dhcp.Bytes)) (tail : Dhcp.Bytes)
    (hok : ∀ p ∈ insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) :
    Dhcp.scan (insts.flatMap (fun p => tlvBytes p.1 p.2) ++ tail) =
      ⟨insts ++ (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  induction insts with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨c, v⟩ := p
    have hp := hok (c, v) (by simp)
    have hrest : ∀ q ∈ rest, q.1 ≠ 0 ∧ q.1 ≠ 255 ∧ q.2.length ≤ 255 :=
      fun q hq => hok q (by simp [hq])
    simp only [List.flatMap_cons, List.append_assoc]
    rw [scan_tlv_append c v _ hp.1 hp.2.1 hp.2.2, ih hrest]
    rfl

theorem scan_chunks_append (code : UInt8) (v tail : Dhcp.Bytes)
    (h0 : code ≠ 0) (h255 : code ≠ 255) :
    Dhcp.scan (chunksBytes code v ++ tail) =
      ⟨chunksInsts code v ++ (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  apply scan_insts_flatMap_append
  intro p hp
  have h1 := chunksInsts_codes code v p hp
  exact ⟨h1.1 ▸ h0, h1.1 ▸ h255, h1.2⟩

theorem collect_chunksInsts (code c : UInt8) (v : Dhcp.Bytes) :
    Dhcp.collect (chunksInsts code v) c = if c = code then some v else none := by
  cases v with
  | nil =>
    simp only [chunksInsts, List.isEmpty_nil, ↓reduceIte, collect_cons, collect_nil, joinO_none_right]
    by_cases h : code = c
    · subst h; simp
    · have h' : c ≠ code := fun he => h he.symm
      simp [h, h']
  | cons b rest =>
    set v := b :: rest
    have hne : splitChunks v ≠ [] := by simp [splitChunks, v]
    have hflat := (splitChunks_props v).2.1
    rw [collect_eq]
    by_cases h : c = code
    · subst h
      have hfilt : (chunksInsts c v).filter (fun p => p.1 == c) = chunksInsts c v := by
        apply List.filter_eq_self.mpr
        intro p hp; simp [(chunksInsts_codes c v p hp).1]
      rw [hfilt]
      simp only [chunksInsts, v, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_map]
      have hmap : (Prod.snd ∘ fun x : Dhcp.Bytes => (c, x)) = id := rfl
      rw [hmap, List.map_id, joinAll_eq _ hne]
      congr 1
      have hfold : ∀ cs : List Dhcp.Bytes, cs.foldr (fun x acc => x ++ acc) [] = cs.flatten := by
        intro cs; induction cs with | nil => rfl | cons x xs ih => simp [ih]
      rw [hfold, hflat]
    · have hfilt : (chunksInsts code v).filter (fun p => p.1 == c) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        simp only [beq_iff_eq]
        rw [(chunksInsts_codes code v p hp).1]
        exact fun he => h he.symm
      simp [h, hfilt, joinAll]

theorem write_tlv_spec (out : Slice U8) (pos : Usize) (code : U8) (chunk : Slice U8)
    (hle : chunk.val.length ≤ 255) (hroom : pos.val + 2 + chunk.val.length ≤ out.val.length) :
    ∃ pos' out', dhcp.write_tlv out pos code chunk = ok (pos', out') ∧
      pos'.val = pos.val + 2 + chunk.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice pos.val pos'.val).map ofW = tlvBytes (ofW code) (wire chunk) ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out pos code (by omega)
  have hl1 : o1.val.length = out.val.length := by rw [ho1v, List.length_set]
  obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
  obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 p1 (UScalar.cast .U8 (Slice.len chunk)) (by omega)
  have hl2 : o2.val.length = out.val.length := by rw [ho2v, List.length_set, hl1]
  obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  have hp2v' : p2.val = pos.val + 2 := by simpa using hp2v
  obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := p2) (y := Slice.len chunk) (by scalar_tac))
  have hp3v' : p3.val = pos.val + 2 + chunk.val.length := by
    have h1 : p3.val = p2.val + chunk.val.length := hp3v; omega
  obtain ⟨s, back, hmut, hsv, hback⟩ :=
    DhcpValues.range_index_mut o2 p2 p3 (by omega) (by omega)
  have hs_len : s.val.length = chunk.val.length := by
    rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hcp := copy_from_slice_ok s chunk hs_len
  obtain ⟨o3, ho3_eq⟩ : ∃ x, x = back chunk := ⟨_, rfl⟩
  have ho3v : o3.val = o2.val.take p2.val ++ chunk.val ++ o2.val.drop p3.val := by
    have h1 := hback chunk; rw [← ho3_eq] at h1
    rw [h1, setSlice_eq_append _ _ p2.val (by omega)]
    have : p2.val + chunk.val.length = p3.val := by omega
    rw [this]
  have hl3 : o3.val.length = out.val.length := by
    rw [ho3v, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
  have heval : dhcp.write_tlv out pos code chunk = ok (p3, o3) := by
    unfold dhcp.write_tlv
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut
    simp [ho1, hp1, lift, ho2, hp2, hp3, hmut, hcp, ← ho3_eq]
  rw [heval]
  refine ⟨p3, o3, rfl, hp3v', hl3, ?_, ?_⟩
  · -- slice matches tlvBytes
    have hcast : ofW (UScalar.cast .U8 (Slice.len chunk)) = UInt8.ofNat chunk.val.length := by
      apply UInt8.toNat.inj
      show (UScalar.cast .U8 (Slice.len chunk) : U8).val = (UInt8.ofNat chunk.val.length).toNat
      rw [UScalar.cast_val_eq, UInt8.toNat_ofNat']
      simp [UScalarTy.numBits]
    apply List.ext_getElem
    · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega), tlvBytes_length, wire_length]; omega
    · intro j hj1 hj2
      simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
      simp only [List.length_map] at hj1
      rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
      rcases j with _ | _ | k
      · have h0 : o3.val[pos.val + 0]'(by omega) = code := by
          rw [← getElem!_pos o3.val (pos.val + 0) (by omega), Nat.add_zero, ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos o2.val pos.val (by omega), ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos o1.val pos.val (by omega),
            ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [h0]; rfl
      · have h1 : o3.val[pos.val + 1]'(by omega) = UScalar.cast .U8 (Slice.len chunk) := by
          rw [← getElem!_pos o3.val (pos.val + 1) (by omega), ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos o2.val (pos.val + 1) (by omega), ho2v, ← hp1v',
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [h1, hcast]; simp [tlvBytes, wire]
      · have h2 : o3.val[pos.val + (k + 2)]'(by omega) = chunk.val[k]'(by omega) := by
          rw [← getElem!_pos o3.val (pos.val + (k + 2)) (by omega), ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_right (by rw [List.length_take]; omega)]
          simp only [List.length_take, Nat.min_eq_left (by omega : p2.val ≤ o2.val.length)]
          congr 1; omega
        rw [h2]; simp [tlvBytes, wire]
  · intro j hj hout
    rcases hout with hlt | hge
    · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
        ← getElem!_pos o2.val j (by omega), ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos o1.val j (by omega),
        ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos out.val j hj]
    · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take]; omega)]
      simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : p2.val ≤ o2.val.length),
        List.getElem_drop]
      have heq : p3.val + (j - (p2.val + chunk.val.length)) = j := by omega
      rw [← getElem!_pos o2.val _ (by omega), heq, ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos o1.val j (by omega),
        ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos out.val j hj]

private theorem write_chunks_loop_spec (code : U8) (value : Slice U8) :
    ∀ k (out : Slice U8) (pos at_ : Usize),
      value.val.length - at_.val = k →
      at_.val ≤ value.val.length →
      pos.val + (if at_.val = value.val.length then 0 else minTlvCost (value.val.length - at_.val)) ≤ out.val.length →
      ∃ pos' out', dhcp.write_chunks_loop out pos code value at_ = ok (pos', out') ∧
        pos'.val = pos.val + (if at_.val = value.val.length then 0 else minTlvCost (value.val.length - at_.val)) ∧
        out'.val.length = out.val.length ∧
        (out'.val.slice pos.val pos'.val).map ofW =
          (splitChunks ((value.val.drop at_.val).map ofW)).flatMap (fun c => tlvBytes (ofW code) c) ∧
        (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
          out'.val[j]! = out.val[j]!) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro out pos at_ hk hat hroom
    cases k with
    | zero =>
      rw [dhcp.write_chunks_loop]
      have hnot : ¬ (at_ < Slice.len value) := by change ¬ (at_.val < value.val.length); omega
      have heq : at_.val = value.val.length := by omega
      simp only [hnot, ↓reduceIte, heq]
      refine ⟨pos, out, rfl, by omega, rfl, ?_, fun _ _ _ => rfl⟩
      simp [splitChunks, List.slice]
    | succ k' =>
      have hlt : at_.val < value.val.length := by omega
      have hlt_u : at_ < Slice.len value := hlt
      have hne : at_.val ≠ value.val.length := by omega
      simp only [hne, ↓reduceIte] at hroom ⊢
      rw [dhcp.write_chunks_loop]
      simp only [hlt_u, ↓reduceIte]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len value) (y := at_) (by change at_.val ≤ value.val.length; omega))
      have hremv' : rem.val = value.val.length - at_.val := by
        have h1 := hremv.1; change rem.val = value.val.length - at_.val at h1; exact h1
      rw [hrem, bind_ok]
      set take : Usize := if rem < 255#usize then rem else 255#usize
      have htake_eval : (if rem < 255#usize then ok rem else ok 255#usize) = ok take := by
        by_cases h : rem < 255#usize <;> simp [take, h]
      have htake_val : take.val = min (value.val.length - at_.val) 255 := by
        by_cases h : rem < 255#usize
        · have h1 : rem.val < 255 := h; simp [take, h]; omega
        · have h1 : ¬ rem.val < 255 := h; simp [take, h]; omega
      rw [htake_eval, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := take) (by scalar_tac))
      have hi2v' : i2.val = at_.val + take.val := by simpa using hi2v
      rw [hi2, bind_ok]
      obtain ⟨s, hs, hsv⟩ := DhcpValues.range_index value at_ i2 (by omega) (by omega)
      rw [hs, bind_ok]
      have hs_len : s.val.length = take.val := by
        rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      have hcost_step :
          minTlvCost (value.val.length - at_.val) =
            take.val + 2 + (if i2.val = value.val.length then 0 else minTlvCost (value.val.length - i2.val)) := by
        unfold minTlvCost
        by_cases hdone : i2.val = value.val.length
        · simp only [hdone, ↓reduceIte]
          have : value.val.length - at_.val ≤ 255 := by omega
          have : value.val.length - at_.val ≠ 0 := by omega
          simp [this]; omega
        · simp only [hdone, ↓reduceIte]
          have hgt : 255 < value.val.length - at_.val := by omega
          have h1 : value.val.length - at_.val ≠ 0 := by omega
          have h2 : value.val.length - i2.val ≠ 0 := by omega
          have h3 : take.val = 255 := by omega
          simp [h1, h2]; omega
      obtain ⟨pos1, out1, htlv, hpos1v, hl1, htlv_bytes, htlv_pres⟩ :=
        write_tlv_spec out pos code s (by omega) (by omega)
      have hk2 : value.val.length - i2.val < k' + 1 := by omega
      obtain ⟨pos2, out2, hrec, hpos2v, hl2, hrec_bytes, hrec_pres⟩ :=
        ih (value.val.length - i2.val) hk2 out1 pos1 i2 rfl (by omega) (by omega)
      have heval : (do
          let (pos1, out1) ← dhcp.write_tlv out pos code s
          dhcp.write_chunks_loop out1 pos1 code value i2) = ok (pos2, out2) := by
        simp [htlv, hrec]
      rw [heval]
      refine ⟨pos2, out2, rfl, by omega, by omega, ?_, ?_⟩
      · -- combined slice matches splitChunks
        have hdrop_ne : (value.val.drop at_.val).map ofW ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this; omega
        have hsplit : splitChunks ((value.val.drop at_.val).map ofW) =
            wire s :: splitChunks ((value.val.drop i2.val).map ofW) := by
          cases hd : (value.val.drop at_.val).map ofW with
          | nil => exact absurd hd hdrop_ne
          | cons b rest =>
            rw [splitChunks, ← hd]
            congr 1
            · rw [wire, hsv, List.slice, ← List.map_take]
              congr 1; simp [hi2v', htake_val]; omega
            · congr 1
              rw [← List.map_drop, List.drop_drop]
              by_cases hle255 : value.val.length - at_.val ≤ 255
              · have h1 : at_.val + 255 ≥ value.val.length := by omega
                have h2 : i2.val = value.val.length := by omega
                rw [List.drop_eq_nil_of_le h1, h2, List.drop_eq_nil_of_le (le_refl _)]
              · have : i2.val = at_.val + 255 := by omega
                rw [this]
        rw [hsplit, List.flatMap_cons, ← hrec_bytes, ← htlv_bytes]
        have hsplit_slice : out2.val.slice pos.val pos2.val =
            out2.val.slice pos.val pos1.val ++ out2.val.slice pos1.val pos2.val := by
          apply List.ext_getElem
          · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
              DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]
            omega
          · intro j hj1 hj2
            rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
            by_cases hj : j < pos1.val - pos.val
            · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
              simp [List.slice]
            · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
              simp only [List.slice, List.getElem_take, List.getElem_drop, List.length_take,
                List.length_drop]
              congr 1; omega
        rw [hsplit_slice, List.map_append]
        congr 1; congr 1
        apply slice_eq_of_getElem _ _ pos.val pos1.val (by omega) (by omega)
        intro j hj1 hj2
        rw [← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega)]
        exact hrec_pres j (by omega) (Or.inl hj2)
      · intro j hj hout
        rw [hrec_pres j (by omega) (by omega), htlv_pres j hj (by omega)]

theorem write_chunks_spec (out : Slice U8) (pos : Usize) (code : U8) (value : Slice U8)
    (hroom : pos.val + minTlvCost value.val.length ≤ out.val.length) :
    ∃ pos' out', dhcp.write_chunks out pos code value = ok (pos', out') ∧
      pos'.val = pos.val + minTlvCost value.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice pos.val pos'.val).map ofW = chunksBytes (ofW code) (wire value) ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.write_chunks
  have hisempty : core.slice.Slice.is_empty value = ok (decide (value.val.length = 0)) := by
    simp [core.slice.Slice.is_empty]
  rw [hisempty, bind_ok]
  by_cases h0 : value.val.length = 0
  · simp only [h0, decide_true, ↓reduceIte, lift, bind_ok]
    have hmt : minTlvCost value.val.length = 2 := by rw [h0]; rfl
    have hnil : value.val = [] := List.eq_nil_of_length_eq_zero h0
    set emptySl := Array.to_slice (Std.Array.empty U8)
    have hemp : emptySl.val = [] := by simp [emptySl, Std.Array.empty]
    obtain ⟨pos', out', htlv, hposv, hl', hbytes, hpres⟩ :=
      write_tlv_spec out pos code emptySl (by rw [hemp]; simp) (by rw [hemp]; simp; omega)
    rw [htlv]
    refine ⟨pos', out', rfl, by rw [hemp] at hposv; simp at hposv; simp only [minTlvCost, ↓reduceIte]; omega, hl', ?_, hpres⟩
    rw [hbytes]
    simp [chunksBytes, chunksInsts, wire, hnil, hemp]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0v : (0#usize).val = 0 := rfl
    have hne0 : (0 : Nat) ≠ value.val.length := Ne.symm h0
    obtain ⟨pos', out', hloop, hposv, hl', hbytes, hpres⟩ :=
      write_chunks_loop_spec code value value.val.length out pos 0#usize (by simp) (by simp)
        (by rw [h0v]; simp only [hne0, ↓reduceIte, Nat.sub_zero]; exact hroom)
    rw [hloop]
    rw [h0v] at hposv hbytes
    simp only [hne0, ↓reduceIte, Nat.sub_zero, List.drop_zero] at hposv hbytes
    refine ⟨pos', out', rfl, hposv, hl', ?_, hpres⟩
    rw [hbytes]
    have hne_val : value.val ≠ [] := fun hn => h0 (by rw [hn]; rfl)
    unfold chunksBytes chunksInsts wire
    have hise : (value.val.map ofW).isEmpty = false := by
      cases hv : value.val with
      | nil => exact absurd hv hne_val
      | cons _ _ => rfl
    rw [hise]
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]

/-! ## `validate_options` specification -/

/-- The option list `options` + `values` is valid for `fixed`: distinct non-zero/non-255 codes,
in-bounds value slices, RFC 2132 valid values, valid option 53 agreeing with `op`, option 52
matching `fixed.overload`, legal broadcast for option 28, and total minimum TLV cost ≤ 65507. -/
structure OptionsValid (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry) (values : Slice U8) : Prop where
  codes_ne : ∀ i (hi : i < options.val.length),
    options.val[i].code ≠ 0#u8 ∧ options.val[i].code ≠ 255#u8
  nodup : (options.val.map (·.code)).Nodup
  bounds : ∀ i (hi : i < options.val.length),
    options.val[i].start.val + options.val[i].len.val ≤ values.val.length
  kind_ok : ∀ i (hi : i < options.val.length) k,
    Dhcp.kindOf (ofW options.val[i].code) = some k →
    (k.decode (entryBytes options.val[i] values)).isSome
  has_53 : ∃ (i : Nat) (hi : i < options.val.length) (t : Dhcp.MessageType),
    options.val[i].code = 53#u8 ∧
    Dhcp.Kind.messageType.decode (entryBytes options.val[i] values) = some (.messageType t) ∧
    (fixed.header.op = 1#u8) = t.fromClient
  ov_52 :
    (fixed.overload = .None → ∀ i (hi : i < options.val.length), options.val[i].code ≠ 52#u8) ∧
    (fixed.overload ≠ .None → ∃ (i : Nat) (hi : i < options.val.length),
      options.val[i].code = 52#u8 ∧
      entryBytes options.val[i] values =
        [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3])
  bcast_ok : ∀ i (hi : i < options.val.length), options.val[i].code = 28#u8 →
    let maskOpt := (options.val.find? (fun e => e.code == 1#u8)).map
      (fun e => Dhcp.word32 (entryBytes e values) 0)
    Dhcp.legalBroadcast maskOpt (Dhcp.word32 (entryBytes options.val[i] values) 0) = true
  cost_le : (options.val.map (fun e => minTlvCost e.len.val)).sum ≤ 65507

private theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro m hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ m := hsub a (by simp)
    have hsub' : ∀ x ∈ rest, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun he => hnd.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih (m.erase a) hnd.2 hsub'
    have hlen : (m.erase a).length + 1 = m.length := by
      rw [List.length_erase_of_mem ha]
      have := List.length_pos_of_mem ha; omega
    simp; omega

theorem optionsValid_length_le (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hv : OptionsValid fixed options values) :
    options.val.length ≤ 254 := by
  have hsub : ∀ c ∈ options.val.map (·.code), c ∈ (List.range 254).map (fun i => U8n (i + 1)) := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have ⟨h0, h255⟩ := hv.codes_ne i hi
    have hne0 : options.val[i].code.val ≠ 0 := fun h => h0 ((DhcpArea.u8_eq_iff _ _).mpr h)
    have hne255 : options.val[i].code.val ≠ 255 := fun h => h255 ((DhcpArea.u8_eq_iff _ _).mpr h)
    have hlt := u8_lt options.val[i].code
    rw [List.mem_map]
    refine ⟨options.val[i].code.val - 1, List.mem_range.mpr (by omega), ?_⟩
    apply UScalar.eq_of_val_eq
    rw [U8n_val]; omega
  have hlen := nodup_length_le_of_subset _ _ hv.nodup hsub
  simpa using hlen

/-- Accumulated state invariant during `validate_options_loop`. -/
private structure ValAccInv (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (k : Nat) : Prop where
  seen_iff : ∀ c : U8, seen.val[c.val]'(by rw [seen.property]; have := u8_lt c; simp; omega) =
    decide (∃ j, j < k ∧ ∃ (hj : j < options.val.length), options.val[j].code = c)
  codes_ne : ∀ j (hj : j < options.val.length), j < k →
    options.val[j].code ≠ 0#u8 ∧ options.val[j].code ≠ 255#u8
  nodup : ((options.val.take k).map (·.code)).Nodup
  bounds : ∀ j (hj : j < options.val.length), j < k →
    options.val[j].start.val + options.val[j].len.val ≤ values.val.length
  kind_ok : ∀ j (hj : j < options.val.length), j < k → ∀ kd,
    Dhcp.kindOf (ofW options.val[j].code) = some kd →
    (kd.decode (entryBytes options.val[j] values)).isSome
  has_53 : acc.has_53 = true ↔ ∃ (j : Nat) (hj : j < options.val.length), j < k ∧ options.val[j].code = 53#u8
  ok_53 : ∀ j (hj : j < options.val.length), j < k → options.val[j].code = 53#u8 →
    ∃ t : Dhcp.MessageType,
      Dhcp.Kind.messageType.decode (entryBytes options.val[j] values) = some (.messageType t) ∧
      (fixed.header.op = 1#u8) = t.fromClient
  has_52 : acc.has_52 = true ↔ ∃ (j : Nat) (hj : j < options.val.length), j < k ∧ options.val[j].code = 52#u8
  ok_52 : ∀ j (hj : j < options.val.length), j < k → options.val[j].code = 52#u8 →
    entryBytes options.val[j] values =
      [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3]
  mask_eq : acc.mask.map (fun w => UInt32.ofNat w.val) =
    ((options.val.take k).find? (fun e => e.code == 1#u8)).map
      (fun e => Dhcp.word32 (entryBytes e values) 0)
  bcast_eq : acc.bcast.map (fun w => UInt32.ofNat w.val) =
    ((options.val.take k).find? (fun e => e.code == 28#u8)).map
      (fun e => Dhcp.word32 (entryBytes e values) 0)
  cost_eq : acc.total_cost.val = ((options.val.take k).map (fun e => minTlvCost e.len.val)).sum
  cost_le : acc.total_cost.val ≤ 65507

theorem usize_max_ge_2_32 : 2 ^ 32 - 1 ≤ Usize.max := by
  scalar_tac

theorem minTlvCost_ge (n : Nat) : n ≤ minTlvCost n := by
  unfold minTlvCost
  split <;> omega

theorem min_tlv_cost_of_ok (len cost : Usize) (h : dhcp.min_tlv_cost len = ok cost) :
    cost.val = minTlvCost len.val := by
  unfold dhcp.min_tlv_cost at h
  by_cases h0 : len = 0#usize
  · simp only [h0, ↓reduceIte, Result.ok.injEq] at h
    subst h
    have hv0 : len.val = 0 := by rw [h0]; rfl
    simp [hv0, minTlvCost]
  · have hne0 : len.val ≠ 0 := fun he => h0 ((usize_eq_iff _ _).mpr he)
    simp only [h0, ↓reduceIte] at h
    obtain ⟨i, hsub, h⟩ := bind_eq_ok h
    have hiv : i.val = len.val - 1 := by
      obtain ⟨i', hi', hi'v⟩ := Library.ok_of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by change 1 ≤ len.val; omega))
      rw [hi', Result.ok.injEq] at hsub; subst hsub
      exact hi'v.1
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec (x := i) (y := 255#usize) (by decide))
    rw [hi1, bind_ok] at h
    have hi1v' : i1.val = (len.val - 1) / 255 := by
      have h1 : i1.val = i.val / 255 := hi1v; omega
    obtain ⟨ch, hch, h⟩ := bind_eq_ok h
    have hchv : ch.val = i1.val + 1 := by simpa using usize_add_of_ok hch
    obtain ⟨i2, hmul, h⟩ := bind_eq_ok h
    have hi2v : i2.val = 2 * ch.val := by simpa using usize_mul_of_ok hmul
    have hcv : cost.val = len.val + i2.val := usize_add_of_ok h
    simp only [minTlvCost, hne0, ↓reduceIte]
    omega

private theorem find?_take_succ_ne {α : Type _} (l : List α) (p : α → Bool) (i : Nat)
    (hi : i < l.length) (hp : p l[i] = false) :
    (l.take (i + 1)).find? p = (l.take i).find? p := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append]
  cases (l.take i).find? p with
  | some x => rfl
  | none => simp [hp]

private theorem find?_take_succ_eq {α : Type _} (l : List α) (p : α → Bool) (i : Nat)
    (hi : i < l.length) (hnone : (l.take i).find? p = none) (hp : p l[i] = true) :
    (l.take (i + 1)).find? p = some l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append, hnone]
  simp [hp]

private theorem find?_take_none_of_nodup (options : Slice dhcp.OptionEntry) (i : Nat)
    (hi : i < options.val.length) (c : U8)
    (hdup : ¬ ∃ j, j < i ∧ ∃ (hj : j < options.val.length), options.val[j].code = c) :
    (options.val.take i).find? (fun x => x.code == c) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take, Nat.min_eq_left (by omega)] at hj
  rw [List.getElem_take]
  simp only [beq_iff_eq]
  intro heq
  exact hdup ⟨j, hj, by omega, heq⟩

private theorem validate_one_option_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (seen seen' : Array Bool 256#usize) (acc acc' : dhcp.ValidatedOptions) (i : Usize)
    (hi : i.val < options.val.length) (hinv : ValAccInv fixed options values seen acc i.val)
    (hok : dhcp.validate_one_option fixed (options.val[i.val]'hi) values seen acc =
      ok (.Ok (), seen', acc')) :
    ValAccInv fixed options values seen' acc' (i.val + 1) := by
  set e := options.val[i.val]'hi
  unfold dhcp.validate_one_option at hok
  by_cases h0255 : e.code = 0#u8 ∨ e.code = 255#u8
  · have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = true := by
      rcases h0255 with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  push Not at h0255
  have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = false := by simp [h0255.1, h0255.2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hok
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  rw [array_idx seen ci (by simp; omega), bind_ok] at hok
  have hseen_val : seen.val[ci.val]'(by rw [seen.property]; simp; omega) =
      decide (∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code) := by
    have h1 := hinv.seen_iff e.code; simpa [hci] using h1
  by_cases hdup : ∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code
  · rw [hseen_val, decide_eq_true hdup] at hok
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  rw [hseen_val, decide_eq_false hdup] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨_, back, hmut, -, hback⟩ := array_index_mut_ok seen ci (by simp; omega)
  simp [hmut] at hok
  set seen1 := back true
  have hseen1v : seen1.val = seen.val.set e.code.val true := by simpa [hci] using hback true
  by_cases hst : values.val.length < e.start.val
  · simp [hst] at hok
  have hst_le : e.start.val ≤ values.val.length := by omega
  simp [hst] at hok
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len values) (y := e.start) (by change e.start.val ≤ values.val.length; omega))
  have hremv' : rem.val = values.val.length - e.start.val := by
    have h1 := hremv.1; change rem.val = values.val.length - e.start.val at h1; exact h1
  rw [hrem, bind_ok] at hok
  by_cases hln : rem.val < e.len.val
  · simp only [hln, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  have hbounds_i : e.start.val + e.len.val ≤ values.val.length := by omega
  simp only [hln, ↓reduceIte] at hok
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  rw [hendp, bind_ok] at hok
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval' : core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := e.start, «end» := endp } values = ok val := hval
  rw [hval', bind_ok] at hok
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by
    simp [wire, entryBytes, hvalv, hendpv']
  obtain ⟨b1, hov, hok⟩ := bind_eq_ok hok
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  | true =>
      simp only [↓reduceIte] at hok
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
      have htake_succ : options.val.take (i.val + 1) = options.val.take i.val ++ [e] :=
        List.take_succ_eq_append_getElem hi
      have hseen1_inv : ∀ c : U8,
          seen1.val[c.val]'(by rw [seen1.property]; have := u8_lt c; simp; omega) =
            decide (∃ j, j < i.val + 1 ∧ ∃ (hj : j < options.val.length), options.val[j].code = c) := by
        intro c
        by_cases hce : c = e.code
        · subst hce; simp only [hseen1v, List.getElem_set_self]
          symm; exact decide_eq_true ⟨i.val, Nat.lt_succ_self _, hi, rfl⟩
        · have hne : c.val ≠ e.code.val := fun h => hce ((DhcpArea.u8_eq_iff _ _).mpr h)
          simp only [hseen1v, List.getElem_set_ne (Ne.symm hne), hinv.seen_iff c]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
          · rintro ⟨j, hj1, hj2, hc⟩
            by_cases hji : j = i.val
            · subst hji; exact absurd hc.symm hce
            · exact ⟨j, by omega, hj2, hc⟩
      have hnodup1 : ((options.val.take (i.val + 1)).map (·.code)).Nodup := by
        rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hinv.nodup, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        rw [List.mem_map] at ha
        obtain ⟨e', he', hcode'⟩ := ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
        rw [List.length_take, Nat.min_eq_left (by omega)] at hj
        rw [List.getElem_take] at hcode'
        exact hdup ⟨j, hj, by omega, hcode'⟩
      have hcost_sum :
          ((options.val.take (i.val + 1)).map (fun x => minTlvCost x.len.val)).sum =
            acc.total_cost.val + minTlvCost e.len.val := by
        rw [htake_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hinv.cost_eq]
      -- Helper: extract cost bound and valid_i once `min_tlv_cost` + addition succeed
      have extract_cost : ∀ (cost : Usize) (tot : Usize),
          dhcp.min_tlv_cost e.len = ok cost →
          cost.val ≤ 65507 - acc.total_cost.val →
          tot.val = acc.total_cost.val + cost.val →
          tot.val = ((options.val.take (i.val + 1)).map (fun x => minTlvCost x.len.val)).sum ∧
          tot.val ≤ 65507 ∧
          ∀ kd, Dhcp.kindOf (ofW e.code) = some kd → (kd.decode (entryBytes e values)).isSome := by
        intro cost tot hmc hle htot
        have hcv := min_tlv_cost_of_ok e.len cost hmc
        have hge := minTlvCost_ge e.len.val
        have hroom_v : val.val.length + 35 ≤ Usize.max := by
          have := usize_max_ge_2_32; omega
        rw [option_valid_spec e.code val hroom_v, hval_wire, Result.ok.injEq] at hov
        refine ⟨by omega, by have := hinv.cost_le; omega, fun kd hkd => ?_⟩
        simpa [hkd] using hov.symm
      obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hinv.cost_le))
      have hremcv' : remc.val = 65507 - acc.total_cost.val := by
        have h1 := hremcv.1; change remc.val = dhcp.MAX_MESSAGE.val - acc.total_cost.val at h1; omega
      by_cases hc52 : e.code = 52#u8
      · simp only [hc52, ↓reduceIte] at hok
        obtain ⟨b0, hv0, hok⟩ := bind_eq_ok hok
        rw [overload_octet_spec, bind_ok] at hok
        set ovb : U8 := match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8
        by_cases hne : b0.val = ovb.val
        swap
        · simp only [hne, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        have hbeq : b0 = ovb := UScalar.eq_of_val_eq hne
        simp only [hne, ↓reduceIte] at hok
        obtain ⟨cost, hmc, hok⟩ := bind_eq_ok hok
        rw [hremc, bind_ok] at hok
        by_cases hgt : remc.val < cost.val
        · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        have hle : cost.val ≤ 65507 - acc.total_cost.val := by omega
        simp only [hgt, ↓reduceIte] at hok
        obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
          (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
        rw [htot, bind_ok] at hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨-, hs', ha'⟩ := hok
        subst seen' acc'
        obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
        have h52_dec := hkind_e .overload (by rw [hc52]; rfl)
        have h52_len : (entryBytes e values).length = 1 := by
          cases h : Dhcp.Kind.overload.decode (entryBytes e values) with
          | none => rw [h] at h52_dec; cases h52_dec
          | some _ =>
            unfold Dhcp.Kind.decode at h
            by_cases hl : Dhcp.Kind.overload.lengthOk (entryBytes e values).length
            · simpa [Dhcp.Kind.lengthOk] using hl
            · simp [hl] at h
        have he_len1 : e.len.val = 1 := by
          rw [← hval_wire, wire_length, hval_len] at h52_len; exact h52_len
        have hb0_eq : val.val[0]'(by omega) = b0 := by
          rw [slice_idx val 0#usize (by simp; omega), Result.ok.injEq] at hv0; exact hv0
        have hentry52 : entryBytes e values =
            [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3] := by
          rw [← hval_wire]
          cases hvlist : val.val with
          | nil => rw [hvlist] at hval_len; simp at hval_len; omega
          | cons x xs =>
            cases xs with
            | cons _ _ => rw [hvlist] at hval_len; simp at hval_len; omega
            | nil =>
              have hx : x = b0 := by simpa [hvlist] using hb0_eq
              rw [wire, hvlist, hx, hbeq]
              simp only [ovb]
              cases fixed.overload <;> rfl
        refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
        · intro j hj hlt
          by_cases hji : j = i.val
          · subst hji; exact h0255
          · exact hinv.codes_ne j hj (by omega)
        · intro j hj hlt
          by_cases hji : j = i.val
          · subst hji; exact hbounds_i
          · exact hinv.bounds j hj (by omega)
        · intro j hj hlt kd hkd
          by_cases hji : j = i.val
          · subst hji; exact hkind_e kd hkd
          · exact hinv.kind_ok j hj (by omega) kd hkd
        · rw [hinv.has_53]; constructor
          · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
          · rintro ⟨j, hj, hlt, hc⟩
            by_cases hji : j = i.val
            · subst hji; rw [hc52] at hc; cases hc
            · exact ⟨j, hj, by omega, hc⟩
        · intro j hj hlt hc
          by_cases hji : j = i.val
          · subst hji; rw [hc52] at hc; cases hc
          · exact hinv.ok_53 j hj (by omega) hc
        · simp only [true_iff]; exact ⟨i.val, hi, Nat.lt_succ_self _, hc52⟩
        · intro j hj hlt hc
          by_cases hji : j = i.val
          · subst hji; exact hentry52
          · exact hinv.ok_52 j hj (by omega) hc
        · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc52])]; exact hinv.mask_eq
        · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc52])]; exact hinv.bcast_eq
      · simp only [hc52, ↓reduceIte] at hok
        by_cases hc53 : e.code = 53#u8
        · simp only [hc53, ↓reduceIte] at hok
          obtain ⟨b0, hv0, hok⟩ := bind_eq_ok hok
          obtain ⟨o, hmt, hok⟩ := bind_eq_ok hok
          cases o with
          | none => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
          | some mt =>
            have hfc : dhcp.MessageType.from_client mt = ok (Dhcp.MessageType.fromClient (typeOf mt)) := by
              cases mt <;> rfl
            simp only [hfc, bind_ok] at hok
            by_cases hdir_eq : decide (fixed.header.op = 1#u8) = Dhcp.MessageType.fromClient (typeOf mt)
            swap
            · simp only [hdir_eq, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
            simp only [hdir_eq, ↓reduceIte] at hok
            obtain ⟨cost, hmc, hok⟩ := bind_eq_ok hok
            rw [hremc, bind_ok] at hok
            by_cases hgt : remc.val < cost.val
            · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
            have hle : cost.val ≤ 65507 - acc.total_cost.val := by omega
            simp only [hgt, ↓reduceIte] at hok
            obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
              (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
            rw [htot, bind_ok] at hok
            simp only [Result.ok.injEq, Prod.mk.injEq] at hok
            obtain ⟨-, hs', ha'⟩ := hok
            subst seen' acc'
            obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
            have h53_dec := hkind_e .messageType (by rw [hc53]; rfl)
            have h53_len : (entryBytes e values).length = 1 := by
              cases h : Dhcp.Kind.messageType.decode (entryBytes e values) with
              | none => rw [h] at h53_dec; cases h53_dec
              | some _ =>
                unfold Dhcp.Kind.decode at h
                by_cases hl : Dhcp.Kind.messageType.lengthOk (entryBytes e values).length
                · simpa [Dhcp.Kind.lengthOk] using hl
                · simp [hl] at h
            have he_len1 : e.len.val = 1 := by
              rw [← hval_wire, wire_length, hval_len] at h53_len; exact h53_len
            have hb0_eq : val.val[0]'(by omega) = b0 := by
              rw [slice_idx val 0#usize (by simp; omega), Result.ok.injEq] at hv0; exact hv0
            have hmt_spec : Dhcp.MessageType.ofCode b0.val = some (typeOf mt) := by
              obtain ⟨r, hr, hrv⟩ := DhcpDecode.of_spec b0
              rw [hr, Result.ok.injEq] at hmt; subst hmt
              simpa [Option.map_some] using hrv.symm
            have hdec53 : Dhcp.Kind.messageType.decode (entryBytes e values) =
                some (.messageType (typeOf mt)) := by
              rw [← hval_wire]
              have hlen1 : (wire val).length = 1 := by rw [wire_length]; omega
              have hba0 : (Dhcp.byteAt (wire val) 0).toNat = b0.val := by
                rw [byteAt_wire val 0 (by omega), hb0_eq]; rfl
              simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen1, hba0, hmt_spec]
            refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact h0255
              · exact hinv.codes_ne j hj (by omega)
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact hbounds_i
              · exact hinv.bounds j hj (by omega)
            · intro j hj hlt kd hkd
              by_cases hji : j = i.val
              · subst hji; exact hkind_e kd hkd
              · exact hinv.kind_ok j hj (by omega) kd hkd
            · simp only [true_iff]; exact ⟨i.val, hi, Nat.lt_succ_self _, hc53⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact ⟨typeOf mt, hdec53, by rw [← hdir_eq]; simp⟩
              · exact hinv.ok_53 j hj (by omega) hc
            · rw [hinv.has_52]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; rw [hc53] at hc; cases hc
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; rw [hc53] at hc; cases hc
              · exact hinv.ok_52 j hj (by omega) hc
            · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc53])]; exact hinv.mask_eq
            · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc53])]; exact hinv.bcast_eq
        · -- Other option code (possibly 1 or 28)
          simp only [hc53, ↓reduceIte] at hok
          have hbe32_word : ∀ (w : U32), dhcp.be32 val 0#usize = ok w → val.val.length = 4 →
              UInt32.ofNat w.val = Dhcp.word32 (entryBytes e values) 0 := by
            intro w hbe h4
            obtain ⟨w', hw', hw'v⟩ := be32_spec val 0#usize (by simp; omega)
            rw [hw', Result.ok.injEq] at hbe; subst hbe
            have hw0 : w'.val = w32 val.val 0 := hw'v
            rw [← hval_wire, word32_wire val 0 (by omega), hw0]
          have hstep_tail : ∀ (acc1 : dhcp.ValidatedOptions),
              acc1.has_52 = acc.has_52 → acc1.has_53 = acc.has_53 →
              acc1.total_cost = acc.total_cost →
              (e.code = 1#u8 → (∀ h4 : val.val.length = 4,
                  acc1.mask.map (fun w => UInt32.ofNat w.val) = some (Dhcp.word32 (entryBytes e values) 0)) ∧
                acc1.bcast = acc.bcast) →
              (e.code = 28#u8 → (∀ h4 : val.val.length = 4,
                  acc1.bcast.map (fun w => UInt32.ofNat w.val) = some (Dhcp.word32 (entryBytes e values) 0)) ∧
                acc1.mask = acc.mask) →
              (e.code ≠ 1#u8 → e.code ≠ 28#u8 → acc1 = acc) →
              (do
                let cost ← dhcp.min_tlv_cost e.len
                let i6 ← dhcp.MAX_MESSAGE - acc1.total_cost
                if cost > i6 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, seen1, acc1)
                else do
                  let i7 ← acc1.total_cost + cost
                  ok (core.result.Result.Ok (), seen1, { acc1 with total_cost := i7 })) =
                ok (core.result.Result.Ok (), seen', acc') →
              ValAccInv fixed options values seen' acc' (i.val + 1) := by
            intro acc1 h52eq h53eq htceq h1eq h28eq hoth hrest
            rw [htceq] at hrest
            obtain ⟨cost, hmc, hrest⟩ := bind_eq_ok hrest
            rw [hremc, bind_ok] at hrest
            by_cases hgt : cost > remc
            · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hrest
            have hle : cost.val ≤ 65507 - acc.total_cost.val := by
              have : ¬ remc.val < cost.val := hgt; omega
            simp only [hgt, ↓reduceIte] at hrest
            obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
              (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
            rw [htot, bind_ok] at hrest
            simp only [Result.ok.injEq, Prod.mk.injEq] at hrest
            obtain ⟨-, hs', ha'⟩ := hrest
            subst seen' acc'
            obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
            refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact h0255
              · exact hinv.codes_ne j hj (by omega)
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact hbounds_i
              · exact hinv.bounds j hj (by omega)
            · intro j hj hlt kd hkd
              by_cases hji : j = i.val
              · subst hji; exact hkind_e kd hkd
              · exact hinv.kind_ok j hj (by omega) kd hkd
            · rw [h53eq, hinv.has_53]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; exact absurd hc hc53
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact absurd hc hc53
              · exact hinv.ok_53 j hj (by omega) hc
            · rw [h52eq, hinv.has_52]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; exact absurd hc hc52
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact absurd hc hc52
              · exact hinv.ok_52 j hj (by omega) hc
            · -- mask_eq
              by_cases hc1 : e.code = 1#u8
              · have hdec1 := hkind_e .subnetMask (by rw [hc1]; rfl)
                have h4 : val.val.length = 4 := by
                  cases h : Dhcp.Kind.subnetMask.decode (entryBytes e values) with
                  | none => rw [h] at hdec1; cases hdec1
                  | some _ =>
                    unfold Dhcp.Kind.decode at h
                    by_cases hl : Dhcp.Kind.subnetMask.lengthOk (entryBytes e values).length
                    · have : (entryBytes e values).length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
                      rw [← hval_wire, wire_length] at this; exact this
                    · simp [hl] at h
                have hnone := find?_take_none_of_nodup options i.val hi 1#u8 (by simpa [hc1] using hdup)
                rw [find?_take_succ_eq options.val _ i.val hi hnone (by simp [e, hc1])]
                exact (h1eq hc1).1 h4
              · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc1])]
                by_cases hc28 : e.code = 28#u8
                · rw [(h28eq hc28).2]; exact hinv.mask_eq
                · rw [hoth hc1 hc28]; exact hinv.mask_eq
            · -- bcast_eq
              by_cases hc28 : e.code = 28#u8
              · have hdec28 := hkind_e .addr (by rw [hc28]; rfl)
                have h4 : val.val.length = 4 := by
                  cases h : Dhcp.Kind.addr.decode (entryBytes e values) with
                  | none => rw [h] at hdec28; cases hdec28
                  | some _ =>
                    unfold Dhcp.Kind.decode at h
                    by_cases hl : Dhcp.Kind.addr.lengthOk (entryBytes e values).length
                    · have : (entryBytes e values).length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
                      rw [← hval_wire, wire_length] at this; exact this
                    · simp [hl] at h
                have hnone := find?_take_none_of_nodup options i.val hi 28#u8 (by simpa [hc28] using hdup)
                rw [find?_take_succ_eq options.val _ i.val hi hnone (by simp [e, hc28])]
                exact (h28eq hc28).1 h4
              · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc28])]
                by_cases hc1 : e.code = 1#u8
                · rw [(h1eq hc1).2]; exact hinv.bcast_eq
                · rw [hoth hc1 hc28]; exact hinv.bcast_eq
          obtain ⟨acc1, hacc1, hok⟩ := bind_eq_ok hok
          by_cases hc1 : e.code = 1#u8
          · simp only [hc1, ↓reduceIte] at hacc1
            obtain ⟨w, hbe, hacc1⟩ := bind_eq_ok hacc1
            rw [Result.ok.injEq] at hacc1; subst hacc1
            exact hstep_tail { acc with mask := some w } rfl rfl rfl
              (fun _ => ⟨fun h4 => by simp [hbe32_word w hbe h4], rfl⟩)
              (fun h28 => by rw [hc1] at h28; cases h28)
              (fun hne1 _ => absurd hc1 hne1) hok
          · simp only [hc1, ↓reduceIte] at hacc1
            by_cases hc28 : e.code = 28#u8
            · simp only [hc28, ↓reduceIte] at hacc1
              obtain ⟨w, hbe, hacc1⟩ := bind_eq_ok hacc1
              rw [Result.ok.injEq] at hacc1; subst hacc1
              exact hstep_tail { acc with bcast := some w } rfl rfl rfl
                (fun h1 => absurd h1 hc1)
                (fun _ => ⟨fun h4 => by simp [hbe32_word w hbe h4], rfl⟩)
                (fun _ hne28 => absurd hc28 hne28) hok
            · simp only [hc28, ↓reduceIte, Result.ok.injEq] at hacc1
              subst hacc1
              exact hstep_tail acc rfl rfl rfl
                (fun h1 => absurd h1 hc1) (fun h28 => absurd h28 hc28) (fun _ _ => rfl) hok

private theorem validate_options_loop_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) :
    ∀ k (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i tc : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      ValAccInv fixed options values seen acc i.val →
      dhcp.validate_options_loop fixed options values seen acc i = ok (.Ok tc) →
      OptionsValid fixed options values ∧
        tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro seen acc i tc hk hi hinv hok
    rw [dhcp.validate_options_loop] at hok
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hieq : i.val = options.val.length := by omega
    simp only [hnot, ↓reduceIte] at hok
    cases h53 : acc.has_53 with
    | false => simp only [h53, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
    | true =>
      simp only [h53, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec] at hok
      by_cases h52ne : acc.has_52 != (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload))
      · simp only [h52ne, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
      have h52eq : acc.has_52 = (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) := by
        by_contra h; exact h52ne (bne_iff_ne.mpr h)
      simp only [h52ne, Bool.false_eq_true, ↓reduceIte] at hok
      have htake : options.val.take i.val = options.val := List.take_of_length_le (by omega)
      have htc_and_bcast : tc = acc.total_cost ∧
          (∀ w, acc.bcast = some w →
            Dhcp.legalBroadcast (acc.mask.map fun m => UInt32.ofNat m.val) (UInt32.ofNat w.val) = true) := by
        cases hbc : acc.bcast with
        | none =>
          rw [hbc] at hok; simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
          exact ⟨hok.symm, fun _ h => by cases h⟩
        | some a =>
          rw [hbc] at hok
          dsimp only at hok
          rw [legal_broadcast_spec, bind_ok] at hok
          cases hlb : Dhcp.legalBroadcast (acc.mask.map fun m => UInt32.ofNat m.val) (UInt32.ofNat a.val) with
          | false => simp only [hlb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
          | true =>
            simp only [hlb, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hok
            exact ⟨hok.symm, fun w hw => by cases hw; exact hlb⟩
      obtain ⟨rfl, hbcast_ok⟩ := htc_and_bcast
      refine ⟨⟨fun j hj => hinv.codes_ne j hj (by omega), ?_, fun j hj => hinv.bounds j hj (by omega),
        fun j hj => hinv.kind_ok j hj (by omega), ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [htake] using hinv.nodup
      · obtain ⟨j, hj, hlt, hc53⟩ := hinv.has_53.mp h53
        obtain ⟨t, hdec, hdir⟩ := hinv.ok_53 j hj hlt hc53
        exact ⟨j, hj, t, hc53, hdec, hdir⟩
      · constructor
        · intro hnone j hj hc52
          have htrue : acc.has_52 = true := hinv.has_52.mpr ⟨j, hj, by omega, hc52⟩
          rw [h52eq, hnone] at htrue; cases htrue
        · intro hne
          have htrue : acc.has_52 = true := by
            rw [h52eq]; cases h : fixed.overload with
            | None => exact absurd h hne
            | File => rfl | Sname => rfl | Both => rfl
          obtain ⟨j, hj, hlt, hc52⟩ := hinv.has_52.mp htrue
          exact ⟨j, hj, hc52, hinv.ok_52 j hj hlt hc52⟩
      · intro j hj hc28
        have hnodup : (options.val.map (·.code)).Nodup := by simpa [htake] using hinv.nodup
        have hfind28 : options.val.find? (fun e => e.code == 28#u8) = some (options.val[j]'hj) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by rw [hc28]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
          rw [Bool.not_eq_true', beq_eq_false_iff_ne]; intro hc'
          rw [List.nodup_iff_injective_getElem] at hnodup
          have heq := @hnodup ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc28] using hc')
          simp at heq; omega
        have hb_eq := hinv.bcast_eq
        rw [htake, hfind28] at hb_eq
        cases hbc : acc.bcast with
        | none => rw [hbc] at hb_eq; cases hb_eq
        | some w =>
          rw [hbc] at hb_eq
          simp only [Option.map_some, Option.some.injEq] at hb_eq
          have hm_eq := hinv.mask_eq
          rw [htake] at hm_eq
          rw [← hm_eq, ← hb_eq]
          exact hbcast_ok w hbc
      · have h1 := hinv.cost_eq; rw [htake] at h1; rw [← h1]; exact hinv.cost_le
      · have h1 := hinv.cost_eq; rw [htake] at h1; exact h1
  | succ k ih =>
    intro seen acc i tc hk hi hinv hok
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.validate_options_loop] at hok
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hok
    obtain ⟨⟨r, seen1, acc1⟩, h1, hok⟩ := bind_eq_ok hok
    cases r with
    | Err e =>
      simp [Library.result_branch_err, Library.result_residual_same] at hok
    | Ok u =>
      cases u
      simp [Library.result_branch_ok] at hok
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok] at hok
      have hinv1 := validate_one_option_of_ok fixed options values seen seen1 acc acc1 i hlt hinv h1
      exact ih seen1 acc1 i2 tc (by omega) (by omega) (by simpa [hi2v'] using hinv1) hok

theorem validate_options_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) (tc : Usize)
    (hok : dhcp.validate_options fixed options values = ok (.Ok tc)) :
    OptionsValid fixed options values ∧
      tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  unfold dhcp.validate_options at hok
  have hinit : ValAccInv fixed options values (Array.repeat 256#usize false)
      { has_52 := false, has_53 := false, mask := none, bcast := none, total_cost := 0#usize } 0 := by
    refine ⟨?_, fun _ _ h => by omega, by simp, fun _ _ h => by omega, fun _ _ h => by omega,
      ?_, fun _ _ h => by omega, ?_, fun _ _ h => by omega, by simp, by simp, by simp, by simp⟩
    · intro c
      simp only [Array.repeat_val, List.getElem_replicate, Nat.not_lt_zero, false_and, exists_false, decide_false]
    · simp
    · simp
  exact validate_options_loop_of_ok fixed options values options.val.length _ _ 0#usize tc
    (by simp) (by simp) hinit hok

/-! ## `validate_options` completeness (used by `DhcpPack.lean`) -/

private theorem validate_one_option_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values)
    (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize)
    (hi : i.val < options.val.length) (hinv : ValAccInv fixed options values seen acc i.val) :
    ∃ seen' acc',
      dhcp.validate_one_option fixed (options.val[i.val]'hi) values seen acc =
        ok (.Ok (), seen', acc') ∧
      ValAccInv fixed options values seen' acc' (i.val + 1) := by
  set e := options.val[i.val]'hi
  have hcodes : e.code ≠ 0#u8 ∧ e.code ≠ 255#u8 := hv.codes_ne i.val hi
  have hbounds : e.start.val + e.len.val ≤ values.val.length := hv.bounds i.val hi
  have hcost_le_tot : acc.total_cost.val + minTlvCost e.len.val ≤ 65507 := by
    have htake : options.val = options.val.take (i.val + 1) ++ options.val.drop (i.val + 1) :=
      (List.take_append_drop _ _).symm
    have hsum_all := hv.cost_le
    rw [htake, List.map_append, List.sum_append, List.take_succ_eq_append_getElem hi,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← hinv.cost_eq] at hsum_all
    change acc.total_cost.val + minTlvCost e.len.val +
      ((options.val.drop (i.val + 1)).map (fun e => minTlvCost e.len.val)).sum ≤ 65507 at hsum_all
    omega
  have helen_le : e.len.val ≤ 65507 := by have := minTlvCost_ge e.len.val; omega
  have hdup : ¬ ∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code := by
    rintro ⟨j, hji, hj, hc⟩
    have hnd := hv.nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e] using hc)
    simp at heq; omega
  -- Helper: once we show `validate_one_option = ok (.Ok (), seen', acc')`, `validate_one_option_of_ok` gives `ValAccInv`!
  suffices h : ∃ seen' acc',
      dhcp.validate_one_option fixed e values seen acc = ok (.Ok (), seen', acc') by
    obtain ⟨seen', acc', heq⟩ := h
    exact ⟨seen', acc', heq, validate_one_option_of_ok fixed options values seen seen' acc acc' i hi hinv heq⟩
  unfold dhcp.validate_one_option
  have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = false := by simp [hcodes.1, hcodes.2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  rw [array_idx seen ci (by simp; omega), bind_ok]
  have hseen_false : seen.val[ci.val]'(by rw [seen.property]; simp; omega) = false := by
    have h1 := hinv.seen_iff e.code
    simpa [hci, hdup] using h1
  rw [hseen_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, back, hmut, -, -⟩ := array_index_mut_ok seen ci (by simp; omega)
  have hst : ¬ (values.val.length < e.start.val) := by omega
  simp [hmut, hst]
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len values) (y := e.start) (by change e.start.val ≤ values.val.length; omega))
  have hremv' : rem.val = values.val.length - e.start.val := by
    have h1 := hremv.1; change rem.val = values.val.length - e.start.val at h1; exact h1
  rw [hrem, bind_ok]
  have hln : ¬ (rem.val < e.len.val) := by omega
  simp only [hln, ↓reduceIte]
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  rw [hendp, bind_ok]
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval' : core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := e.start, «end» := endp } values = ok val := hval
  rw [hval', bind_ok]
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
  have hov : dhcp.option_valid e.code val = ok true := by
    rw [option_valid_spec e.code val (by have := usize_max_ge_2_32; omega), hval_wire]
    cases hko : Dhcp.kindOf (ofW e.code) with
    | none => rfl
    | some k =>
      show ok ((k.decode (entryBytes e values)).isSome) = ok true
      rw [hv.kind_ok i.val hi k hko]
  rw [hov, bind_ok]
  simp only [↓reduceIte]
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  obtain ⟨cost, hcost, hcostv⟩ := min_tlv_cost_spec e.len (by have := usize_max_ge_2_32; omega)
  obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hinv.cost_le))
  have hremcv' : remc.val = 65507 - acc.total_cost.val := by
    have h1 := hremcv.1; change remc.val = dhcp.MAX_MESSAGE.val - acc.total_cost.val at h1; omega
  have hnotgt : ¬ (remc.val < cost.val) := by omega
  obtain ⟨tot, htot, -⟩ := Library.ok_of_spec
    (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
  by_cases hc52 : e.code = 52#u8
  · simp only [hc52, ↓reduceIte]
    have hne : fixed.overload ≠ .None := fun h => hv.ov_52.1 h i.val hi hc52
    obtain ⟨j, hj, hj52, hjv⟩ := hv.ov_52.2 hne
    have hji : j = i.val := by
      have hnd := hv.nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e, hc52] using hj52)
      simp at heq; exact heq
    subst hji
    have hlen1 : val.val.length = 1 := by
      have := congrArg List.length hjv
      rw [← hval_wire, wire_length] at this; exact this
    rw [slice_idx val 0#usize (by simp; omega), bind_ok, overload_octet_spec, bind_ok]
    have hb0 : val.val[(0#usize).val]'(by simp; omega) =
        (match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8) := by
      have h1 := congrArg (fun l => l[0]?) hjv
      rw [← hval_wire, wire, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h1
      apply UScalar.eq_of_val_eq
      have h2 := congrArg UInt8.toNat h1
      cases hov : fixed.overload <;> rw [hov] at h2 <;> exact h2
    simp only [hb0, ↓reduceIte, hcost, bind_ok, hremc, hnotgt, htot]
    exact ⟨_, _, rfl⟩
  · simp only [hc52, ↓reduceIte]
    by_cases hc53 : e.code = 53#u8
    · simp only [hc53, ↓reduceIte]
      obtain ⟨j, hj, t, hj53, hdec53, hdir53⟩ := hv.has_53
      have hji : j = i.val := by
        have hnd := hv.nodup
        rw [List.nodup_iff_injective_getElem] at hnd
        have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e, hc53] using hj53)
        simp at heq; exact heq
      subst hji
      have hee : options.val[i.val]'hi = e := rfl
      rw [hee] at hdec53
      have hlen1 : val.val.length = 1 := by
        unfold Dhcp.Kind.decode at hdec53
        by_cases hl : Dhcp.Kind.messageType.lengthOk (entryBytes e values).length
        · have : (entryBytes e values).length = 1 := by simpa [Dhcp.Kind.lengthOk] using hl
          rw [← hval_wire, wire_length] at this; exact this
        · simp [hl] at hdec53
      rw [slice_idx val 0#usize (by simp; omega), bind_ok]
      have hb0_of : Dhcp.MessageType.ofCode (val.val[(0#usize).val]'(by simp; omega)).val = some t := by
        have h1 : (entryBytes e values).length = 1 := by rw [← hval_wire, wire_length]; exact hlen1
        have hba : (Dhcp.byteAt (entryBytes e values) 0).toNat =
            (val.val[(0#usize).val]'(by simp; omega)).val := by
          rw [← hval_wire, byteAt_wire val 0 (by omega)]; rfl
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hba] at hdec53
        cases hm : Dhcp.MessageType.ofCode (val.val[(0#usize).val]'(by simp; omega)).val with
        | none => rw [hm] at hdec53; cases hdec53
        | some t' => rw [hm] at hdec53; simp at hdec53; subst hdec53; rfl
      obtain ⟨r, hmt_of, hr⟩ := DhcpDecode.of_spec (val.val[(0#usize).val]'(by simp; omega))
      rw [hb0_of] at hr
      cases r with
      | none => cases hr
      | some mt =>
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [hmt_of, bind_ok]
        have hfc : dhcp.MessageType.from_client mt = ok (typeOf mt).fromClient := by
          cases mt <;> rfl
        simp only [hfc, bind_ok]
        have hdir : decide (fixed.header.op = 1#u8) = (typeOf mt).fromClient := by
          simp [hdir53]
        simp only [hdir, ↓reduceIte, hcost, bind_ok, hremc, hnotgt, htot]
        exact ⟨_, _, rfl⟩
    · simp only [hc53, ↓reduceIte]
      by_cases hc1 : e.code = 1#u8
      · simp only [hc1, ↓reduceIte]
        have hdec1 := hv.kind_ok i.val hi .subnetMask (by rw [hc1]; rfl)
        have h4 : val.val.length = 4 := by
          cases h : Dhcp.Kind.subnetMask.decode (entryBytes e values) with
          | none => rw [h] at hdec1; cases hdec1
          | some _ =>
            unfold Dhcp.Kind.decode at h
            by_cases hl : Dhcp.Kind.subnetMask.lengthOk (entryBytes e values).length
            · have : (entryBytes e values).length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
              rw [← hval_wire, wire_length] at this; exact this
            · simp [hl] at h
        obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
        simp only [hw, bind_ok, hcost, hremc, hnotgt, htot]
        exact ⟨_, _, rfl⟩
      · simp only [hc1, ↓reduceIte]
        by_cases hc28 : e.code = 28#u8
        · simp only [hc28, ↓reduceIte]
          have hdec28 := hv.kind_ok i.val hi .addr (by rw [hc28]; rfl)
          have h4 : val.val.length = 4 := by
            cases h : Dhcp.Kind.addr.decode (entryBytes e values) with
            | none => rw [h] at hdec28; cases hdec28
            | some _ =>
              unfold Dhcp.Kind.decode at h
              by_cases hl : Dhcp.Kind.addr.lengthOk (entryBytes e values).length
              · have : (entryBytes e values).length = 4 := by simpa [Dhcp.Kind.lengthOk] using hl
                rw [← hval_wire, wire_length] at this; exact this
              · simp [hl] at h
          obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
          simp only [hw, bind_ok, hcost, hremc, hnotgt, htot]
          exact ⟨_, _, rfl⟩
        · simp only [hc28, ↓reduceIte, bind_ok, hcost, hremc, hnotgt, htot]
          exact ⟨_, _, rfl⟩

private theorem validate_options_loop_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values) :
    ∀ k (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      ValAccInv fixed options values seen acc i.val →
      ∃ tc, dhcp.validate_options_loop fixed options values seen acc i = ok (.Ok tc) ∧
        tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro seen acc i hk hi hinv
    rw [dhcp.validate_options_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hieq : i.val = options.val.length := by omega
    have htake : options.val.take i.val = options.val := List.take_of_length_le (by omega)
    simp only [hnot, ↓reduceIte]
    have h53 : acc.has_53 = true := by
      obtain ⟨j, hj, _, hc53, -, -⟩ := hv.has_53
      exact hinv.has_53.mpr ⟨j, hj, by omega, hc53⟩
    simp only [h53, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec]
    have h52eq : acc.has_52 = (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) := by
      cases hov : fixed.overload with
      | None =>
        change acc.has_52 = false
        cases h : acc.has_52 with
        | false => rfl
        | true =>
          obtain ⟨j, hj, -, hc52⟩ := hinv.has_52.mp h
          exact absurd hc52 (hv.ov_52.1 hov j hj)
      | File | Sname | Both =>
        have hne : fixed.overload ≠ .None := by rw [hov]; intro h; cases h
        obtain ⟨j, hj, hc52, -⟩ := hv.ov_52.2 hne
        have htrue := hinv.has_52.mpr ⟨j, hj, by omega, hc52⟩
        rw [htrue]; rfl
    simp only [h52eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hcost_eq : acc.total_cost.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
      have h1 := hinv.cost_eq; rw [htake] at h1; exact h1
    cases hbc : acc.bcast with
    | none => exact ⟨acc.total_cost, rfl, hcost_eq⟩
    | some a =>
      dsimp only
      rw [legal_broadcast_spec, bind_ok]
      have hb_eq := hinv.bcast_eq
      rw [hbc, htake] at hb_eq
      cases hfind : options.val.find? (fun e => e.code == 28#u8) with
      | none => rw [hfind] at hb_eq; cases hb_eq
      | some e28 =>
        rw [hfind] at hb_eq
        simp only [Option.map_some, Option.some.injEq] at hb_eq
        rw [List.find?_eq_some_iff_getElem] at hfind
        obtain ⟨hc28b, j, hj, rfl, -⟩ := hfind
        have hc28 : options.val[j].code = 28#u8 := by simpa using hc28b
        have hlb := hv.bcast_ok j hj hc28
        have hm_eq := hinv.mask_eq
        rw [htake] at hm_eq
        rw [hm_eq, hb_eq]
        simp [hlb, hcost_eq]
  | succ k ih =>
    intro seen acc i hk hi hinv
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.validate_options_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    obtain ⟨seen1, acc1, h1, hinv1⟩ := validate_one_option_complete fixed options values hv seen acc i hlt hinv
    simp [h1, Library.result_branch_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    exact ih seen1 acc1 i2 (by omega) (by omega) (by simpa [hi2v'] using hinv1)

theorem validate_options_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values) :
    ∃ tc, dhcp.validate_options fixed options values = ok (.Ok tc) ∧
      tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  unfold dhcp.validate_options
  have hinit : ValAccInv fixed options values (Array.repeat 256#usize false)
      { has_52 := false, has_53 := false, mask := none, bcast := none, total_cost := 0#usize } 0 := by
    refine ⟨?_, fun _ _ h => by omega, by simp, fun _ _ h => by omega, fun _ _ h => by omega,
      ?_, fun _ _ h => by omega, ?_, fun _ _ h => by omega, by simp, by simp, by simp, by simp⟩
    · intro c
      simp only [Array.repeat_val, List.getElem_replicate, Nat.not_lt_zero, false_and, exists_false, decide_false]
    · simp
    · simp
  exact validate_options_loop_complete fixed options values hv options.val.length _ _ 0#usize
    (by simp) (by simp) hinit

/-! ## Soundness bridge to `Dhcp.decode` and `Dhcp.Conforms` -/

/-- The `Dhcp.Message` described by `(fixed, sname, file, options, values)`. -/
def targetMessage (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) : Dhcp.Message where
  op := if fixed.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW fixed.header.htype
  hlen := ofW fixed.header.hlen
  hops := ofW fixed.header.hops
  xid := UInt32.ofNat fixed.header.xid.val
  secs := UInt16.ofNat fixed.header.secs.val
  broadcast := decide (32768 ≤ fixed.header.flags.val)
  reservedFlags := UInt16.ofNat (fixed.header.flags.val % 32768)
  ciaddr := UInt32.ofNat fixed.header.ciaddr.val
  yiaddr := UInt32.ofNat fixed.header.yiaddr.val
  siaddr := UInt32.ofNat fixed.header.siaddr.val
  giaddr := UInt32.ofNat fixed.header.giaddr.val
  chaddr := fixed.chaddr.val.map ofW
  sname := if Dhcp.usesSname (ovOf fixed.overload) then .options else .text (wire sname)
  file := if Dhcp.usesFile (ovOf fixed.overload) then .options else .text (wire file)
  opts := fun c =>
    (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values)

private theorem textField_zero_padded (a : Dhcp.Area) (txt : Dhcp.Bytes) (padN : Nat)
    (hnonul : 0 ∉ txt) (hpad : 0 < padN) :
    Dhcp.textField a (txt ++ List.replicate padN 0) = (.text txt, []) := by
  unfold Dhcp.textField
  have htake : (txt ++ List.replicate padN 0).takeWhile (· != 0) = txt := by
    induction txt with
    | nil =>
      cases padN with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    | cons x xs ih =>
      have hx : x ≠ 0 := fun h => hnonul (by simp [h])
      have hxb : (x != 0) = true := bne_iff_ne.mpr hx
      simp only [List.cons_append, List.takeWhile_cons, hxb, ↓reduceIte]
      congr 1
      exact ih (fun h => hnonul (by simp [h]))
  have hany : (txt ++ List.replicate padN 0).any (· == 0) = true := by
    rw [List.any_eq_true]
    refine ⟨0, List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  simp [hany, htake]

private theorem scan_end_zero_pad (insts : List (UInt8 × Dhcp.Bytes)) (padN : Nat)
    (hok : ∀ p ∈ insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) :
    Dhcp.scan (insts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate padN 0)) =
      ⟨insts, .ended (List.replicate padN 0)⟩ := by
  rw [scan_insts_flatMap_append insts (255 :: List.replicate padN 0) hok, scan_end]
  simp

/-- Core soundness bridge: if `b` has the fixed header, valid options, and option areas
scanning to `optInsts`, `fileInsts`, `snameInsts` with `End` + zero-padding and joined values
matching `targetMessage`, then `Dhcp.decode b = .ok rd` with `rd.msg = targetMessage ...`,
`rd.instances = optInsts ++ fileInsts ++ snameInsts`, `rd.deviations = []`, `Dhcp.Conforms b ...`,
and `Dhcp.PadsAfterEnd b`. -/
theorem conforms_of_encoded_areas
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (out : Slice U8) (len : Nat)
    (hlen_le : len ≤ out.val.length)
    (hlen_min : 240 ≤ len)
    (hlen_max : len ≤ 65507)
    (hf : FixedInputsOk fixed sname file out)
    (hhdr : HeaderWritten fixed sname file out.val)
    (hval : OptionsValid fixed options values)
    (optInsts fileInsts snameInsts : List (UInt8 × Dhcp.Bytes))
    (optPad : Nat)
    (hopt_area : (out.val.slice 240 len).map ofW =
      optInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate optPad 0))
    (hopt_ok : ∀ p ∈ optInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255)
    (hfile_area : Dhcp.usesFile (ovOf fixed.overload) = true →
      ∃ fPad, (out.val.slice 108 236).map ofW =
        fileInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) ∧
      (∀ p ∈ fileInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255))
    (hfile_none : Dhcp.usesFile (ovOf fixed.overload) = false → fileInsts = [])
    (hsname_area : Dhcp.usesSname (ovOf fixed.overload) = true →
      ∃ sPad, (out.val.slice 44 108).map ofW =
        snameInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) ∧
      (∀ p ∈ snameInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255))
    (hsname_none : Dhcp.usesSname (ovOf fixed.overload) = false → snameInsts = [])
    (h52_opt : Dhcp.collect optInsts 52 =
      match ovOf fixed.overload with
      | none => none
      | some .file => some [1] | some .sname => some [2] | some .both => some [3])
    (hcollect : ∀ c : UInt8,
      Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) c =
        (targetMessage fixed sname file options values).opts c) :
    let b := (out.val.take len).map ofW
    ∃ rd, Dhcp.decode b = .ok rd ∧
      rd.msg = targetMessage fixed sname file options values ∧
      rd.instances = optInsts ++ fileInsts ++ snameInsts ∧
      rd.deviations = [] ∧
      Dhcp.Conforms b (targetMessage fixed sname file options values) ∧
      Dhcp.PadsAfterEnd b := by
  intro b
  have hblen : b.length = len := by simp [b, List.length_take, Nat.min_eq_left hlen_le]
  have hbyteAt : ∀ i (hi : i < 240), Dhcp.byteAt b i = ofW (out.val[i]'(by omega)) := by
    intro i hi
    simp only [Dhcp.byteAt, b, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_take, (by omega : i < len), ↓reduceIte,
      List.getElem?_eq_getElem (by omega : i < out.val.length), Option.map_some, Option.getD_some]
  have hslice_eq : ∀ p q, p + q ≤ 240 → Dhcp.slice b p q = (out.val.slice p (p + q)).map ofW := by
    intro p q hpq
    simp only [Dhcp.slice, b, List.slice]
    rw [← List.map_drop, ← List.map_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have : p + q - p = q := by omega
    rw [this]
  have hdrop240 : b.drop (Dhcp.optionsOffset + 4) =
      optInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate optPad 0) := by
    have : b.drop 240 = (out.val.slice 240 len).map ofW := by
      simp only [b, List.slice, ← List.map_drop, List.drop_take]
    simpa [Dhcp.optionsOffset, hopt_area] using this
  have hopt_scan : Dhcp.scan (b.drop (Dhcp.optionsOffset + 4)) =
      ⟨optInsts, .ended (List.replicate optPad 0)⟩ := by
    rw [hdrop240]
    exact scan_end_zero_pad optInsts optPad hopt_ok
  have hpads : Dhcp.PadsAfterEnd b := by
    intro rest hr
    unfold Dhcp.optScan at hr
    rw [hopt_scan] at hr
    cases hr
    simp
  have hov_eq : Dhcp.overloadOf optInsts = .ok (ovOf fixed.overload) := by
    unfold Dhcp.overloadOf
    rw [h52_opt]
    cases fixed.overload <;> rfl
  have hfs_eq : (if Dhcp.usesFile (ovOf fixed.overload) = true then
      Dhcp.scanOverloaded .file .fileOverrun (Dhcp.slice b Dhcp.fileOffset 128)
      else Except.ok ⟨[], []⟩) = .ok ⟨fileInsts, []⟩ := by
    cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
    | false => simp [hfile_none hfu]
    | true =>
      obtain ⟨fPad, hfbytes, hfok⟩ := hfile_area hfu
      have hsf : Dhcp.slice b Dhcp.fileOffset 128 =
          fileInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) := by
        simpa [Dhcp.fileOffset, hfbytes] using hslice_eq 108 128 (by omega)
      simp only [↓reduceIte, Dhcp.scanOverloaded, hsf]
      rw [scan_end_zero_pad fileInsts fPad (fun p hp => ⟨(hfok p hp).1, (hfok p hp).2.1, (hfok p hp).2.2.2⟩)]
      simp
  have hss_eq : (if Dhcp.usesSname (ovOf fixed.overload) = true then
      Dhcp.scanOverloaded .sname .snameOverrun (Dhcp.slice b Dhcp.snameOffset 64)
      else Except.ok ⟨[], []⟩) = .ok ⟨snameInsts, []⟩ := by
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | false => simp [hsname_none hsu]
    | true =>
      obtain ⟨sPad, hsbytes, hsok⟩ := hsname_area hsu
      have hss : Dhcp.slice b Dhcp.snameOffset 64 =
          snameInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) := by
        simpa [Dhcp.snameOffset, hsbytes] using hslice_eq 44 64 (by omega)
      simp only [↓reduceIte, Dhcp.scanOverloaded, hss]
      rw [scan_end_zero_pad snameInsts sPad (fun p hp => ⟨(hsok p hp).1, (hsok p hp).2.1, (hsok p hp).2.2.2⟩)]
      simp
  have hno52 : (fileInsts ++ snameInsts).any (fun p => p.1 == 52) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [beq_iff_eq]
    rcases List.mem_append.mp hp with hf' | hs'
    · cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
      | false => rw [hfile_none hfu] at hf'; cases hf'
      | true => exact (hfile_area hfu).choose_spec.2 p hf' |>.2.2.1
    · cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
      | false => rw [hsname_none hsu] at hs'; cases hs'
      | true => exact (hsname_area hsu).choose_spec.2 p hs' |>.2.2.1
  -- Option 53 and direction
  obtain ⟨i53, hi53, t, hc53, hdec53, hdir53⟩ := hval.has_53
  have h53_col : Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) 53 =
      some (entryBytes (options.val[i53]'hi53) values) := by
    rw [hcollect 53]
    simp only [targetMessage]
    have hfind53 : options.val.find? (fun e => ofW e.code == 53) = some (options.val[i53]'hi53) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [hc53]; rfl, i53, hi53, rfl, fun j hj => ?_⟩
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hof
      have hce : options.val[j].code = 53#u8 := (ofW_eq _ _).mp hof
      have hnd := hval.nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq := @hnd ⟨j, by simp; omega⟩ ⟨i53, by simp; omega⟩ (by simpa [hc53] using hce)
      simp at heq; omega
    rw [hfind53]; rfl
  -- Fixed fields & op
  have hop_byte : (Dhcp.byteAt b 0).toNat = fixed.header.op.val := by
    rw [hbyteAt 0 (by omega), ofW_toNat, ← getD_eq out.val 0 (by omega), ← hhdr.hdr.op]
  have hhlen_byte : (Dhcp.byteAt b 2).toNat = fixed.header.hlen.val := by
    rw [hbyteAt 2 (by omega), ofW_toNat, ← getD_eq out.val 2 (by omega), ← hhdr.hdr.hlen]
  have hcookie : Dhcp.slice b Dhcp.optionsOffset 4 = Dhcp.cookie := by
    simp only [Dhcp.optionsOffset]
    rw [hslice_eq 236 4 (by omega), hhdr.cookie]; rfl
  have hfile_c : (if Dhcp.usesFile (ovOf fixed.overload) = true then (Dhcp.FieldContent.options, [])
      else Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)) =
      (if Dhcp.usesFile (ovOf fixed.overload) = true then .options else .text (wire file), []) := by
    cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hov_ns : fixed.overload = .None ∨ fixed.overload = .Sname := by
        cases h : fixed.overload with
        | None => exact Or.inl rfl | Sname => exact Or.inr rfl
        | File => rw [h] at hfu; cases hfu | Both => rw [h] at hfu; cases hfu
      have hft := hhdr.file_text hov_ns
      have hfi := hf.file hfu
      have hsf : Dhcp.slice b Dhcp.fileOffset 128 = wire file ++ List.replicate (128 - file.val.length) 0 := by
        simp only [Dhcp.fileOffset]
        rw [hslice_eq 108 128 (by omega), hft, List.map_append, List.map_replicate]; rfl
      rw [hsf]
      exact textField_zero_padded .file (wire file) (128 - file.val.length) hfi.2 (by omega)
  have hsname_c : (if Dhcp.usesSname (ovOf fixed.overload) = true then (Dhcp.FieldContent.options, [])
      else Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)) =
      (if Dhcp.usesSname (ovOf fixed.overload) = true then .options else .text (wire sname), []) := by
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hov_nf : fixed.overload = .None ∨ fixed.overload = .File := by
        cases h : fixed.overload with
        | None => exact Or.inl rfl | File => exact Or.inr rfl
        | Sname => rw [h] at hsu; cases hsu | Both => rw [h] at hsu; cases hsu
      have hst := hhdr.sname_text hov_nf
      have hsi := hf.sname hsu
      have hss : Dhcp.slice b Dhcp.snameOffset 64 = wire sname ++ List.replicate (64 - sname.val.length) 0 := by
        simp only [Dhcp.snameOffset]
        rw [hslice_eq 44 64 (by omega), hst, List.map_append, List.map_replicate]; rfl
      rw [hss]
      exact textField_zero_padded .sname (wire sname) (64 - sname.val.length) hsi.2 (by omega)
  -- Option deviations = []
  have hopt_devs : Dhcp.optionDeviations (optInsts ++ fileInsts ++ snameInsts) = [] := by
    unfold Dhcp.optionDeviations
    rw [List.filterMap_eq_nil_iff]
    intro c _
    rw [hcollect c]
    simp only [targetMessage]
    cases hfind : options.val.find? (fun e => ofW e.code == c) with
    | none => rfl
    | some e =>
      rw [List.find?_eq_some_iff_getElem] at hfind
      obtain ⟨hce, j, hj, rfl, -⟩ := hfind
      have hceq : ofW options.val[j].code = c := by simpa using hce
      cases hko : Dhcp.kindOf c with
      | none => rfl
      | some k =>
        have hk := hval.kind_ok j hj k (by rw [hceq]; exact hko)
        simp [hk]
  -- Cross deviations = []
  have hcross_devs : Dhcp.crossDeviations (optInsts ++ fileInsts ++ snameInsts) = [] := by
    unfold Dhcp.crossDeviations
    dsimp only
    rw [hcollect 28, hcollect 1]
    simp only [targetMessage]
    cases hf28 : options.val.find? (fun e => ofW e.code == 28) with
    | none => rfl
    | some e28 =>
      rw [List.find?_eq_some_iff_getElem] at hf28
      obtain ⟨hce28, j28, hj28, rfl, -⟩ := hf28
      have hc28 : options.val[j28].code = 28#u8 := (ofW_eq _ _).mp (by simpa using hce28)
      have hdec28 := hval.kind_ok j28 hj28 .addr (by rw [hc28]; rfl)
      have h4_28 : (entryBytes options.val[j28] values).length = 4 := by
        cases h : Dhcp.Kind.addr.decode (entryBytes options.val[j28] values) with
        | none => rw [h] at hdec28; cases hdec28
        | some _ =>
          unfold Dhcp.Kind.decode at h
          by_cases hl : Dhcp.Kind.addr.lengthOk (entryBytes options.val[j28] values).length
          · simpa [Dhcp.Kind.lengthOk] using hl
          · simp [hl] at h
      have haddr28 : Dhcp.Kind.addr.decode (entryBytes options.val[j28] values) =
          some (.addr (Dhcp.word32 (entryBytes options.val[j28] values) 0)) := by
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h4_28]
      simp only [Option.map_some, haddr28]
      have hfind_eq : options.val.find? (fun e => e.code == 1#u8) =
          options.val.find? (fun e => ofW e.code == 1) := by
        apply List.find?_congr
        intro e _; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, DhcpArea.u8_eq_iff, UInt8.ext_iff]; rfl
      have hlb := hval.bcast_ok j28 hj28 hc28
      rw [hfind_eq] at hlb
      cases hf1 : options.val.find? (fun e => ofW e.code == 1) with
      | none => rw [hf1] at hlb; simp [hlb]
      | some e1 =>
        rw [hf1] at hlb
        rw [List.find?_eq_some_iff_getElem] at hf1
        obtain ⟨hce1, j1, hj1, rfl, -⟩ := hf1
        have hc1 : options.val[j1].code = 1#u8 := (ofW_eq _ _).mp (by simpa using hce1)
        have hdec1 := hval.kind_ok j1 hj1 .subnetMask (by rw [hc1]; rfl)
        cases hd : Dhcp.Kind.subnetMask.decode (entryBytes options.val[j1] values) with
        | none => rw [hd] at hdec1; cases hdec1
        | some v =>
          have hv_eq : v = .addr (Dhcp.word32 (entryBytes options.val[j1] values) 0) := by
            unfold Dhcp.Kind.decode at hd
            by_cases hl : Dhcp.Kind.subnetMask.lengthOk (entryBytes options.val[j1] values).length
            · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
              by_cases hm : (Dhcp.word32 (entryBytes options.val[j1] values) 0 != 0 &&
                  (~~~Dhcp.word32 (entryBytes options.val[j1] values) 0 &&&
                    (~~~Dhcp.word32 (entryBytes options.val[j1] values) 0 + 1)) == 0) = true
              · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; exact hd.symm
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
            · simp only [hl, Bool.not_false, ↓reduceIte] at hd; cases hd
          simp [hd, hv_eq, hlb]
  -- Word / flags field agreements
  have hw16_eq : ∀ pos (hpos : pos + 2 ≤ 240),
      Dhcp.be16 (Dhcp.byteAt b pos) (Dhcp.byteAt b (pos + 1)) = UInt16.ofNat (w16 out.val pos) := by
    intro pos hpos
    have h1 := be16_wire out pos (by omega)
    rw [byteAt_wire out pos (by omega), byteAt_wire out (pos + 1) (by omega)] at h1
    rw [hbyteAt pos (by omega), hbyteAt (pos + 1) (by omega)]
    exact h1
  have hw32_eq : ∀ pos (hpos : pos + 4 ≤ 240),
      Dhcp.word32 b pos = UInt32.ofNat (w32 out.val pos) := by
    intro pos hpos
    have h1 := word32_wire out pos (by omega)
    unfold Dhcp.word32 at h1 ⊢
    rw [byteAt_wire out pos (by omega), byteAt_wire out (pos + 1) (by omega),
      byteAt_wire out (pos + 2) (by omega), byteAt_wire out (pos + 3) (by omega)] at h1
    rw [hbyteAt pos (by omega), hbyteAt (pos + 1) (by omega),
      hbyteAt (pos + 2) (by omega), hbyteAt (pos + 3) (by omega)]
    exact h1
  have hflags_hi : (Dhcp.byteAt b 10).toNat = fixed.header.flags.val / 256 := by
    have h1 := hhdr.hdr.flags
    unfold w16 at h1
    rw [getD_eq out.val 10 (by omega), getD_eq out.val 11 (by omega)] at h1
    have hlt11 := u8_lt (out.val[11]'(by omega))
    rw [hbyteAt 10 (by omega), ofW_toNat]; omega
  have hflags_lo : (Dhcp.byteAt b 11).toNat = fixed.header.flags.val % 256 := by
    have h1 := hhdr.hdr.flags
    unfold w16 at h1
    rw [getD_eq out.val 10 (by omega), getD_eq out.val 11 (by omega)] at h1
    have hlt11 := u8_lt (out.val[11]'(by omega))
    rw [hbyteAt 11 (by omega), ofW_toNat]; omega
  have hbc_eq : decide (128 ≤ (Dhcp.byteAt b 10).toNat) = decide (32768 ≤ fixed.header.flags.val) := by
    rw [hflags_hi]; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
  have hres_eq : UInt16.ofNat (((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat) =
      UInt16.ofNat (fixed.header.flags.val % 32768) := by
    have hdiv : (fixed.header.flags.val / 256) % 128 * 256 + fixed.header.flags.val % 256 =
        fixed.header.flags.val % 32768 := by omega
    rw [hflags_hi, hflags_lo, hdiv]
  have hcollect_fun : Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) =
      (targetMessage fixed sname file options values).opts := funext hcollect
  -- Now unfold Dhcp.decode
  have hdec_ok : ∃ rd, Dhcp.decode b = .ok rd ∧
      rd.msg = targetMessage fixed sname file options values ∧
      rd.instances = optInsts ++ fileInsts ++ snameInsts ∧
      rd.deviations = [] := by
    unfold Dhcp.decode
    have hshort : ¬ b.length < Dhcp.optionsOffset + 4 := by simp [Dhcp.optionsOffset, hblen]; omega
    have hlong : ¬ 65507 < b.length := by omega
    have hhl : ¬ 16 < (Dhcp.byteAt b 2).toNat := by rw [hhlen_byte]; exact Nat.not_lt.mpr hf.hlen
    simp only [hshort, hlong, ↓reduceIte, hop_byte, hhl, hcookie, ne_eq, not_true_eq_false]
    rcases hf.op with hop1 | hop2
    · have hop1u : fixed.header.op = 1#u8 := (DhcpArea.u8_eq_iff _ _).mpr hop1
      have ht_fc : t.fromClient = true := by rw [← hdir53, hop1u]
      simp only [hop1, Bind.bind, Except.bind, pure, Except.pure, hopt_scan, hov_eq, hfs_eq, hss_eq,
        hno52, Bool.false_eq_true, ↓reduceIte, h53_col, hdec53, ht_fc, beq_self_eq_true,
        hfile_c, hsname_c, hopt_devs, hcross_devs, List.append_nil, List.nil_append]
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      simp only [targetMessage, hop1u, ↓reduceIte, hbyteAt 1 (by omega), hbyteAt 2 (by omega),
        hbyteAt 3 (by omega), ← getD_eq out.val 1 (by omega), ← getD_eq out.val 2 (by omega),
        ← getD_eq out.val 3 (by omega), ← hhdr.hdr.htype, ← hhdr.hdr.hlen, ← hhdr.hdr.hops,
        hw32_eq 4 (by omega), hw16_eq 8 (by omega), hw32_eq 12 (by omega), hw32_eq 16 (by omega),
        hw32_eq 20 (by omega), hw32_eq 24 (by omega), ← hhdr.hdr.xid, ← hhdr.hdr.secs,
        ← hhdr.hdr.ciaddr, ← hhdr.hdr.yiaddr, ← hhdr.hdr.siaddr, ← hhdr.hdr.giaddr,
        hbc_eq, hres_eq, hslice_eq 28 16 (by omega), hhdr.chaddr, hcollect_fun]
    · have hop2ne : fixed.header.op ≠ 1#u8 := fun h => by
        have := (DhcpArea.u8_eq_iff _ _).mp h; change fixed.header.op.val = 1 at this; omega
      have ht_fc : t.fromClient = false := by
        cases hfc : t.fromClient with
        | false => rfl
        | true => exact absurd (hdir53.mpr hfc) hop2ne
      simp only [hop2, Bind.bind, Except.bind, pure, Except.pure, hopt_scan, hov_eq, hfs_eq, hss_eq,
        hno52, Bool.false_eq_true, ↓reduceIte, h53_col, hdec53, ht_fc,
        hfile_c, hsname_c, hopt_devs, hcross_devs, List.append_nil, List.nil_append]
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      simp only [targetMessage, hop2ne, ↓reduceIte, hbyteAt 1 (by omega), hbyteAt 2 (by omega),
        hbyteAt 3 (by omega), ← getD_eq out.val 1 (by omega), ← getD_eq out.val 2 (by omega),
        ← getD_eq out.val 3 (by omega), ← hhdr.hdr.htype, ← hhdr.hdr.hlen, ← hhdr.hdr.hops,
        hw32_eq 4 (by omega), hw16_eq 8 (by omega), hw32_eq 12 (by omega), hw32_eq 16 (by omega),
        hw32_eq 20 (by omega), hw32_eq 24 (by omega), ← hhdr.hdr.xid, ← hhdr.hdr.secs,
        ← hhdr.hdr.ciaddr, ← hhdr.hdr.yiaddr, ← hhdr.hdr.siaddr, ← hhdr.hdr.giaddr,
        hbc_eq, hres_eq, hslice_eq 28 16 (by omega), hhdr.chaddr, hcollect_fun]
  obtain ⟨rd, hrd, hmsg, hinsts, hdevs⟩ := hdec_ok
  exact ⟨rd, hrd, hmsg, hinsts, hdevs, ⟨rd, hrd, hmsg, hdevs⟩, hpads⟩

/-! ## `emit_direct` specification -/

/-- Instances emitted by `emit_direct` for a list of option entries. -/
def directInsts (es : List dhcp.OptionEntry) (values : Slice U8) : List (UInt8 × Dhcp.Bytes) :=
  es.flatMap (fun e => chunksInsts (ofW e.code) (entryBytes e values))

theorem directInsts_bytes (es : List dhcp.OptionEntry) (values : Slice U8) :
    (directInsts es values).flatMap (fun p => tlvBytes p.1 p.2) =
      es.flatMap (fun e => chunksBytes (ofW e.code) (entryBytes e values)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [directInsts, List.flatMap_cons, List.flatMap_append]
    rw [← ih]; rfl

theorem collect_directInsts (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hnodup : (options.val.map (·.code)).Nodup) (c : UInt8) :
    Dhcp.collect (directInsts options.val values) c =
      (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values) := by
  generalize options.val = es at hnodup ⊢
  induction es with
  | nil => simp [directInsts]
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hstep : directInsts (e :: rest) values =
        chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hstep, collect_append, collect_chunksInsts]
    by_cases h : c = ofW e.code
    · subst h
      have hnone : rest.find? (fun x => ofW x.code == ofW e.code) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]
        intro heq
        have hceq : x.code = e.code := (ofW_eq _ _).mp heq
        exact hnodup.1 (List.mem_map.mpr ⟨x, hx, hceq⟩)
      rw [ih hnodup.2, hnone]
      simp
    · have hne : (ofW e.code == c) = false := by
        rw [beq_eq_false_iff_ne]; exact fun he => h he.symm
      rw [ih hnodup.2]
      simp [h, hne]

private theorem emit_direct_loop_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length) :
    ∀ k (out : Slice U8) (pos i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      pos.val + ((options.val.drop i.val).map (fun e => minTlvCost e.len.val)).sum ≤ out.val.length →
      ∃ out' pos', dhcp.emit_direct_loop options values out pos i = ok (out', pos') ∧
        pos'.val = pos.val + ((options.val.drop i.val).map (fun e => minTlvCost e.len.val)).sum ∧
        out'.val.length = out.val.length ∧
        (out'.val.slice pos.val pos'.val).map ofW =
          (directInsts (options.val.drop i.val) values).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
          out'.val[j]! = out.val[j]!) := by
  intro k
  induction k with
  | zero =>
    intro out pos i hk hi hroom
    rw [dhcp.emit_direct_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hdrop : options.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hnot, ↓reduceIte, hdrop, List.map_nil, List.sum_nil, directInsts, List.flatMap_nil]
    exact ⟨out, pos, rfl, by omega, rfl, by simp [List.slice], fun _ _ _ => rfl⟩
  | succ k ih =>
    intro out pos i hk hi hroom
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    set e := options.val[i.val]'hlt
    have hdrop : options.val.drop i.val = e :: options.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop, List.map_cons, List.sum_cons] at hroom
    have hbi : e.start.val + e.len.val ≤ values.val.length := hbounds i.val hlt
    obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
    have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
    obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
    have hval_len : val.val.length = e.len.val := by
      rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
    have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
    obtain ⟨pos1, out1, hwc, hpos1v, hl1, hwc_bytes, hwc_pres⟩ :=
      write_chunks_spec out pos e.code val (by rw [hval_len]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    obtain ⟨out2, pos2, hrec, hpos2v, hl2, hrec_bytes, hrec_pres⟩ :=
      ih out1 pos1 i2 (by omega) (by omega) (by rw [hi2v', hl1, hpos1v, hval_len]; omega)
    rw [hval_len] at hpos1v
    rw [hi2v'] at hpos2v hrec_bytes
    have heval : dhcp.emit_direct_loop options values out pos i = ok (out2, pos2) := by
      rw [dhcp.emit_direct_loop]
      simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
      rw [hendp, bind_ok, hval, bind_ok]
      simp [hwc, hi2, hrec, e]
    rw [heval]
    refine ⟨out2, pos2, rfl, by rw [hdrop, List.map_cons, List.sum_cons]; omega,
      by omega, ?_, ?_⟩
    · rw [hdrop, directInsts, List.flatMap_cons, List.flatMap_append]
      have hsplit : out2.val.slice pos.val pos2.val =
          out2.val.slice pos.val pos1.val ++ out2.val.slice pos1.val pos2.val := by
        apply List.ext_getElem
        · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
            DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]
          omega
        · intro j hj1 hj2
          rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
          by_cases hj : j < pos1.val - pos.val
          · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
            simp [List.slice]
          · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
            simp only [List.slice, List.getElem_take, List.getElem_drop, List.length_take,
              List.length_drop]
            congr 1; omega
      rw [hsplit, List.map_append]
      congr 1
      · have hsame : out2.val.slice pos.val pos1.val = out1.val.slice pos.val pos1.val := by
          apply slice_eq_of_getElem _ _ pos.val pos1.val (by omega) (by omega)
          intro j hj1 hj2
          rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
          exact hrec_pres j (by omega) (Or.inl hj2)
        rw [hsame, hwc_bytes, hval_wire]; rfl
    · intro j hj hout
      rw [hrec_pres j (by omega) (by omega), hwc_pres j hj (by omega)]

theorem emit_direct_spec (ov : dhcp.Overload)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (hroom : 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ≤ out.val.length) :
    ∃ len out', dhcp.emit_direct ov options values out = ok (len, out') ∧
      len.val = 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice 240 len.val).map ofW =
        (directInsts options.val values).flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
      (Dhcp.usesFile (ovOf ov) = true →
        (out'.val.slice 108 236).map ofW = 255 :: List.replicate 127 0) ∧
      (Dhcp.usesSname (ovOf ov) = true →
        (out'.val.slice 44 108).map ofW = 255 :: List.replicate 63 0) ∧
      (∀ j (_ : j < out.val.length), j < 44 ∨ (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf ov) = false) ∨
        (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf ov) = false) ∨ (236 ≤ j ∧ j < 240) ∨ len.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.emit_direct
  have hmin : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  have hfi : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hsn : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
  have hop : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨out1, pos, hloop, hposv, hl1, hbytes, hpres1⟩ :=
    emit_direct_loop_spec options values hbounds options.val.length out dhcp.MIN_MESSAGE 0#usize
      (by simp) (by simp) (by rw [hmin, h0v, List.drop_zero]; omega)
  rw [hmin, h0v, List.drop_zero] at hposv hbytes
  obtain ⟨_, back, hmut, -, hback⟩ := slice_index_mut_ok out1 pos (by omega)
  simp [hloop, hmut, overload_file_spec]
  obtain ⟨out1e, ho1e_eq⟩ : ∃ x, x = back 255#u8 := ⟨_, rfl⟩
  have ho1ev : out1e.val = out1.val.set pos.val 255#u8 := by rw [ho1e_eq]; exact hback 255#u8
  have hl1e : out1e.val.length = out.val.length := by rw [ho1ev]; simp [hl1]
  rw [← ho1e_eq]
  -- file overload end + zero pad
  have hstep_f : ∃ out2,
      (if Dhcp.usesFile (ovOf ov) = true then do
          let out4 ← Slice.update out1e dhcp.FILE_AT 255#u8
          let i ← dhcp.FILE_AT + 1#usize
          let (s, back1) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := i, «end» := dhcp.OPTIONS_AT } out4
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok (back1 s1)
       else ok out1e) = ok out2 ∧
      out2.val.length = out.val.length ∧
      (Dhcp.usesFile (ovOf ov) = true → (out2.val.slice 108 236).map ofW = 255 :: List.replicate 127 0) ∧
      (∀ j (_ : j < out.val.length), j < 108 ∨ 236 ≤ j ∨ Dhcp.usesFile (ovOf ov) = false →
        out2.val[j]! = out1e.val[j]!) := by
    cases hfu : Dhcp.usesFile (ovOf ov) with
    | false => exact ⟨out1e, rfl, hl1e, (fun h => by cases h), fun _ _ _ => rfl⟩
    | true =>
      obtain ⟨out4, hout4, hout4v⟩ := slice_update_ok out1e dhcp.FILE_AT 255#u8 (by omega)
      rw [hfi] at hout4v
      have hl4 : out4.val.length = out.val.length := by rw [hout4v]; simp [hl1e]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.FILE_AT) (y := 1#usize) (by rw [hfi]; scalar_tac))
      have hiv' : i.val = 109 := by have h1 : i.val = dhcp.FILE_AT.val + 1 := hiv; omega
      obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out4 i dhcp.OPTIONS_AT (by omega) (by omega)
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
      have hslen : s.val.length = 127 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨out2, ho2_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
      have ho2v : out2.val = out4.val.take 109 ++ List.replicate 127 0#u8 ++ out4.val.drop 236 := by
        have h1 := hback1 s1; rw [← ho2_eq, hs1v, hslen, hiv'] at h1
        rw [h1, setSlice_eq_append _ _ 109 (by rw [List.length_replicate]; omega), List.length_replicate]
      have hl2 : out2.val.length = out.val.length := by
        rw [ho2v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
      refine ⟨out2, by simp [hout4, hi, hmut1, hs1, ← ho2_eq],
        hl2, fun _ => ?_, ?_⟩
      · apply List.ext_getElem
        · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega)]; simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
          simp only [List.length_cons, List.length_replicate] at hj2
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have : out2.val[108]'(by omega) = 255#u8 := by
              rw [← getElem!_pos out2.val 108 (by omega), ho2v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                ← getElem!_pos out4.val 108 (by omega), hout4v,
                getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
            rw [this]; rfl
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_replicate]
            have : out2.val[108 + (k + 1)]'(by omega) = 0#u8 := by
              rw [← getElem!_pos out2.val (108 + (k + 1)) (by omega), ho2v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
            rw [this]; rfl
      · intro j hj hcond
        rcases hcond with hlt | hge | hf
        · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1e.val j (by omega)]
        · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
          simp only [List.length_append, List.length_take, List.length_replicate,
            Nat.min_eq_left (by omega : 109 ≤ out4.val.length), List.getElem_drop]
          have heq : 236 + (j - (109 + 127)) = j := by omega
          simp only [heq]
          rw [← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1e.val j (by omega)]
        · cases hf
  obtain ⟨out2, hout2, hl2, hfile2, hpres2⟩ := hstep_f
  rw [hout2, bind_ok, overload_sname_spec, bind_ok]
  -- sname overload end + zero pad
  have hstep_s : ∃ out3,
      (if Dhcp.usesSname (ovOf ov) = true then do
          let out4 ← Slice.update out2 dhcp.SNAME_AT 255#u8
          let i ← dhcp.SNAME_AT + 1#usize
          let (s, back1) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := i, «end» := dhcp.FILE_AT } out4
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok (back1 s1)
       else ok out2) = ok out3 ∧
      out3.val.length = out.val.length ∧
      (Dhcp.usesSname (ovOf ov) = true → (out3.val.slice 44 108).map ofW = 255 :: List.replicate 63 0) ∧
      (∀ j (_ : j < out.val.length), j < 44 ∨ 108 ≤ j ∨ Dhcp.usesSname (ovOf ov) = false →
        out3.val[j]! = out2.val[j]!) := by
    cases hsu : Dhcp.usesSname (ovOf ov) with
    | false => exact ⟨out2, rfl, hl2, (fun h => by cases h), fun _ _ _ => rfl⟩
    | true =>
      obtain ⟨out4, hout4, hout4v⟩ := slice_update_ok out2 dhcp.SNAME_AT 255#u8 (by omega)
      rw [hsn] at hout4v
      have hl4 : out4.val.length = out.val.length := by rw [hout4v]; simp [hl2]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.SNAME_AT) (y := 1#usize) (by rw [hsn]; scalar_tac))
      have hiv' : i.val = 45 := by have h1 : i.val = dhcp.SNAME_AT.val + 1 := hiv; omega
      obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out4 i dhcp.FILE_AT (by omega) (by omega)
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
      have hslen : s.val.length = 63 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨out3, ho3_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
      have ho3v : out3.val = out4.val.take 45 ++ List.replicate 63 0#u8 ++ out4.val.drop 108 := by
        have h1 := hback1 s1; rw [← ho3_eq, hs1v, hslen, hiv'] at h1
        rw [h1, setSlice_eq_append _ _ 45 (by rw [List.length_replicate]; omega), List.length_replicate]
      have hl3 : out3.val.length = out.val.length := by
        rw [ho3v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
      refine ⟨out3, by simp [hout4, hi, hmut1, hs1, ← ho3_eq],
        hl3, fun _ => ?_, ?_⟩
      · apply List.ext_getElem
        · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega)]; simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
          simp only [List.length_cons, List.length_replicate] at hj2
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have : out3.val[44]'(by omega) = 255#u8 := by
              rw [← getElem!_pos out3.val 44 (by omega), ho3v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                ← getElem!_pos out4.val 44 (by omega), hout4v,
                getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
            rw [this]; rfl
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_replicate]
            have : out3.val[44 + (k + 1)]'(by omega) = 0#u8 := by
              rw [← getElem!_pos out3.val (44 + (k + 1)) (by omega), ho3v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
            rw [this]; rfl
      · intro j hj hcond
        rcases hcond with hlt | hge | hf
        · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out2.val j (by omega)]
        · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
          simp only [List.length_append, List.length_take, List.length_replicate,
            Nat.min_eq_left (by omega : 45 ≤ out4.val.length), List.getElem_drop]
          have heq : 108 + (j - (45 + 63)) = j := by omega
          simp only [heq]
          rw [← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out2.val j (by omega)]
        · cases hf
  obtain ⟨out3, hout3, hl3, hsname3, hpres3⟩ := hstep_s
  rw [hout3, bind_ok]
  obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hlenv' : len.val = pos.val + 1 := by simpa using hlenv
  rw [hlen, bind_ok]
  refine ⟨len, out3, rfl, by omega, hl3, ?_, ?_, hsname3, ?_⟩
  · -- options area slice = directInsts bytes ++ [255]
    have hsplit : out3.val.slice 240 len.val = out3.val.slice 240 pos.val ++ [255#u8] := by
      apply List.ext_getElem
      · rw [List.length_append, List.length_singleton,
          DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
      · intro j hj1 hj2
        rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
        by_cases hj : j < pos.val - 240
        · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
          simp [List.slice]
        · have hjeq : j = pos.val - 240 := by omega
          rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
          simp only [hjeq, List.getElem_singleton, List.slice, List.getElem_take, List.getElem_drop]
          have heq : 240 + (pos.val - 240) = pos.val := by omega
          rw [← getElem!_pos out3.val _ (by omega), heq, hpres3 pos.val (by omega) (by omega),
            hpres2 pos.val (by omega) (by omega), ho1ev,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
    have hsame : out3.val.slice 240 pos.val = out1.val.slice 240 pos.val := by
      apply slice_eq_of_getElem _ _ 240 pos.val (by omega) (by omega)
      intro j hj1 hj2
      rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos out1.val j (by omega),
        hpres3 j (by omega) (by omega), hpres2 j (by omega) (by omega), ho1ev,
        getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega),
        ← getElem!_pos out1.val j (by omega)]
    rw [hsplit, List.map_append, hsame, hbytes]; rfl
  · intro hfu
    have hsame : out3.val.slice 108 236 = out2.val.slice 108 236 := by
      apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
      intro j hj1 hj2
      rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos out2.val j (by omega)]
      exact hpres3 j (by omega) (by omega)
    rw [hsame]; exact hfile2 hfu
  · intro j hj hcond
    have hne_pos : j ≠ pos.val := by
      rcases hcond with h | h | h | h | h <;> omega
    have h1 : out3.val[j]! = out2.val[j]! := by
      apply hpres3 j hj
      rcases hcond with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.2.2)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
    have h2 : out2.val[j]! = out1e.val[j]! := by
      apply hpres2 j hj
      rcases hcond with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h.2.2)
      · exact Or.inl h.2.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inl (by omega))
    rw [← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
    rw [h1, h2, ho1ev, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (Ne.symm hne_pos), ← getElem!_pos out1.val j (by omega)]
    apply hpres1 j hj
    rcases hcond with h | h | h | h | h <;> omega

/-! ## `emit_one_allocated` and `emit_allocated` specification -/

/-- Exact byte split and per-area instances for one option entry under budgets `(fi, si)`. -/
def allocSplit (len fi si : Nat) : Nat × Nat × Nat :=
  let df := min len (fi - 2)
  let ds := min (len - df) (si - 2)
  (len - df - ds, df, ds)

def allocOptInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, _, _) := allocSplit v.length fi si
  if 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2) then chunksInsts code (v.take ol) else []

def allocFileInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, df, _) := allocSplit v.length fi si
  if 2 ≤ fi then [(code, (v.drop ol).take df)] else []

def allocSnameInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, df, _) := allocSplit v.length fi si
  if 2 ≤ si then [(code, v.drop (ol + df))] else []

def allocOptCost (len fi si : Nat) : Nat :=
  let (ol, _, _) := allocSplit len fi si
  if 0 < ol ∨ (len = 0 ∧ fi < 2 ∧ si < 2) then minTlvCost ol else 0

def allocFileCost (len fi si : Nat) : Nat :=
  let (_, df, _) := allocSplit len fi si
  if 2 ≤ fi then df + 2 else 0

def allocSnameCost (len fi si : Nat) : Nat :=
  let (_, _, ds) := allocSplit len fi si
  if 2 ≤ si then ds + 2 else 0

theorem collect_alloc_insts (code c : UInt8) (v : Dhcp.Bytes) (fi si : Nat) :
    Dhcp.collect (allocOptInsts code v fi si ++ allocFileInsts code v fi si ++
      allocSnameInsts code v fi si) c =
      if c = code then some v else none := by
  unfold allocOptInsts allocFileInsts allocSnameInsts allocSplit
  dsimp only
  set df := min v.length (fi - 2)
  set ds := min (v.length - df) (si - 2)
  set ol := v.length - df - ds
  simp only [collect_append]
  have hsum : ol + df + ds = v.length := by omega
  have hpart : v.take ol ++ (v.drop ol).take df ++ v.drop (ol + df) = v := by
    have h1 : (v.drop ol).take df ++ v.drop (ol + df) = v.drop ol := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [List.append_assoc, h1, List.take_append_drop]
  by_cases hcc : c = code
  · subst hcc
    simp only [↓reduceIte]
    have h1 : ∀ l : Dhcp.Bytes, Dhcp.collect [(c, l)] c = some l := by
      intro l; simp [collect_cons]
    have hnot : ¬ (0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2)) →
        (2 ≤ fi ∨ 2 ≤ si) ∧ v.take ol = [] := by
      intro h
      push Not at h
      have hol0 : ol = 0 := by omega
      refine ⟨?_, by simp [hol0]⟩
      by_cases hv0 : v.length = 0
      · by_contra hlt; push Not at hlt; have := h.2 hv0 hlt.1; omega
      · by_contra hlt; push Not at hlt
        have : fi - 2 = 0 := by omega
        have : si - 2 = 0 := by omega
        have : df = 0 := by omega
        have : ds = 0 := by omega
        omega
    by_cases ho : 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2)
    · simp only [ho, ↓reduceIte, collect_chunksInsts]
      by_cases hf : 2 ≤ fi
      · by_cases hs : 2 ≤ si
        · simp only [hf, hs, ↓reduceIte, h1, joinO, List.append_assoc]; rw [← List.append_assoc, hpart]
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : v.take ol ++ (v.drop ol).take df = v := by (conv_rhs => rw [← hpart]); rw [hdrop, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
      · have hdf0 : df = 0 := by omega
        by_cases hs : 2 ≤ si
        · have hpart' : v.take ol ++ v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [hdf0, List.take_zero, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : v.take ol = v := by (conv_rhs => rw [← hpart]); rw [hdrop, hdf0, List.take_zero, List.append_nil, List.append_nil]
          simp only [hf, hs, ↓reduceIte, collect_nil, joinO, hpart']
    · obtain ⟨hfs, htake0⟩ := hnot ho
      simp only [ho, ↓reduceIte, collect_nil, joinO_none_left]
      by_cases hf : 2 ≤ fi
      · by_cases hs : 2 ≤ si
        · have hpart' : (v.drop ol).take df ++ v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [htake0, List.nil_append]
          simp only [hf, hs, ↓reduceIte, h1, joinO, hpart']
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : (v.drop ol).take df = v := by (conv_rhs => rw [← hpart]); rw [htake0, hdrop, List.nil_append, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
      · have hs : 2 ≤ si := hfs.resolve_left hf
        have hdf0 : df = 0 := by omega
        have hpart' : v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [htake0, hdf0, List.take_zero, List.nil_append, List.nil_append]
        simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
  · simp only [hcc, ↓reduceIte]
    have hne : code ≠ c := fun h => hcc h.symm
    have h0 : ∀ l : Dhcp.Bytes, Dhcp.collect [(code, l)] c = none := by
      intro l; simp [collect_cons, hne]
    by_cases ho : 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2) <;>
      by_cases hf : 2 ≤ fi <;> by_cases hs : 2 ≤ si <;>
      simp only [ho, hf, hs, ↓reduceIte, collect_chunksInsts, collect_nil, hcc, h0, joinO_none_left]

theorem alloc_insts_ok (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat)
    (h0 : code ≠ 0) (h255 : code ≠ 255) (hfi : fi ≤ 255) (hsi : si ≤ 255) :
    (∀ p ∈ allocOptInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) ∧
    (∀ p ∈ allocFileInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) ∧
    (∀ p ∈ allocSnameInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold allocOptInsts at hp
    dsimp only [allocSplit] at hp
    by_cases ho : 0 < v.length - min v.length (fi - 2) - min (v.length - min v.length (fi - 2)) (si - 2) ∨
        (v.length = 0 ∧ fi < 2 ∧ si < 2)
    · simp only [ho, ↓reduceIte] at hp
      have h1 := chunksInsts_codes code _ p hp
      exact ⟨h1.1, h1.1 ▸ h0, h1.1 ▸ h255, h1.2⟩
    · simp only [ho, ↓reduceIte, List.not_mem_nil] at hp
  · intro p hp
    unfold allocFileInsts at hp
    dsimp only [allocSplit] at hp
    by_cases hf : 2 ≤ fi
    · simp only [hf, ↓reduceIte, List.mem_singleton] at hp; subst hp
      refine ⟨rfl, h0, h255, ?_⟩
      simp only [List.length_take]; omega
    · simp only [hf, ↓reduceIte, List.not_mem_nil] at hp
  · intro p hp
    unfold allocSnameInsts at hp
    dsimp only [allocSplit] at hp
    by_cases hs : 2 ≤ si
    · simp only [hs, ↓reduceIte, List.mem_singleton] at hp; subst hp
      refine ⟨rfl, h0, h255, ?_⟩
      simp only [List.length_drop]; omega
    · simp only [hs, ↓reduceIte, List.not_mem_nil] at hp

theorem area_cap_spec (space : Usize) :
    ∃ r, dhcp.area_cap space = ok r ∧ r.val = space.val - 2 := by
  unfold dhcp.area_cap
  refine ⟨core.num.Usize.saturating_sub space 2#usize, rfl, ?_⟩
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
  have hlt : space.val - 2 < 2 ^ System.Platform.numBits := by
    have := space.hmax; simp only [UScalarTy.numBits] at this; omega
  exact Nat.mod_eq_of_lt hlt

theorem emit_one_allocated_spec (e : dhcp.OptionEntry) (values out : Slice U8)
    (fi si : Usize) (cursors : Array Usize 3#usize) (limit : Usize)
    (hbounds : e.start.val + e.len.val ≤ values.val.length)
    (helen : e.len.val ≤ 65507)
    (hfi : fi.val ≤ 255) (hsi : si.val ≤ 255)
    (hlim : 240 ≤ limit.val ∧ limit.val ≤ out.val.length)
    (hc0 : 240 ≤ (cursors.val[0]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[0]'(by rw [cursors.property]; simp)).val ≤ limit.val - 1)
    (hc1 : 108 ≤ (cursors.val[1]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[1]'(by rw [cursors.property]; simp)).val ≤ 235)
    (hc2 : 44 ≤ (cursors.val[2]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[2]'(by rw [cursors.property]; simp)).val ≤ 107) :
    let c0 := (cursors.val[0]'(by rw [cursors.property]; simp)).val
    let c1 := (cursors.val[1]'(by rw [cursors.property]; simp)).val
    let c2 := (cursors.val[2]'(by rw [cursors.property]; simp)).val
    let oc := allocOptCost e.len.val fi.val si.val
    let fc := allocFileCost e.len.val fi.val si.val
    let sc := allocSnameCost e.len.val fi.val si.val
    ∃ r cursors' out',
      dhcp.emit_one_allocated e values fi si cursors limit out = ok (r, cursors', out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () =>
        c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
        (cursors'.val[0]'(by rw [cursors'.property]; simp)).val = c0 + oc ∧
        (cursors'.val[1]'(by rw [cursors'.property]; simp)).val = c1 + fc ∧
        (cursors'.val[2]'(by rw [cursors'.property]; simp)).val = c2 + sc ∧
        (out'.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c2 (c2 + sc)).map ofW =
          (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length),
          ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
  intro c0 c1 c2 oc fc sc
  have hfi_at : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  unfold dhcp.emit_one_allocated
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
  obtain ⟨fcap, hfcap, hfcapv⟩ := area_cap_spec fi
  obtain ⟨scap, hscap, hscapv⟩ := area_cap_spec si
  set df : Usize := if e.len < fcap then e.len else fcap
  have hdf_eval : (if e.len < fcap then ok e.len else ok fcap) = ok df := by
    by_cases h : e.len < fcap <;> simp [df, h]
  have hdfv : df.val = min e.len.val (fi.val - 2) := by
    by_cases h : e.len < fcap
    · have h1 : e.len.val < fcap.val := h; simp [df, h]; omega
    · have h1 : ¬ e.len.val < fcap.val := h; simp [df, h]; omega
  obtain ⟨rem1, hrem1, hrem1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := e.len) (y := df) (by change df.val ≤ e.len.val; omega))
  have hrem1v' : rem1.val = e.len.val - df.val := by
    have h1 := hrem1v.1; change rem1.val = e.len.val - df.val at h1; exact h1
  set ds : Usize := if rem1 < scap then rem1 else scap
  have hds_eval : (if rem1 < scap then ok rem1 else ok scap) = ok ds := by
    by_cases h : rem1 < scap <;> simp [ds, h]
  have hdsv : ds.val = min (e.len.val - df.val) (si.val - 2) := by
    by_cases h : rem1 < scap
    · have h1 : rem1.val < scap.val := h; simp [ds, h]; omega
    · have h1 : ¬ rem1.val < scap.val := h; simp [ds, h]; omega
  obtain ⟨ol, hol, holv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem1) (y := ds) (by change ds.val ≤ rem1.val; omega))
  have holv' : ol.val = e.len.val - df.val - ds.val := by
    have h1 := holv.1; change ol.val = rem1.val - ds.val at h1; omega
  rw [hendp, bind_ok, hval, bind_ok, hfcap, bind_ok, hscap, bind_ok, hdf_eval, bind_ok,
    hrem1, bind_ok, hds_eval, bind_ok, hol, bind_ok]
  -- Helper step for sname area (given updated cursors and out)
  have hstep_s : ∀ (cur : Array Usize 3#usize) (buf : Slice U8),
      buf.val.length = out.val.length →
      (cur.val[0]'(by rw [cur.property]; simp)).val = c0 + oc →
      (cur.val[1]'(by rw [cur.property]; simp)).val = c1 + fc →
      (cur.val[2]'(by rw [cur.property]; simp)).val = c2 →
      c0 + oc ≤ limit.val - 1 → c1 + fc ≤ 235 →
      (buf.val.slice c0 (c0 + oc)).map ofW =
        (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) →
      (buf.val.slice c1 (c1 + fc)).map ofW =
        (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) →
      (∀ j (_ : j < out.val.length),
        ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) →
        buf.val[j]! = out.val[j]!) →
      ∃ (r : core.result.Result Unit dhcp.EncodeError), ∃ cur' out',
        (if si >= 2#usize then do
            let i12 ← ds + 2#usize
            let i13 ← dhcp.FILE_AT - 1#usize
            let i14 ← Array.index_usize cur 2#usize
            let i15 ← i13 - i14
            if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
            else do
              let i10 ← ol + df
              let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                { start := i10, «end» := e.len }
              let (i16, out3) ← dhcp.write_tlv buf i14 e.code s2
              let cursors3 ← Array.update cur 2#usize i16
              ok (core.result.Result.Ok (), cursors3, out3)
         else ok (core.result.Result.Ok (), cur, buf)) = ok (r, cur', out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok () =>
          c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
          (cur'.val[0]'(by rw [cur'.property]; simp)).val = c0 + oc ∧
          (cur'.val[1]'(by rw [cur'.property]; simp)).val = c1 + fc ∧
          (cur'.val[2]'(by rw [cur'.property]; simp)).val = c2 + sc ∧
          (out'.val.slice c0 (c0 + oc)).map ofW =
            (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (out'.val.slice c1 (c1 + fc)).map ofW =
            (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (out'.val.slice c2 (c2 + sc)).map ofW =
            (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (∀ j (_ : j < out.val.length),
            ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
            out'.val[j]! = out.val[j]!)
        | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
    intro cur buf hblen hc0' hc1' hc2' hfit0 hfit1 hbo hbf hpres_of
    by_cases hsi2 : si >= 2#usize
    · have hsi_ge : 2 ≤ si.val := hsi2
      have hsc_eq : sc = ds.val + 2 := by
        simp only [sc, allocSnameCost, allocSplit, hsi_ge, ↓reduceIte, hdfv, hdsv]
      obtain ⟨i12, hi12, hi12v⟩ := Library.ok_of_spec (Usize.add_spec (x := ds) (y := 2#usize) (by have := usize_max_ge_2_32; scalar_tac))
      have hi12v' : i12.val = ds.val + 2 := by simpa using hi12v
      obtain ⟨i13, hi13, hi13v⟩ := Library.ok_of_spec (Usize.sub_spec (x := dhcp.FILE_AT) (y := 1#usize) (by rw [hfi_at]; decide))
      have hi13v' : i13.val = 107 := by have h1 := hi13v.1; change i13.val = dhcp.FILE_AT.val - 1 at h1; omega
      have hidx2 := array_idx cur 2#usize (by simp)
      set cur2 := cur.val[2]'(by rw [cur.property]; simp)
      have hcur2v : cur2.val = c2 := hc2'
      obtain ⟨i15, hi15, hi15v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i13) (y := cur2) (by change cur2.val ≤ i13.val; omega))
      have hi15v' : i15.val = 107 - c2 := by have h1 := hi15v.1; change i15.val = i13.val - cur2.val at h1; omega
      by_cases hgt : i12 > i15
      · have hfail : 107 < c2 + sc := by have : i15.val < i12.val := hgt; omega
        refine ⟨_, cur, buf, by simp [hsi2, hi12, hi13, hidx2, cur2, hi15, hgt], hblen, fun h => by omega⟩
      · have hfit2 : c2 + sc ≤ 107 := by have : ¬ i15.val < i12.val := hgt; omega
        obtain ⟨i10, hi10, hi10v⟩ := Library.ok_of_spec (Usize.add_spec (x := ol) (y := df) (by scalar_tac))
        have hi10v' : i10.val = ol.val + df.val := by simpa using hi10v
        obtain ⟨s2, hs2, hs2v⟩ := DhcpValues.range_index val i10 e.len (by omega) (by omega)
        have hs2_len : s2.val.length = ds.val := by
          rw [hs2v, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨i16, out3, htlv, hi16v, hl3, hbytes3, hpres3⟩ :=
          write_tlv_spec buf cur2 e.code s2 (by omega) (by omega)
        obtain ⟨cur3, hcur3, hcur3v⟩ := array_update_ok cur 2#usize i16 (by simp)
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst] at hs2
        refine ⟨_, cur3, out3, by simp [hsi2, hi12, hi13, hidx2, cur2, hi15, hgt, hi10, hs2, htlv, hcur3],
          by omega, hfit0, hfit1, hfit2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcur3v, List.getElem_set_ne (by decide)]; exact hc0'
        · rw [hcur3v, List.getElem_set_ne (by decide)]; exact hc1'
        · rw [hcur3v, List.getElem_set_self]; omega
        · have hsame : out3.val.slice c0 (c0 + oc) = buf.val.slice c0 (c0 + oc) := by
            apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
            intro j hj1 hj2
            rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos buf.val j (by omega)]
            exact hpres3 j (by omega) (Or.inr (by omega))
          rw [hsame]; exact hbo
        · have hsame : out3.val.slice c1 (c1 + fc) = buf.val.slice c1 (c1 + fc) := by
            apply slice_eq_of_getElem _ _ c1 (c1 + fc) (by omega) (by omega)
            intro j hj1 hj2
            rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos buf.val j (by omega)]
            exact hpres3 j (by omega) (Or.inr (by omega))
          rw [hsame]; exact hbf
        · have hs2_wire : wire s2 = (entryBytes e values).drop (ol.val + df.val) := by
            rw [← hval_wire, wire, wire, hs2v, List.slice, ← List.map_take, ← List.map_drop, hi10v']
            have htk : (val.val.drop (ol.val + df.val)).take (e.len.val - (ol.val + df.val)) =
                val.val.drop (ol.val + df.val) := List.take_of_length_le (by simp; omega)
            rw [htk]
          have hslice_eq : out3.val.slice c2 (c2 + sc) = out3.val.slice cur2.val i16.val := by
            congr 1 <;> omega
          rw [hslice_eq, hbytes3, hs2_wire]
          simp only [allocSnameInsts, allocSplit, hsi_ge, ↓reduceIte, List.flatMap_singleton,
            ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv']
        · intro j hj hn0 hn1 hn2
          rw [hpres3 j (by omega) (by omega), hpres_of j hj hn0 hn1]
    · have hsi_lt : ¬ (2 ≤ si.val) := hsi2
      have hsc0 : sc = 0 := by simp [sc, allocSnameCost, hsi_lt]
      refine ⟨_, cur, buf, by simp [hsi2], hblen, hfit0, hfit1, by omega, hc0', hc1', by omega,
        hbo, hbf, ?_, fun j hj hn0 hn1 _ => hpres_of j hj hn0 hn1⟩
      simp [hsc0, List.slice, allocSnameInsts, hsi_lt]
  -- Helper step for file + sname areas (given updated cursors and out after options)
  have hstep_fs : ∀ (cur : Array Usize 3#usize) (buf : Slice U8),
      buf.val.length = out.val.length →
      (cur.val[0]'(by rw [cur.property]; simp)).val = c0 + oc →
      (cur.val[1]'(by rw [cur.property]; simp)).val = c1 →
      (cur.val[2]'(by rw [cur.property]; simp)).val = c2 →
      c0 + oc ≤ limit.val - 1 →
      (buf.val.slice c0 (c0 + oc)).map ofW =
        (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) →
      (∀ j (_ : j < out.val.length), ¬ (c0 ≤ j ∧ j < c0 + oc) → buf.val[j]! = out.val[j]!) →
      ∃ (r : core.result.Result Unit dhcp.EncodeError), ∃ cur' out',
        (if fi >= 2#usize then do
            let i6 ← df + 2#usize
            let i7 ← dhcp.OPTIONS_AT - 1#usize
            let i8 ← Array.index_usize cur 1#usize
            let i9 ← i7 - i8
            if i6 > i9 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
            else do
              let i10 ← ol + df
              let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                { start := ol, «end» := i10 }
              let (i11, out2) ← dhcp.write_tlv buf i8 e.code s1
              let (_, back1) ← Array.index_mut_usize cur 1#usize
              let cur2 := back1 i11
              if si >= 2#usize then do
                let i12 ← ds + 2#usize
                let i13 ← dhcp.FILE_AT - 1#usize
                let i14 ← Array.index_usize cur2 2#usize
                let i15 ← i13 - i14
                if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur2, out2)
                else do
                  let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                    { start := i10, «end» := e.len }
                  let (i16, out3) ← dhcp.write_tlv out2 i14 e.code s2
                  let cursors3 ← Array.update cur2 2#usize i16
                  ok (core.result.Result.Ok (), cursors3, out3)
              else ok (core.result.Result.Ok (), cur2, out2)
         else
           if si >= 2#usize then do
             let i6 ← ds + 2#usize
             let i7 ← dhcp.FILE_AT - 1#usize
             let i8 ← Array.index_usize cur 2#usize
             let i9 ← i7 - i8
             if i6 > i9 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
             else do
               let i10 ← ol + df
               let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                 { start := i10, «end» := e.len }
               let (i11, out2) ← dhcp.write_tlv buf i8 e.code s1
               let cursors2 ← Array.update cur 2#usize i11
               ok (core.result.Result.Ok (), cursors2, out2)
           else ok (core.result.Result.Ok (), cur, buf)) = ok (r, cur', out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok () =>
          c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
          (cur'.val[0]'(by rw [cur'.property]; simp)).val = c0 + oc ∧
          (cur'.val[1]'(by rw [cur'.property]; simp)).val = c1 + fc ∧
          (cur'.val[2]'(by rw [cur'.property]; simp)).val = c2 + sc ∧
          (out'.val.slice c0 (c0 + oc)).map ofW =
            (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (out'.val.slice c1 (c1 + fc)).map ofW =
            (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (out'.val.slice c2 (c2 + sc)).map ofW =
            (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
          (∀ j (_ : j < out.val.length),
            ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
            out'.val[j]! = out.val[j]!)
        | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
    intro cur buf hblen hc0' hc1' hc2' hfit0 hbo hpres_o
    by_cases hfi2 : fi >= 2#usize
    · have hfi_ge : 2 ≤ fi.val := hfi2
      have hfc_eq : fc = df.val + 2 := by
        simp only [fc, allocFileCost, allocSplit, hfi_ge, ↓reduceIte, hdfv]
      obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := df) (y := 2#usize) (by have := usize_max_ge_2_32; scalar_tac))
      have hi6v' : i6.val = df.val + 2 := by simpa using hi6v
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.sub_spec (x := dhcp.OPTIONS_AT) (y := 1#usize) (by rw [hop_at]; decide))
      have hi7v' : i7.val = 235 := by have h1 := hi7v.1; change i7.val = dhcp.OPTIONS_AT.val - 1 at h1; omega
      have hidx1 := array_idx cur 1#usize (by simp)
      set cur1 := cur.val[1]'(by rw [cur.property]; simp)
      have hcur1v : cur1.val = c1 := hc1'
      obtain ⟨i9, hi9, hi9v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i7) (y := cur1) (by change cur1.val ≤ i7.val; omega))
      have hi9v' : i9.val = 235 - c1 := by have h1 := hi9v.1; change i9.val = i7.val - cur1.val at h1; omega
      by_cases hgt : i6 > i9
      · have hfail : 235 < c1 + fc := by have : i9.val < i6.val := hgt; omega
        refine ⟨_, cur, buf, by simp [hfi2, hi6, hi7, hidx1, cur1, hi9, hgt], hblen, fun h => by omega⟩
      · have hfit1 : c1 + fc ≤ 235 := by have : ¬ i9.val < i6.val := hgt; omega
        obtain ⟨i10, hi10, hi10v⟩ := Library.ok_of_spec (Usize.add_spec (x := ol) (y := df) (by scalar_tac))
        have hi10v' : i10.val = ol.val + df.val := by simpa using hi10v
        obtain ⟨s1, hs1, hs1v⟩ := DhcpValues.range_index val ol i10 (by omega) (by omega)
        have hs1_len : s1.val.length = df.val := by
          rw [hs1v, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨i11, out2, htlv, hi11v, hl2, hbytes2, hpres2⟩ :=
          write_tlv_spec buf cur1 e.code s1 (by omega) (by omega)
        obtain ⟨_, back1, hmut1, -, hback1⟩ := array_index_mut_ok cur 1#usize (by simp)
        set cur2 := back1 i11
        have hcur2v : cur2.val = cur.val.set 1 i11 := hback1 i11
        have hcur2_0 : (cur2.val[0]'(by rw [cur2.property]; simp)).val = c0 + oc := by
          simp only [hcur2v, List.getElem_set_ne (by decide)]; exact hc0'
        have hcur2_1 : (cur2.val[1]'(by rw [cur2.property]; simp)).val = c1 + fc := by
          simp only [hcur2v, List.getElem_set_self]; omega
        have hcur2_2 : (cur2.val[2]'(by rw [cur2.property]; simp)).val = c2 := by
          simp only [hcur2v, List.getElem_set_ne (by decide)]; exact hc2'
        have hbo2 : (out2.val.slice c0 (c0 + oc)).map ofW =
            (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
          have hsame : out2.val.slice c0 (c0 + oc) = buf.val.slice c0 (c0 + oc) := by
            apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
            intro j hj1 hj2
            rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos buf.val j (by omega)]
            exact hpres2 j (by omega) (Or.inr (by omega))
          rw [hsame]; exact hbo
        have hbf2 : (out2.val.slice c1 (c1 + fc)).map ofW =
            (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
          have hs1_wire : wire s1 = ((entryBytes e values).drop ol.val).take df.val := by
            rw [← hval_wire, wire, wire, hs1v, List.slice, ← List.map_take, ← List.map_drop, hi10v']
            have : ol.val + df.val - ol.val = df.val := by omega
            rw [this]
          have hslice_eq : out2.val.slice c1 (c1 + fc) = out2.val.slice cur1.val i11.val := by
            congr 1 <;> omega
          rw [hslice_eq, hbytes2, hs1_wire]
          simp only [allocFileInsts, allocSplit, hfi_ge, ↓reduceIte, List.flatMap_singleton,
            ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv']
        have hpres_of : ∀ j (_ : j < out.val.length),
            ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) →
            out2.val[j]! = out.val[j]! := by
          intro j hj hn0 hn1
          rw [hpres2 j (by omega) (by omega), hpres_o j hj hn0]
        obtain ⟨r, cur3, out3, hs_ev, hl3, hs_post⟩ :=
          hstep_s cur2 out2 (by omega) hcur2_0 hcur2_1 hcur2_2 hfit0 hfit1 hbo2 hbf2 hpres_of
        refine ⟨r, cur3, out3, ?_, hl3, hs_post⟩
        simp only [hfi2, ↓reduceIte, hi6, bind_ok, hi7, hidx1, cur1, hi9, hgt, hi10, hs1, htlv, hmut1]
        have hsi_ev' : (if si >= 2#usize then do
              let i12 ← ds + 2#usize
              let i13 ← dhcp.FILE_AT - 1#usize
              let i14 ← Array.index_usize cur2 2#usize
              let i15 ← i13 - i14
              if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur2, out2)
              else do
                let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                  { start := i10, «end» := e.len }
                let (i16, out3) ← dhcp.write_tlv out2 i14 e.code s2
                let cursors3 ← Array.update cur2 2#usize i16
                ok (core.result.Result.Ok (), cursors3, out3)
            else ok (core.result.Result.Ok (), cur2, out2)) = ok (r, cur3, out3) := by
          by_cases hsi2 : si >= 2#usize
          · simp only [hsi2, ↓reduceIte, hi10, bind_ok] at hs_ev ⊢; exact hs_ev
          · simp only [hsi2, ↓reduceIte] at hs_ev ⊢; exact hs_ev
        exact hsi_ev'
    · have hfi_lt : ¬ (2 ≤ fi.val) := hfi2
      have hfc0 : fc = 0 := by simp [fc, allocFileCost, hfi_lt]
      have hbf0 : (buf.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
        simp [hfc0, List.slice, allocFileInsts, hfi_lt]
      obtain ⟨r, cur3, out3, hs_ev, hl3, hs_post⟩ :=
        hstep_s cur buf hblen hc0' (by omega) hc2' hfit0 (by omega) hbo hbf0 (fun j hj hn0 _ => hpres_o j hj hn0)
      refine ⟨r, cur3, out3, ?_, hl3, hs_post⟩
      simp only [hfi2, ↓reduceIte]
      exact hs_ev
  -- Now handle options area branch
  have hcond_eq : ((ol > 0#usize) || (((e.len = 0#usize) && (fi < 2#usize)) && (si < 2#usize))) =
      decide (0 < ol.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
    constructor
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  rw [hcond_eq]
  by_cases ho : 0 < ol.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2)
  · have hoc_eq : oc = minTlvCost ol.val := by
      simp only [oc, allocOptCost, allocSplit, hdfv, hdsv, holv', ho, ↓reduceIte]
    simp only [ho, decide_true, ↓reduceIte]
    obtain ⟨need, hneed, hneedv⟩ := min_tlv_cost_spec ol (by have := usize_max_ge_2_32; unfold minTlvCost; split <;> omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := limit) (y := 1#usize) (by change 1 ≤ limit.val; omega))
    have hi2v' : i2.val = limit.val - 1 := by have h1 := hi2v.1; change i2.val = limit.val - 1 at h1; exact h1
    have hidx0 := array_idx cursors 0#usize (by simp)
    set cur0 := cursors.val[0]'(by rw [cursors.property]; simp)
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i2) (y := cur0) (by change cur0.val ≤ i2.val; omega))
    have hi4v' : i4.val = limit.val - 1 - c0 := by have h1 := hi4v.1; change i4.val = i2.val - cur0.val at h1; omega
    rw [hneed, bind_ok, hi2, bind_ok, hidx0, bind_ok, hi4, bind_ok]
    by_cases hgt : need > i4
    · have hfail : limit.val - 1 < c0 + oc := by have : i4.val < need.val := hgt; omega
      simp only [hgt, ↓reduceIte]
      exact ⟨_, cursors, out, rfl, rfl, fun h => by omega⟩
    · have hfit0 : c0 + oc ≤ limit.val - 1 := by have : ¬ i4.val < need.val := hgt; omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨s, hs, hsv⟩ := range_to_index val ol (by omega)
      have hs_len : s.val.length = ol.val := by rw [hsv, List.length_take, Nat.min_eq_left (by omega)]
      obtain ⟨i5, out1, hwc, hi5v, hl1, hbytes1, hpres1⟩ :=
        write_chunks_spec out cur0 e.code s (by rw [hs_len]; omega)
      obtain ⟨_, back0, hmut0, -, hback0⟩ := array_index_mut_ok cursors 0#usize (by simp)
      set cursors1 := back0 i5
      have hcur1v : cursors1.val = cursors.val.set 0 i5 := hback0 i5
      have hc1_0 : (cursors1.val[0]'(by rw [cursors1.property]; simp)).val = c0 + oc := by
        simp only [hcur1v, List.getElem_set_self]; omega
      have hc1_1 : (cursors1.val[1]'(by rw [cursors1.property]; simp)).val = c1 := by
        simp only [hcur1v, List.getElem_set_ne (by decide)]; rfl
      have hc1_2 : (cursors1.val[2]'(by rw [cursors1.property]; simp)).val = c2 := by
        simp only [hcur1v, List.getElem_set_ne (by decide)]; rfl
      have hbo1 : (out1.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
        have hs_wire : wire s = (entryBytes e values).take ol.val := by
          rw [← hval_wire, wire, wire, hsv, List.map_take]
        have hslice_eq : out1.val.slice c0 (c0 + oc) = out1.val.slice cur0.val i5.val := by
          congr 1; omega
        rw [hslice_eq, hbytes1, hs_wire]
        simp only [allocOptInsts, allocSplit, ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv',
          ho, ↓reduceIte, chunksBytes]
      have hpres_o : ∀ j (_ : j < out.val.length), ¬ (c0 ≤ j ∧ j < c0 + oc) → out1.val[j]! = out.val[j]! := by
        intro j hj hn0; exact hpres1 j hj (by omega)
      obtain ⟨r, cur', out', hfs_ev, hl', hfs_post⟩ :=
        hstep_fs cursors1 out1 hl1 hc1_0 hc1_1 hc1_2 hfit0 hbo1 hpres_o
      rw [hs, bind_ok]
      simp only [hwc, bind_ok, hmut0]
      refine ⟨r, cur', out', ?_, hl', hfs_post⟩
      exact hfs_ev
  · have hoc0 : oc = 0 := by simp [oc, allocOptCost, allocSplit, hdfv, hdsv, holv', ho]
    simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbo0 : (out.val.slice c0 (c0 + oc)).map ofW =
        (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
      simp only [hoc0, Nat.add_zero, List.slice, Nat.sub_self, List.take_zero, List.map_nil,
        allocOptInsts, allocSplit, ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv', ho, ↓reduceIte,
        List.flatMap_nil]
    exact hstep_fs cursors out rfl (by omega) rfl rfl (by omega) hbo0 (fun _ _ _ => rfl)

/-- Aggregated per-area instances emitted by `emit_allocated_loop` from index `start`. -/
def allocatedAreas (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (start : Nat) :
    List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) :=
  (List.range (options.val.length - start)).foldl (fun acc d =>
    let idx := start + d
    if h : idx < options.val.length then
      let e := options.val[idx]'h
      if e.code != 52#u8 then
        let fi := (af.val.getD idx 0#u8).val
        let si := (as_.val.getD idx 0#u8).val
        (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
         acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
         acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
      else acc
    else acc) ([], [], [])

/-- Aggregated per-area wire costs for `emit_allocated_loop` from index `start`. -/
def allocatedCosts (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (start : Nat) : Nat × Nat × Nat :=
  (List.range (options.val.length - start)).foldl (fun acc d =>
    let idx := start + d
    if h : idx < options.val.length then
      let e := options.val[idx]'h
      if e.code != 52#u8 then
        let fi := (af.val.getD idx 0#u8).val
        let si := (as_.val.getD idx 0#u8).val
        (acc.1 + allocOptCost e.len.val fi si,
         acc.2.1 + allocFileCost e.len.val fi si,
         acc.2.2 + allocSnameCost e.len.val fi si)
      else acc
    else acc) (0, 0, 0)

private theorem allocatedAreas_step (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (i : Nat) (hi : i < options.val.length) :
    let e := options.val[i]'hi
    let rest := allocatedAreas options values af as_ (i + 1)
    allocatedAreas options values af as_ i =
      if e.code != 52#u8 then
        let fi := (af.val.getD i 0#u8).val
        let si := (as_.val.getD i 0#u8).val
        (allocOptInsts (ofW e.code) (entryBytes e values) fi si ++ rest.1,
         allocFileInsts (ofW e.code) (entryBytes e values) fi si ++ rest.2.1,
         allocSnameInsts (ofW e.code) (entryBytes e values) fi si ++ rest.2.2)
      else rest := by
  -- Foldl append homomorphism
  have hfold_shift : ∀ (n st : Nat) (init : List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes)),
      (List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) init =
      (init.1 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).1,
       init.2.1 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).2.1,
       init.2.2 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).2.2) := by
    intro n
    induction n with
    | zero => intro st init; simp
    | succ m ih =>
      intro st init
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : st + m < options.val.length
      · simp only [hlt, ↓reduceDIte]
        by_cases h52 : (options.val[st + m]'hlt).code != 52#u8
        · simp [h52, List.append_assoc]
        · simp [h52]
      · simp [hlt]
  unfold allocatedAreas
  have hsub : options.val.length - i = (options.val.length - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero, hi, ↓reduceDIte]
  have hshift_eq : (fun acc d =>
      if h : i + (d + 1) < options.val.length then
        let e := options.val[i + (d + 1)]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD (i + (d + 1)) 0#u8).val
          let si := (as_.val.getD (i + (d + 1)) 0#u8).val
          (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
        else acc
      else acc) =
    (fun acc d =>
      if h : (i + 1) + d < options.val.length then
        let e := options.val[(i + 1) + d]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD ((i + 1) + d) 0#u8).val
          let si := (as_.val.getD ((i + 1) + d) 0#u8).val
          (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
        else acc
      else acc) := by
    funext acc d
    have : i + (d + 1) = (i + 1) + d := by omega
    simp only [this]
  rw [hshift_eq]
  split
  · rw [hfold_shift]; simp
  · rfl

private theorem allocatedCosts_step (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (i : Nat) (hi : i < options.val.length) :
    let e := options.val[i]'hi
    let rest := allocatedCosts options af as_ (i + 1)
    allocatedCosts options af as_ i =
      if e.code != 52#u8 then
        let fi := (af.val.getD i 0#u8).val
        let si := (as_.val.getD i 0#u8).val
        (allocOptCost e.len.val fi si + rest.1,
         allocFileCost e.len.val fi si + rest.2.1,
         allocSnameCost e.len.val fi si + rest.2.2)
      else rest := by
  have hfold_shift : ∀ (n st : Nat) (init : Nat × Nat × Nat),
      (List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) init =
      (init.1 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).1,
       init.2.1 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).2.1,
       init.2.2 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).2.2) := by
    intro n
    induction n with
    | zero => intro st init; simp
    | succ m ih =>
      intro st init
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : st + m < options.val.length
      · simp only [hlt, ↓reduceDIte]
        by_cases h52 : (options.val[st + m]'hlt).code != 52#u8
        · simp [h52, Nat.add_assoc]
        · simp [h52]
      · simp [hlt]
  unfold allocatedCosts
  have hsub : options.val.length - i = (options.val.length - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero, hi, ↓reduceDIte]
  have hshift_eq : (fun acc d =>
      if h : i + (d + 1) < options.val.length then
        let e := options.val[i + (d + 1)]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD (i + (d + 1)) 0#u8).val
          let si := (as_.val.getD (i + (d + 1)) 0#u8).val
          (acc.1 + allocOptCost e.len.val fi si,
           acc.2.1 + allocFileCost e.len.val fi si,
           acc.2.2 + allocSnameCost e.len.val fi si)
        else acc
      else acc) =
    (fun acc d =>
      if h : (i + 1) + d < options.val.length then
        let e := options.val[(i + 1) + d]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD ((i + 1) + d) 0#u8).val
          let si := (as_.val.getD ((i + 1) + d) 0#u8).val
          (acc.1 + allocOptCost e.len.val fi si,
           acc.2.1 + allocFileCost e.len.val fi si,
           acc.2.2 + allocSnameCost e.len.val fi si)
        else acc
      else acc) := by
    funext acc d
    have : i + (d + 1) = (i + 1) + d := by omega
    simp only [this]
  rw [hshift_eq]
  split
  · rw [hfold_shift]; simp
  · rfl

private theorem collect_allocatedAreas (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (hnodup : (options.val.map (·.code)).Nodup) :
    ∀ k i, options.val.length - i = k → i ≤ options.val.length →
      ∀ c : UInt8, c ≠ 52 →
        let areas := allocatedAreas options values af as_ i
        Dhcp.collect (areas.1 ++ areas.2.1 ++ areas.2.2) c =
          ((options.val.drop i).find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi c _
    have hieq : i = options.val.length := by omega
    subst hieq
    simp [allocatedAreas]
  | succ k ih =>
    intro i hk hi c hc52
    have hlt : i < options.val.length := by omega
    rw [allocatedAreas_step options values af as_ i hlt, List.drop_eq_getElem_cons hlt]
    set e := options.val[i]'hlt
    have hne_rest : ∀ x ∈ options.val.drop (i + 1), x.code ≠ e.code := by
      intro x hx heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at heq
      rw [List.nodup_iff_injective_getElem] at hnodup
      have hidx := @hnodup ⟨i + 1 + j, by simp; omega⟩ ⟨i, by simp; omega⟩ (by simpa [e] using heq)
      simp at hidx; omega
    by_cases h52e : e.code = 52#u8
    · have hcne : (ofW 52#u8 == c) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hc52 h.symm
      simp only [h52e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hcne]
      exact ih (i + 1) (by omega) (by omega) c hc52
    · have h52b : (e.code != 52#u8) = true := bne_iff_ne.mpr h52e
      simp only [h52b, ↓reduceIte]
      set areas' := allocatedAreas options values af as_ (i + 1)
      have hreassoc :
          Dhcp.collect ((allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.1) ++
            (allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.2.1) ++
            (allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.2.2)) c =
          joinO (Dhcp.collect (allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++
              allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++
              allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c)
            (Dhcp.collect (areas'.1 ++ areas'.2.1 ++ areas'.2.2) c) := by
        -- For c = ofW e.code, rest is none; for c ≠ ofW e.code, current is none!
        have hih := ih (i + 1) (by omega) (by omega) c hc52
        simp only [collect_append] at hih ⊢
        by_cases hcc : c = ofW e.code
        · have hfind_none : (options.val.drop (i + 1)).find? (fun x => ofW x.code == c) = none := by
            rw [List.find?_eq_none]
            intro x hx; rw [beq_iff_eq, hcc]
            intro h; exact hne_rest x hx ((ofW_eq _ _).mp h)
          rw [hfind_none, Option.map_none] at hih
          have h0 : Dhcp.collect areas'.1 c = none ∧ Dhcp.collect areas'.2.1 c = none ∧ Dhcp.collect areas'.2.2 c = none := by
            cases h1 : Dhcp.collect areas'.1 c <;> cases h2 : Dhcp.collect areas'.2.1 c <;>
              cases h3 : Dhcp.collect areas'.2.2 c <;> simp_all [joinO]
          simp [h0.1, h0.2.1, h0.2.2]
        · have h0 : Dhcp.collect (allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c = none ∧
              Dhcp.collect (allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c = none ∧
              Dhcp.collect (allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c = none := by
            have hcol := collect_alloc_insts (ofW e.code) c (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val
            simp only [hcc, ↓reduceIte, collect_append] at hcol
            cases h1 : Dhcp.collect (allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c <;>
              cases h2 : Dhcp.collect (allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c <;>
              cases h3 : Dhcp.collect (allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c <;>
              simp_all [joinO]
          simp [h0.1, h0.2.1, h0.2.2]
      rw [hreassoc, collect_alloc_insts, ih (i + 1) (by omega) (by omega) c hc52]
      by_cases hcc : c = ofW e.code
      · subst hcc
        have hfind_none : (options.val.drop (i + 1)).find? (fun x => ofW x.code == ofW e.code) = none := by
          rw [List.find?_eq_none]
          intro x hx; rw [beq_iff_eq]
          intro h; exact hne_rest x hx ((ofW_eq _ _).mp h)
        simp [List.find?_cons, hfind_none]
      · have hne : (ofW e.code == c) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h => hcc h.symm
        simp [List.find?_cons, hcc, hne]

private theorem allocatedAreas_ok (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize)
    (hcodes : ∀ j (hj : j < options.val.length), options.val[j].code ≠ 0#u8 ∧ options.val[j].code ≠ 255#u8) :
    ∀ k i, options.val.length - i = k → i ≤ options.val.length →
      let areas := allocatedAreas options values af as_ i
      (∀ p ∈ areas.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ areas.2.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ areas.2.2, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hieq : i = options.val.length := by omega
    subst hieq; simp [allocatedAreas]
  | succ k ih =>
    intro i hk hi
    have hlt : i < options.val.length := by omega
    rw [allocatedAreas_step options values af as_ i hlt]
    obtain ⟨ih1, ih2, ih3⟩ := ih (i + 1) (by omega) (by omega)
    by_cases h52 : options.val[i].code = 52#u8
    · simp [h52, ih1, ih2, ih3]
    · have h52b : (options.val[i].code != 52#u8) = true := bne_iff_ne.mpr h52
      simp only [h52b, ↓reduceIte]
      have ⟨h0, h255⟩ := hcodes i hlt
      have h0' : ofW options.val[i].code ≠ 0 := fun h => h0 ((ofW_eq _ _).mp h)
      have h255' : ofW options.val[i].code ≠ 255 := fun h => h255 ((ofW_eq _ _).mp h)
      have h52' : ofW options.val[i].code ≠ 52 := fun h => h52 ((ofW_eq _ _).mp h)
      have hfi_le : (af.val.getD i 0#u8).val ≤ 255 := by have := u8_lt (af.val.getD i 0#u8); omega
      have hsi_le : (as_.val.getD i 0#u8).val ≤ 255 := by have := u8_lt (as_.val.getD i 0#u8); omega
      obtain ⟨ha1, ha2, ha3⟩ := alloc_insts_ok _ _ _ _ h0' h255' hfi_le hsi_le
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha1 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih1 p h
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha2 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih2 p h
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha3 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih3 p h

private theorem emit_allocated_loop_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (limit : Usize) (ov : dhcp.Overload)
    (hopt_len : options.val.length ≤ 256)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (helen : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507) :
    ∀ k (out : Slice U8) (cursors : Array Usize 3#usize) (i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      240 ≤ limit.val ∧ limit.val ≤ out.val.length →
      240 ≤ (cursors.val[0]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[0]'(by rw [cursors.property]; simp)).val ≤ limit.val - 1 →
      108 ≤ (cursors.val[1]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[1]'(by rw [cursors.property]; simp)).val ≤ 235 →
      44 ≤ (cursors.val[2]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[2]'(by rw [cursors.property]; simp)).val ≤ 107 →
      (Dhcp.usesFile (ovOf ov) = false → ∀ j (hj : j < options.val.length), i.val ≤ j →
        options.val[j].code ≠ 52#u8 → (af.val.getD j 0#u8).val < 2) →
      (Dhcp.usesSname (ovOf ov) = false → ∀ j (hj : j < options.val.length), i.val ≤ j →
        options.val[j].code ≠ 52#u8 → (as_.val.getD j 0#u8).val < 2) →
      let c0 := (cursors.val[0]'(by rw [cursors.property]; simp)).val
      let c1 := (cursors.val[1]'(by rw [cursors.property]; simp)).val
      let c2 := (cursors.val[2]'(by rw [cursors.property]; simp)).val
      let costs := allocatedCosts options af as_ i.val
      let areas := allocatedAreas options values af as_ i.val
      ∃ r out',
        dhcp.emit_allocated_loop options values af as_ out limit cursors ov i = ok (r, out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok len =>
          c0 + costs.1 ≤ limit.val - 1 ∧ c1 + costs.2.1 ≤ 235 ∧ c2 + costs.2.2 ≤ 107 ∧
          len.val = c0 + costs.1 + 1 ∧
          (out'.val.slice c0 len.val).map ofW =
            areas.1.flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
          (Dhcp.usesFile (ovOf ov) = true →
            (out'.val.slice c1 236).map ofW =
              areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (235 - (c1 + costs.2.1)) 0)) ∧
          (Dhcp.usesSname (ovOf ov) = true →
            (out'.val.slice c2 108).map ofW =
              areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (107 - (c2 + costs.2.2)) 0)) ∧
          (∀ j (_ : j < out.val.length),
            j < 44 ∨ (44 ≤ j ∧ j < c2) ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf ov) = false) ∨
            (108 ≤ j ∧ j < c1) ∨ (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf ov) = false) ∨
            (236 ≤ j ∧ j < c0) ∨ len.val ≤ j →
            out'.val[j]! = out.val[j]!)
        | .Err _ => ¬ (c0 + costs.1 ≤ limit.val - 1 ∧ c1 + costs.2.1 ≤ 235 ∧ c2 + costs.2.2 ≤ 107) := by
  intro k
  induction k with
  | zero =>
    intro out cursors i hk hi hlim hc0 hc1 hc2 _ _
    intro c0 c1 c2 costs areas
    have hieq : i.val = options.val.length := by omega
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hcosts0 : costs = (0, 0, 0) := by simp [costs, allocatedCosts, hieq]
    have hareas0 : areas = ([], [], []) := by simp [areas, allocatedAreas, hieq]
    rw [dhcp.emit_allocated_loop]
    simp only [hnot, ↓reduceIte, array_idx cursors 0#usize (by simp), bind_ok]
    set cur0 := cursors.val[0]'(by rw [cursors.property]; simp)
    obtain ⟨_, back0, hmut0, -, hback0⟩ := slice_index_mut_ok out cur0 (by omega)
    simp [hmut0, overload_file_spec]
    obtain ⟨out0, ho0_eq⟩ : ∃ x, x = back0 255#u8 := ⟨_, rfl⟩
    have ho0v : out0.val = out.val.set c0 255#u8 := by rw [ho0_eq]; exact hback0 255#u8
    have hl0 : out0.val.length = out.val.length := by rw [ho0v]; simp
    rw [← ho0_eq]
    have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
    have hfi_at : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
    -- file terminator
    have hstep_f : ∃ out1,
        (if Dhcp.usesFile (ovOf ov) = true then do
            let i3 ← Array.index_usize cursors 1#usize
            let out3 ← Slice.update out0 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.OPTIONS_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)
         else ok out0) = ok out1 ∧
        out1.val.length = out.val.length ∧
        (Dhcp.usesFile (ovOf ov) = true →
          (out1.val.slice c1 236).map ofW = 255 :: List.replicate (235 - c1) 0) ∧
        (∀ j (_ : j < out.val.length), j < c1 ∨ 236 ≤ j ∨ Dhcp.usesFile (ovOf ov) = false →
          out1.val[j]! = out0.val[j]!) := by
      cases hfu : Dhcp.usesFile (ovOf ov) with
      | false => exact ⟨out0, rfl, hl0, (fun h => by cases h), fun _ _ _ => rfl⟩
      | true =>
        have hidx1 := array_idx cursors 1#usize (by simp)
        set cur1 := cursors.val[1]'(by rw [cursors.property]; simp)
        obtain ⟨out3, hout3, hout3v⟩ := slice_update_ok out0 cur1 255#u8 (by omega)
        have hl3 : out3.val.length = out.val.length := by rw [hout3v]; simp [hl0]
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := cur1) (y := 1#usize) (by scalar_tac))
        have hi4v' : i4.val = c1 + 1 := by simpa using hi4v
        obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out3 i4 dhcp.OPTIONS_AT (by omega) (by omega)
        obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
        have hslen : s.val.length = 235 - c1 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨out1, ho1_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
        have ho1v : out1.val = out3.val.take (c1 + 1) ++ List.replicate (235 - c1) 0#u8 ++ out3.val.drop 236 := by
          have h1 := hback1 s1; rw [← ho1_eq, hs1v, hslen, hi4v'] at h1
          rw [h1, setSlice_eq_append _ _ (c1 + 1) (by rw [List.length_replicate]; omega), List.length_replicate]
          have : c1 + 1 + (235 - c1) = 236 := by omega
          rw [this]
        have hl1 : out1.val.length = out.val.length := by
          rw [ho1v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
        simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
        refine ⟨out1, by simp [hidx1, hout3, hi4, hmut1, hs1, ← ho1_eq],
          hl1, fun _ => ?_, ?_⟩
        · apply List.ext_getElem
          · simp [DhcpValues.slice_length _ _ _ (by omega)]; omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
            simp only [List.length_cons, List.length_replicate] at hj2
            cases j with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              have : out1.val[c1]'(by omega) = 255#u8 := by
                rw [← getElem!_pos out1.val c1 (by omega), ho1v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                  ← getElem!_pos out3.val c1 (by omega), hout3v,
                  getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              rw [this]; rfl
            | succ m =>
              simp only [List.getElem_cons_succ, List.getElem_replicate]
              have : out1.val[c1 + (m + 1)]'(by omega) = 0#u8 := by
                rw [← getElem!_pos out1.val (c1 + (m + 1)) (by omega), ho1v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
              rw [this]; rfl
        · intro j hj hcond
          rcases hcond with hlt | hge | hf
          · rw [ho1v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
              List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
              ← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out0.val j (by omega)]
          · rw [ho1v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
            simp only [List.length_append, List.length_take, List.length_replicate,
              Nat.min_eq_left (by omega : c1 + 1 ≤ out3.val.length), List.getElem_drop]
            have heq : 236 + (j - (c1 + 1 + (235 - c1))) = j := by omega
            simp only [heq]
            rw [← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out0.val j (by omega)]
          · cases hf
    obtain ⟨out1, hout1, hl1, hf1, hpres1⟩ := hstep_f
    rw [hout1, bind_ok, overload_sname_spec, bind_ok]
    -- sname terminator
    have hstep_s : ∃ out2,
        (if Dhcp.usesSname (ovOf ov) = true then do
            let i3 ← Array.index_usize cursors 2#usize
            let out3 ← Slice.update out1 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.FILE_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)
         else ok out1) = ok out2 ∧
        out2.val.length = out.val.length ∧
        (Dhcp.usesSname (ovOf ov) = true →
          (out2.val.slice c2 108).map ofW = 255 :: List.replicate (107 - c2) 0) ∧
        (∀ j (_ : j < out.val.length), j < c2 ∨ 108 ≤ j ∨ Dhcp.usesSname (ovOf ov) = false →
          out2.val[j]! = out1.val[j]!) := by
      cases hsu : Dhcp.usesSname (ovOf ov) with
      | false => exact ⟨out1, rfl, hl1, (fun h => by cases h), fun _ _ _ => rfl⟩
      | true =>
        have hidx2 := array_idx cursors 2#usize (by simp)
        set cur2 := cursors.val[2]'(by rw [cursors.property]; simp)
        obtain ⟨out3, hout3, hout3v⟩ := slice_update_ok out1 cur2 255#u8 (by omega)
        have hl3 : out3.val.length = out.val.length := by rw [hout3v]; simp [hl1]
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := cur2) (y := 1#usize) (by scalar_tac))
        have hi4v' : i4.val = c2 + 1 := by simpa using hi4v
        obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out3 i4 dhcp.FILE_AT (by omega) (by omega)
        obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
        have hslen : s.val.length = 107 - c2 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨out2, ho2_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
        have ho2v : out2.val = out3.val.take (c2 + 1) ++ List.replicate (107 - c2) 0#u8 ++ out3.val.drop 108 := by
          have h1 := hback1 s1; rw [← ho2_eq, hs1v, hslen, hi4v'] at h1
          rw [h1, setSlice_eq_append _ _ (c2 + 1) (by rw [List.length_replicate]; omega), List.length_replicate]
          have : c2 + 1 + (107 - c2) = 108 := by omega
          rw [this]
        have hl2 : out2.val.length = out.val.length := by
          rw [ho2v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
        simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
        refine ⟨out2, by simp [hidx2, hout3, hi4, hmut1, hs1, ← ho2_eq],
          hl2, fun _ => ?_, ?_⟩
        · apply List.ext_getElem
          · simp [DhcpValues.slice_length _ _ _ (by omega)]; omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
            simp only [List.length_cons, List.length_replicate] at hj2
            cases j with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              have : out2.val[c2]'(by omega) = 255#u8 := by
                rw [← getElem!_pos out2.val c2 (by omega), ho2v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                  ← getElem!_pos out3.val c2 (by omega), hout3v,
                  getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              rw [this]; rfl
            | succ m =>
              simp only [List.getElem_cons_succ, List.getElem_replicate]
              have : out2.val[c2 + (m + 1)]'(by omega) = 0#u8 := by
                rw [← getElem!_pos out2.val (c2 + (m + 1)) (by omega), ho2v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
              rw [this]; rfl
        · intro j hj hcond
          rcases hcond with hlt | hge | hf
          · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
              List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
              ← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1.val j (by omega)]
          · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
            simp only [List.length_append, List.length_take, List.length_replicate,
              Nat.min_eq_left (by omega : c2 + 1 ≤ out3.val.length), List.getElem_drop]
            have heq : 108 + (j - (c2 + 1 + (107 - c2))) = j := by omega
            simp only [heq]
            rw [← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1.val j (by omega)]
          · cases hf
    obtain ⟨out2, hout2, hl2, hs2, hpres2⟩ := hstep_s
    rw [hout2, bind_ok]
    obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec (Usize.add_spec (x := cur0) (y := 1#usize) (by scalar_tac))
    have hlenv' : len.val = c0 + 1 := by simpa using hlenv
    rw [hlen, bind_ok]
    refine ⟨_, out2, rfl, hl2, by rw [hcosts0]; omega, by rw [hcosts0]; omega, by rw [hcosts0]; omega,
      by rw [hcosts0]; omega, ?_, ?_, ?_, ?_⟩
    · rw [hareas0]; simp only [List.flatMap_nil, List.nil_append]
      apply List.ext_getElem
      · simp [DhcpValues.slice_length _ _ _ (by omega)]; omega
      · intro j hj1 hj2
        simp only [List.length_singleton] at hj2
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop, Nat.add_zero]
        have : out2.val[c0]'(by omega) = 255#u8 := by
          rw [← getElem!_pos out2.val c0 (by omega), hpres2 c0 (by omega) (by omega),
            hpres1 c0 (by omega) (by omega), ho0v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [this]; rfl
    · intro hfu
      rw [hareas0, hcosts0]; simp only [Nat.add_zero, List.flatMap_nil, List.nil_append]
      have hsame : out2.val.slice c1 236 = out1.val.slice c1 236 := by
        apply slice_eq_of_getElem _ _ c1 236 (by omega) (by omega)
        intro j hj1 hj2
        rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
        exact hpres2 j (by omega) (by omega)
      rw [hsame]; exact hf1 hfu
    · intro hsu
      rw [hareas0, hcosts0]; simp only [Nat.add_zero, List.flatMap_nil, List.nil_append]
      exact hs2 hsu
    · intro j hj hcond
      have hne0 : j ≠ c0 := by rcases hcond with h | h | h | h | h | h | h <;> omega
      have h1 : out2.val[j]! = out1.val[j]! := by
        apply hpres2 j hj
        rcases hcond with h | h | h | h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h.2.2)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
      have h2 : out1.val[j]! = out0.val[j]! := by
        apply hpres1 j hj
        rcases hcond with h | h | h | h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h.2.2)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl (by omega))
      rw [h1, h2, ho0v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne hne0, ← getElem!_pos out.val j hj]
  | succ k ih =>
    intro out cursors i hk hi hlim hc0 hc1 hc2 hno_f hno_s
    intro c0 c1 c2 costs areas
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    set e := options.val[i.val]'hlt
    rw [dhcp.emit_allocated_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
    by_cases h52 : e.code = 52#u8
    · have hcosts_eq : costs = allocatedCosts options af as_ (i.val + 1) := by
        simp [costs, allocatedCosts_step options af as_ i.val hlt, e, h52]
      have hareas_eq : areas = allocatedAreas options values af as_ (i.val + 1) := by
        simp [areas, allocatedAreas_step options values af as_ i.val hlt, e, h52]
      simp only [h52, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi6, bind_ok]
      obtain ⟨r, out', hrec, hl', hpost⟩ := ih out cursors i6 (by omega) (by omega) hlim hc0 hc1 hc2
        (fun h j hj hge => hno_f h j hj (by omega)) (fun h j hj hge => hno_s h j hj (by omega))
      rw [hrec]
      refine ⟨r, out', rfl, hl', ?_⟩
      simpa [hi6v', ← hcosts_eq, ← hareas_eq] using hpost
    · have h52b : (e.code != 52#u8) = true := bne_iff_ne.mpr h52
      simp only [h52b, ↓reduceIte]
      have hi256 : i.val < 256 := by omega
      rw [array_idx af i (by simp; omega), bind_ok, lift, bind_ok,
        array_idx as_ i (by simp; omega), bind_ok, lift, bind_ok]
      set afi : U8 := af.val[i.val]'(by rw [af.property]; simp; omega)
      set asi : U8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
      set fi : Usize := UScalar.cast .Usize afi
      set si : Usize := UScalar.cast .Usize asi
      have hfiv : fi.val = afi.val := cast_val afi
      have hsiv : si.val = asi.val := cast_val asi
      have hfi_get : af.val.getD i.val 0#u8 = afi := getD_eq af.val i.val (by rw [af.property]; simp; omega)
      have hsi_get : as_.val.getD i.val 0#u8 = asi := getD_eq as_.val i.val (by rw [as_.property]; simp; omega)
      have hcosts_step : costs =
          (allocOptCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).1,
           allocFileCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).2.1,
           allocSnameCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).2.2) := by
        simp [costs, allocatedCosts_step options af as_ i.val hlt, e, h52b, hfi_get, hsi_get, hfiv, hsiv]
      have hareas_step : areas =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).1,
           allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).2.1,
           allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).2.2) := by
        simp [areas, allocatedAreas_step options values af as_ i.val hlt, e, h52b, hfi_get, hsi_get, hfiv, hsiv]
      obtain ⟨r1, cur1, out1, h1, hl1, hpost1⟩ :=
        emit_one_allocated_spec e values out fi si cursors limit (hbounds i.val hlt) (helen i.val hlt)
          (by have := u8_lt afi; omega) (by have := u8_lt asi; omega) hlim hc0 hc1 hc2
      rw [h1, bind_ok]
      cases r1 with
      | Err err =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨_, out1, rfl, hl1, fun hfit => hpost1 ⟨by rw [hcosts_step] at hfit; omega,
          by rw [hcosts_step] at hfit; omega, by rw [hcosts_step] at hfit; omega⟩⟩
      | Ok u =>
        cases u
        simp only [Library.result_branch_ok, bind_ok, hi6]
        obtain ⟨hfit0, hfit1, hfit2, hc1_0, hc1_1, hc1_2, hbo1, hbf1, hbs1, hpres1⟩ := hpost1
        set oc := allocOptCost e.len.val fi.val si.val
        set fc := allocFileCost e.len.val fi.val si.val
        set sc := allocSnameCost e.len.val fi.val si.val
        have hfc0_of_nof : Dhcp.usesFile (ovOf ov) = false → fc = 0 := by
          intro hnf
          have hlt2 := hno_f hnf i.val hlt (le_refl _) h52
          rw [hfi_get] at hlt2
          have : ¬ 2 ≤ fi.val := by omega
          simp [fc, allocFileCost, this]
        have hsc0_of_nos : Dhcp.usesSname (ovOf ov) = false → sc = 0 := by
          intro hns
          have hlt2 := hno_s hns i.val hlt (le_refl _) h52
          rw [hsi_get] at hlt2
          have : ¬ 2 ≤ si.val := by omega
          simp [sc, allocSnameCost, this]
        obtain ⟨r2, out2, hrec, hl2, hpost2⟩ := ih out1 cur1 i6 (by omega) (by omega)
          ⟨hlim.1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun h j hj hge => hno_f h j hj (by omega)) (fun h j hj hge => hno_s h j hj (by omega))
        rw [hrec]
        refine ⟨r2, out2, rfl, by omega, ?_⟩
        cases r2 with
        | Err err =>
          intro hfit
          apply hpost2
          rw [hcosts_step] at hfit
          simp only [hi6v', hc1_0, hc1_1, hc1_2]
          exact ⟨by omega, by omega, by omega⟩
        | Ok len =>
          simp only [hi6v', hc1_0, hc1_1, hc1_2] at hpost2
          obtain ⟨hr0, hr1, hr2, hlenv, hbo2, hbf2, hbs2, hpres2⟩ := hpost2
          rw [hcosts_step, hareas_step]
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · -- options slice
            have hsplit : out2.val.slice c0 len.val = out2.val.slice c0 (c0 + oc) ++ out2.val.slice (c0 + oc) len.val := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < oc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [DhcpValues.slice_length _ _ _ (by omega), List.slice, List.getElem_take, List.getElem_drop]
                  congr 1; omega
            have hsame : out2.val.slice c0 (c0 + oc) = out1.val.slice c0 (c0 + oc) := by
              apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))))
            rw [hsplit, List.map_append, hsame, hbo1, hbo2, List.flatMap_append, List.append_assoc]
          · -- file slice
            intro hfu
            have hsplit : out2.val.slice c1 236 = out2.val.slice c1 (c1 + fc) ++ out2.val.slice (c1 + fc) 236 := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < fc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [DhcpValues.slice_length _ _ _ (by omega), List.slice, List.getElem_take, List.getElem_drop]
                  congr 1; omega
            have hsame : out2.val.slice c1 (c1 + fc) = out1.val.slice c1 (c1 + fc) := by
              apply slice_eq_of_getElem _ _ c1 (c1 + fc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))
            rw [hsplit, List.map_append, hsame, hbf1, hbf2 hfu, List.flatMap_append, List.append_assoc]
            have : 235 - (c1 + fc + (allocatedCosts options af as_ (i.val + 1)).2.1) =
                235 - (c1 + (fc + (allocatedCosts options af as_ (i.val + 1)).2.1)) := by omega
            rw [this]
          · -- sname slice
            intro hsu
            have hsplit : out2.val.slice c2 108 = out2.val.slice c2 (c2 + sc) ++ out2.val.slice (c2 + sc) 108 := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < sc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [DhcpValues.slice_length _ _ _ (by omega), List.slice, List.getElem_take, List.getElem_drop]
                  congr 1; omega
            have hsame : out2.val.slice c2 (c2 + sc) = out1.val.slice c2 (c2 + sc) := by
              apply slice_eq_of_getElem _ _ c2 (c2 + sc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inl ⟨by omega, hj2⟩))
            rw [hsplit, List.map_append, hsame, hbs1, hbs2 hsu, List.flatMap_append, List.append_assoc]
            have : 107 - (c2 + sc + (allocatedCosts options af as_ (i.val + 1)).2.2) =
                107 - (c2 + (sc + (allocatedCosts options af as_ (i.val + 1)).2.2)) := by omega
            rw [this]
          · -- preservation outside
            intro j hj hcond
            have h1 : out2.val[j]! = out1.val[j]! := by
              apply hpres2 j (by omega)
              rcases hcond with h | h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            rw [h1]
            apply hpres1 j hj
            · rcases hcond with h | h | h | h | h | h | h <;> omega
            · rcases hcond with h | h | h | h | h | h | h
              · omega
              · omega
              · omega
              · omega
              · have := hfc0_of_nof h.2.2; omega
              · omega
              · omega
            · rcases hcond with h | h | h | h | h | h | h
              · omega
              · omega
              · have := hsc0_of_nos h.2.2; omega
              · omega
              · omega
              · omega
              · omega

theorem emit_allocated_spec (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (af as_ : Array U8 256#usize)
    (hopt_len : options.val.length ≤ 256)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (helen : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507)
    (hroom : (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 244 else 241) ≤ out.val.length)
    (hno_f : Dhcp.usesFile (ovOf fixed.overload) = false → ∀ j (hj : j < options.val.length),
      options.val[j].code ≠ 52#u8 → (af.val.getD j 0#u8).val < 2)
    (hno_s : Dhcp.usesSname (ovOf fixed.overload) = false → ∀ j (hj : j < options.val.length),
      options.val[j].code ≠ 52#u8 → (as_.val.getD j 0#u8).val < 2) :
    let lim := min out.val.length 65507
    let base := if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240
    let ovInst : List (UInt8 × Dhcp.Bytes) :=
      match ovOf fixed.overload with
      | none => [] | some .file => [(52, [1])] | some .sname => [(52, [2])] | some .both => [(52, [3])]
    let costs := allocatedCosts options af as_ 0
    let areas := allocatedAreas options values af as_ 0
    ∃ r out',
      dhcp.emit_allocated fixed options values af as_ out = ok (r, out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok len =>
        base + costs.1 ≤ lim - 1 ∧ costs.2.1 ≤ 127 ∧ costs.2.2 ≤ 63 ∧
        len.val = base + costs.1 + 1 ∧
        (out'.val.slice 240 len.val).map ofW =
          (ovInst ++ areas.1).flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
        (Dhcp.usesFile (ovOf fixed.overload) = true →
          (out'.val.slice 108 236).map ofW =
            areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (127 - costs.2.1) 0)) ∧
        (Dhcp.usesSname (ovOf fixed.overload) = true →
          (out'.val.slice 44 108).map ofW =
            areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (63 - costs.2.2) 0)) ∧
        (∀ j (_ : j < out.val.length),
          j < 44 ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf fixed.overload) = false) ∨
          (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf fixed.overload) = false) ∨
          (236 ≤ j ∧ j < 240) ∨ len.val ≤ j →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (base + costs.1 ≤ lim - 1 ∧ costs.2.1 ≤ 127 ∧ costs.2.2 ≤ 63) := by
  intro lim base ovInst costs areas
  unfold dhcp.emit_allocated
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  have hfi108 : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hsn44 : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
  set limit : Usize := if Slice.len out > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else Slice.len out
  have hlim_eval : (if Slice.len out > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out)) = ok limit := by
    by_cases h : Slice.len out > dhcp.MAX_MESSAGE <;> simp [limit, h]
  have hlimv : limit.val = lim := by
    by_cases h : Slice.len out > dhcp.MAX_MESSAGE
    · have h1 : 65507 < out.val.length := by
        have := (UScalar.lt_equiv _ _).mp h; rw [hmax65] at this; exact this
      simp [limit, h, hmax65, lim]; omega
    · have h1 : out.val.length ≤ 65507 := by
        have : ¬ dhcp.MAX_MESSAGE.val < out.val.length := fun hc => h ((UScalar.lt_equiv _ _).mpr hc); omega
      simp [limit, h, lim]; omega
  rw [hlim_eval, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok]
  cases hov : fixed.overload with
  | None =>
    have hb_false : (Dhcp.usesFile (ovOf dhcp.Overload.None) || Dhcp.usesSname (ovOf dhcp.Overload.None)) = false := rfl
    simp only [hb_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    set initCur : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
    have hc0 : (initCur.val[0]'(by rw [initCur.property]; simp)).val = 240 := hmin240
    have hc1 : (initCur.val[1]'(by rw [initCur.property]; simp)).val = 108 := hfi108
    have hc2 : (initCur.val[2]'(by rw [initCur.property]; simp)).val = 44 := hsn44
    have hbase : base = 240 := by simp [base, hov, ovOf, Dhcp.usesFile, Dhcp.usesSname]
    have hovI : ovInst = [] := by simp [ovInst, hov, ovOf]
    obtain ⟨r, out', hloop, hl', hpost⟩ :=
      emit_allocated_loop_spec options values af as_ limit .None hopt_len hbounds helen
        options.val.length out initCur 0#usize (by simp) (by simp)
        ⟨by omega, by omega⟩ ⟨by omega, by simp [hov, ovOf, Dhcp.usesFile, Dhcp.usesSname] at hroom; omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (fun _ j hj _ => hno_f (by simp [hov, ovOf, Dhcp.usesFile]) j hj)
        (fun _ j hj _ => hno_s (by simp [hov, ovOf, Dhcp.usesSname]) j hj)
    rw [hloop]
    refine ⟨r, out', rfl, hl', ?_⟩
    cases r with
    | Err _ =>
      intro hfit; apply hpost
      simp only [hc0, hc1, hc2, hlimv]; exact ⟨by omega, by omega, by omega⟩
    | Ok len =>
      simp only [hc0, hc1, hc2, hlimv] at hpost
      obtain ⟨h0, h1, h2, hlenv, hbo, hbf, hbs, hpres⟩ := hpost
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simpa [hovI] using hbo
      · intro h; simp [hov, ovOf, Dhcp.usesFile] at h
      · intro h; simp [hov, ovOf, Dhcp.usesSname] at h
      · intro j hj hcond
        apply hpres j hj
        rcases hcond with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  | File | Sname | Both =>
    all_goals
      have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
        rw [hov]; rfl
      have hbase : base = 243 := by simp [base, hb_true]
      have hroom244 : 244 ≤ out.val.length := by simpa [hb_true] using hroom
      simp only [hov] at hb_true hroom244 ⊢
      simp only [hb_true, ↓reduceIte, overload_octet_spec, bind_ok]
      set ovByte : U8 := match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8
      set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
      rw [array_idx initCur0 0#usize (by simp), bind_ok, lift, bind_ok]
      set ovSl := Array.to_slice (Array.make 1#usize [ovByte])
      have hovSl_len : ovSl.val.length = 1 := by simp [ovSl]
      obtain ⟨i3, out2, htlv, hi3v, hl2, hbytes2, hpres2⟩ :=
        write_tlv_spec out dhcp.MIN_MESSAGE 52#u8 ovSl (by rw [hovSl_len]; omega) (by rw [hmin240, hovSl_len]; omega)
      have hi3v' : i3.val = 243 := by omega
      obtain ⟨cur1, hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
      rw [htlv, bind_ok, hcur1, bind_ok]
      have hc1_0 : (cur1.val[0]'(by rw [cur1.property]; simp)).val = 243 := by
        rw [hcur1v, List.getElem_set_self]; exact hi3v'
      have hc1_1 : (cur1.val[1]'(by rw [cur1.property]; simp)).val = 108 := by
        rw [hcur1v, List.getElem_set_ne (by decide)]; exact hfi108
      have hc1_2 : (cur1.val[2]'(by rw [cur1.property]; simp)).val = 44 := by
        rw [hcur1v, List.getElem_set_ne (by decide)]; exact hsn44
      obtain ⟨r, out', hloop, hl', hpost⟩ :=
        emit_allocated_loop_spec options values af as_ limit _ hopt_len hbounds helen
          options.val.length out2 cur1 0#usize (by simp) (by simp)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun h j hj _ => hno_f (by simpa [hov] using h) j hj)
          (fun h j hj _ => hno_s (by simpa [hov] using h) j hj)
      rw [hloop]
      refine ⟨r, out', rfl, by omega, ?_⟩
      cases r with
      | Err _ =>
        intro hfit; apply hpost
        simp only [hc1_0, hc1_1, hc1_2, hlimv]; exact ⟨by omega, by omega, by omega⟩
      | Ok len =>
        simp only [hc1_0, hc1_1, hc1_2, hlimv] at hpost
        obtain ⟨h0, h1, h2, hlenv, hbo, hbf, hbs, hpres⟩ := hpost
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · have hsplit : out'.val.slice 240 len.val = out'.val.slice 240 243 ++ out'.val.slice 243 len.val := by
            apply List.ext_getElem
            · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
            · intro j hj1 hj2
              rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
              by_cases hj : j < 3
              · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                simp [List.slice]
              · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                simp only [DhcpValues.slice_length _ _ _ (by omega), List.slice, List.getElem_take, List.getElem_drop]
                congr 1; omega
          have hsame : out'.val.slice 240 243 = out2.val.slice 240 243 := by
            apply slice_eq_of_getElem _ _ 240 243 (by omega) (by omega)
            intro j hj1 hj2
            rw [← getElem!_pos out'.val j (by omega), ← getElem!_pos out2.val j (by omega)]
            exact hpres j (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))))
          have hslice2 : out2.val.slice 240 243 = out2.val.slice dhcp.MIN_MESSAGE.val i3.val := by
            congr 1 <;> omega
          rw [hsplit, List.map_append, hsame, hslice2, hbytes2, hbo, List.flatMap_append, List.append_assoc]
          congr 1
          simp [ovInst, ovSl, ovByte, hov, ovOf, wire]
        · intro hfu
          have := hbf hfu
          have heq : 235 - (108 + costs.2.1) = 127 - costs.2.1 := by omega
          simpa [heq] using this
        · intro hsu
          have := hbs hsu
          have heq : 107 - (44 + costs.2.2) = 63 - costs.2.2 := by omega
          simpa [heq] using this
        · intro j hj hcond
          have h1 : out'.val[j]! = out2.val[j]! := by
            apply hpres j (by omega)
            rcases hcond with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          rw [h1]
          apply hpres2 j hj
          rcases hcond with h | h | h | h | h <;> omega

/-! ## Soundness of `encode_message_padded` and `encode_message` -/

/-- Helper: zero-padding `[len .. min_len)` preserves `[0 .. len)` and extends the
options area's trailing zero-pad list cleanly. -/
private theorem pad_tail_spec (out : Slice U8) (len min_len : Usize)
    (hlen : 240 ≤ len.val) (hml : min_len.val ≤ out.val.length) :
    ∃ rlen out',
      (if min_len > len then do
          let (s, back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) out { start := len, «end» := min_len }
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok (core.result.Result.Ok min_len, back s1)
       else ok (core.result.Result.Ok len, out)) = ok (core.result.Result.Ok rlen, out') ∧
      rlen.val = max len.val min_len.val ∧
      out'.val.length = out.val.length ∧
      out'.val.take len.val = out.val.take len.val ∧
      (out'.val.slice 240 rlen.val).map ofW =
        (out.val.slice 240 len.val).map ofW ++ List.replicate (rlen.val - len.val) 0 := by
  by_cases hgt : min_len > len
  · have hlt : len.val < min_len.val := hgt
    obtain ⟨s, back, hmut, hsv, hback⟩ := DhcpValues.range_index_mut out len min_len (by omega) hml
    obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
    have hslen : s.val.length = min_len.val - len.val := by
      rw [hsv, DhcpValues.slice_length _ _ _ hml]
    set out' := back s1
    have ho'v : out'.val = out.val.take len.val ++ List.replicate (min_len.val - len.val) 0#u8 ++ out.val.drop min_len.val := by
      have h1 := hback s1; rw [hs1v, hslen] at h1
      rw [h1, setSlice_eq_append _ _ len.val (by simp; omega)]
      have : len.val + (min_len.val - len.val) = min_len.val := by omega
      simp [this]
    have hl' : out'.val.length = out.val.length := by rw [ho'v]; simp; omega
    refine ⟨min_len, out', by simp [hgt, hmut, hs1, out'], by omega, hl', ?_, ?_⟩
    · rw [ho'v, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
      simp
    · have hsplit : out'.val.slice 240 min_len.val =
          out'.val.slice 240 len.val ++ out'.val.slice len.val min_len.val := by
        apply List.ext_getElem
        · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
            DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
        · intro j hj1 hj2
          rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
          by_cases hj : j < len.val - 240
          · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
            simp [List.slice]
          · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
            simp only [DhcpValues.slice_length _ _ _ (by omega), List.slice, List.getElem_take, List.getElem_drop]
            congr 1; omega
      have hpre : out'.val.slice 240 len.val = out.val.slice 240 len.val := by
        rw [ho'v]; exact slice_append_left _ _ len.val 240 len.val (by simp; omega) (le_refl _)
      have hmid : out'.val.slice len.val min_len.val = List.replicate (min_len.val - len.val) 0#u8 := by
        rw [ho'v]
        have hm := slice_append_mid (out.val.take len.val) (List.replicate (min_len.val - len.val) 0#u8) (out.val.drop min_len.val)
        simpa [Nat.min_eq_left (by omega : len.val ≤ out.val.length),
          (by omega : len.val + (min_len.val - len.val) = min_len.val)] using hm
      rw [hsplit, List.map_append, hpre, hmid, List.map_replicate]; rfl
  · have hle : min_len.val ≤ len.val := by
      have : ¬ len.val < min_len.val := hgt; omega
    refine ⟨len, out, by simp [hgt], by omega, rfl, rfl, by simp [Nat.sub_self]⟩

/-- Helper: preserving `HeaderWritten` across modifications that only touch indices `≥ 240`
or overloaded `file`/`sname` regions. -/
private theorem headerWritten_of_preserved (fixed : dhcp.Fixed) (sname file : Slice U8)
    (l1 l2 : List U8) (hh : HeaderWritten fixed sname file l1) (hlen : l2.length = l1.length)
    (hpres : ∀ j (hj : j < l1.length),
      j < 44 ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf fixed.overload) = false) ∨
      (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf fixed.overload) = false) ∨
      (236 ≤ j ∧ j < 240) → l2[j]'(by omega) = l1[j]'hj) :
    HeaderWritten fixed sname file l2 := by
  have hl1 := hh.len
  have hlt44 : ∀ j (hj : j < 44), l2[j]'(by omega) = l1[j]'(by omega) :=
    fun j hj => hpres j (by omega) (Or.inl hj)
  have hw16_eq : ∀ pos, pos + 2 ≤ 44 → w16 l2 pos = w16 l1 pos := by
    intro pos hp; unfold w16
    rw [getD_eq l2 pos (by omega), getD_eq l2 (pos + 1) (by omega),
      getD_eq l1 pos (by omega), getD_eq l1 (pos + 1) (by omega),
      hlt44 pos (by omega), hlt44 (pos + 1) (by omega)]
  have hw32_eq : ∀ pos, pos + 4 ≤ 44 → w32 l2 pos = w32 l1 pos := by
    intro pos hp; unfold w32
    rw [hw16_eq pos (by omega), hw16_eq (pos + 2) (by omega)]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_eq l2 0 (by omega), hlt44 0 (by omega), ← getD_eq l1 0 (by omega)]; exact hh.hdr.op
    · rw [getD_eq l2 1 (by omega), hlt44 1 (by omega), ← getD_eq l1 1 (by omega)]; exact hh.hdr.htype
    · rw [getD_eq l2 2 (by omega), hlt44 2 (by omega), ← getD_eq l1 2 (by omega)]; exact hh.hdr.hlen
    · rw [getD_eq l2 3 (by omega), hlt44 3 (by omega), ← getD_eq l1 3 (by omega)]; exact hh.hdr.hops
    · rw [hw32_eq 4 (by omega)]; exact hh.hdr.xid
    · rw [hw16_eq 8 (by omega)]; exact hh.hdr.secs
    · rw [hw16_eq 10 (by omega)]; exact hh.hdr.flags
    · rw [hw32_eq 12 (by omega)]; exact hh.hdr.ciaddr
    · rw [hw32_eq 16 (by omega)]; exact hh.hdr.yiaddr
    · rw [hw32_eq 20 (by omega)]; exact hh.hdr.siaddr
    · rw [hw32_eq 24 (by omega)]; exact hh.hdr.giaddr
  · rw [← hh.chaddr]
    exact slice_eq_of_getElem l2 l1 28 44 (by omega) (by omega) (fun j _ hj2 => hlt44 j hj2)
  · intro hov
    have hsf : Dhcp.usesSname (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [← hh.sname_text hov]
    exact slice_eq_of_getElem l2 l1 44 108 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inl ⟨hj1, hj2, hsf⟩)))
  · intro hov
    have hff : Dhcp.usesFile (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [← hh.file_text hov]
    exact slice_eq_of_getElem l2 l1 108 236 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inr (Or.inl ⟨hj1, hj2, hff⟩))))
  · rw [← hh.cookie]
    exact slice_eq_of_getElem l2 l1 236 240 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inr (Or.inr ⟨hj1, hj2⟩))))

/-- No conforming encoding of a message can hold an option of length `> 255` in at most
one TLV instance (since every TLV length octet is `≤ 255`). -/
theorem scan_inst_len_le_255 (b : Dhcp.Bytes) :
    ∀ p ∈ (Dhcp.scan b).insts, p.2.length ≤ 255 := by
  induction b using Dhcp.scan.induct with
  | case1 => simp [scan_nil]
  | case2 rest ih => rw [scan_pad]; exact ih
  | case3 rest => rw [scan_end]; simp
  | case4 c h0 h255 => rw [scan_cut c h0 h255]; simp
  | case5 c l rest h0 h255 ih =>
    rw [scan_option c l rest h0 h255]
    split
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [List.length_take]
        have := l.toNat_lt; omega
      · exact ih p hp
    · simp

theorem decode_instances_and_opts (b : Dhcp.Bytes) (rd : Dhcp.Reading)
    (hdec : Dhcp.decode b = .ok rd) :
    (∀ p ∈ rd.instances, p.2.length ≤ 255) ∧ rd.msg.opts = Dhcp.collect rd.instances := by
  unfold Dhcp.decode at hdec
  by_cases h1 : b.length < Dhcp.optionsOffset + 4
  · simp [h1] at hdec; cases hdec
  by_cases h2 : 65507 < b.length
  · simp [h1, h2] at hdec; cases hdec
  simp only [h1, h2, ↓reduceIte] at hdec
  have hop : (Dhcp.byteAt b 0).toNat = 1 ∨ (Dhcp.byteAt b 0).toNat = 2 := by
    by_contra h; push Not at h
    split at hdec
    · rename_i he; exact h.1 he
    · rename_i he; exact h.2 he
    · cases hdec
  by_cases hh : 16 < (Dhcp.byteAt b 2).toNat
  · rcases hop with hop | hop <;> (simp [hop, hh] at hdec; cases hdec)
  by_cases hc : Dhcp.slice b Dhcp.optionsOffset 4 = Dhcp.cookie
  swap
  · rcases hop with hop | hop <;> (simp [hop, hh, hc] at hdec; cases hdec)
  have hf : FixedOk b := ⟨h1, h2, hop, hh, hc⟩
  by_cases hst : (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).stop = .overrun
  · rw [decode_optionsOverrun b hf hst] at hdec; cases hdec
  cases hov : Dhcp.overloadOf (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).insts with
  | error e => rw [decode_badOverload b hf hst ⟨e, hov⟩] at hdec; cases hdec
  | ok ov =>
    have hoo : OptionsOk b ov := ⟨hst, hov⟩
    have hf_ok : Dhcp.usesFile ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop ≠ .overrun := by
      intro hu hfo
      have he : Dhcp.scanOverloaded .file .fileOverrun (Dhcp.slice b Dhcp.fileOffset 128) = .error .fileOverrun := by
        simp [Dhcp.scanOverloaded, hfo]
      rw [decode_fileOverrun b hf ov hoo _ hu he] at hdec; cases hdec
    obtain ⟨fs, hfs⟩ := fileIs_of b ov hf_ok
    have hs_ok : Dhcp.usesSname ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop ≠ .overrun := by
      intro hu hso
      have he : Dhcp.scanOverloaded .sname .snameOverrun (Dhcp.slice b Dhcp.snameOffset 64) = .error .snameOverrun := by
        simp [Dhcp.scanOverloaded, hso]
      rw [decode_snameOverrun b hf ov hoo fs hfs _ hu he] at hdec; cases hdec
    obtain ⟨ss, hss⟩ := snameIs_of b ov hs_ok
    have ha : AreasOk b ov fs ss := ⟨hoo, hfs, hss⟩
    cases h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) with
    | true => rw [decode_outside b hf ov fs ss ha h52] at hdec; cases hdec
    | false =>
      cases h53 : Dhcp.collect (instsOf b fs ss) 53 with
      | none => rw [decode_noType b hf ov fs ss ha h52 h53] at hdec; cases hdec
      | some v =>
        by_cases hmt : ∃ t, Dhcp.Kind.messageType.decode v = some (.messageType t)
        · obtain ⟨t, ht⟩ := hmt
          have hfs_insts : ∀ p ∈ fs.insts, p.2.length ≤ 255 := by
            unfold FileIs at hfs
            split at hfs
            · unfold Dhcp.scanOverloaded at hfs
              cases hstf : (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop with
              | overrun => simp [hstf] at hfs
              | unterminated =>
                simp only [hstf, pure, Except.pure, Except.ok.injEq] at hfs; subst hfs
                exact scan_inst_len_le_255 _
              | ended rest =>
                simp only [hstf, pure, Except.pure, Except.ok.injEq] at hfs; subst hfs
                exact scan_inst_len_le_255 _
            · rw [hfs]; simp
          have hss_insts : ∀ p ∈ ss.insts, p.2.length ≤ 255 := by
            unfold SnameIs at hss
            split at hss
            · unfold Dhcp.scanOverloaded at hss
              cases hsts : (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop with
              | overrun => simp [hsts] at hss
              | unterminated =>
                simp only [hsts, pure, Except.pure, Except.ok.injEq] at hss; subst hss
                exact scan_inst_len_le_255 _
              | ended rest =>
                simp only [hsts, pure, Except.pure, Except.ok.injEq] at hss; subst hss
                exact scan_inst_len_le_255 _
            · rw [hss]; simp
          -- Directly identify rd from decode
          have hrd_eq : rd.instances = instsOf b fs ss ∧ rd.msg.opts = Dhcp.collect (instsOf b fs ss) := by
            unfold FileIs at hfs; unfold SnameIs at hss; unfold instsOf at h53 ⊢
            by_cases hfu : Dhcp.usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
            by_cases hsu : Dhcp.usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
            (try rw [hfs] at h52 h53 ⊢) <;> (try rw [hss] at h52 h53 ⊢) <;>
            rcases hf.op with hop | hop <;>
              simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] at hdec <;>
              rcases hst' : (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).stop with rest | _ | _ <;>
              simp only [hst'] at hst hdec <;> first | exact absurd rfl hst |
                (simp only [hov, hfu, hsu, ↓reduceIte, pure_bind, ok_bind, hfs, hss, h52,
                   Bool.false_eq_true, h53, ht, pure, Except.pure, Except.ok.injEq] at hdec;
                 subst hdec; exact ⟨rfl, rfl⟩)
          refine ⟨?_, by rw [hrd_eq.1, hrd_eq.2]⟩
          rw [hrd_eq.1]; unfold instsOf
          intro p hp
          rcases List.mem_append.mp hp with hp' | hps
          · rcases List.mem_append.mp hp' with hpo | hpf
            · exact scan_inst_len_le_255 _ p hpo
            · exact hfs_insts p hpf
          · exact hss_insts p hps
        · push Not at hmt
          rw [decode_badType b hf ov fs ss ha h52 v h53 hmt] at hdec; cases hdec

theorem not_whole_of_len_gt_255 (b' : Dhcp.Bytes) (rd' : Dhcp.Reading) (c : UInt8) (v : Dhcp.Bytes)
    (hdec : Dhcp.decode b' = .ok rd') (hopt : rd'.msg.opts c = some v) (hgt : 255 < v.length) :
    ¬ (rd'.instances.filter (fun p => p.1 == c)).length ≤ 1 := by
  obtain ⟨hall, hopts⟩ := decode_instances_and_opts b' rd' hdec
  rw [hopts, collect_eq] at hopt
  intro hle
  cases hf : rd'.instances.filter (fun p => p.1 == c) with
  | nil => simp [hf, joinAll] at hopt
  | cons p rest =>
    cases rest with
    | cons _ _ => rw [hf] at hle; simp at hle
    | nil =>
      simp only [hf, List.map_cons, List.map_nil, joinAll, joinO_none_right, Option.some.injEq] at hopt
      have hp_mem : p ∈ rd'.instances := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
      have hplen := hall p hp_mem
      rw [hopt] at hplen; omega

theorem direct_path_whole_and_should
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (b : Dhcp.Bytes) (rd : Dhcp.Reading) (limit : Nat) (peerSplits : Bool)
    (hdec : Dhcp.decode b = .ok rd)
    (hmsg : rd.msg = targetMessage fixed sname file options values)
    (hinsts : rd.instances = directInsts options.val values)
    (hnodup : (options.val.map (·.code)).Nodup)
    (hpads : Dhcp.PadsAfterEnd b) :
    (∀ c : UInt8, (∀ v, rd.msg.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
    Dhcp.SplitsOnlyForced (Dhcp.EncodeOk limit rd.msg) peerSplits b ∧
    (Dhcp.TextNulFree rd.msg → Dhcp.EncodingShould peerSplits limit b) := by
  have hfilt_len : ∀ c : UInt8,
      (rd.instances.filter (fun p => p.1 == c)).length =
        match options.val.find? (fun e => ofW e.code == c) with
        | none => 0
        | some e => (chunksInsts (ofW e.code) (entryBytes e values)).length := by
    intro c
    rw [hinsts]
    generalize options.val = es at hnodup ⊢
    induction es with
    | nil => simp [directInsts]
    | cons e rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [directInsts, List.flatMap_cons, List.filter_append, List.length_append]
      by_cases h : ofW e.code = c
      · have hfilt_e : (chunksInsts (ofW e.code) (entryBytes e values)).filter (fun p => p.1 == c) =
            chunksInsts (ofW e.code) (entryBytes e values) := by
          apply List.filter_eq_self.mpr
          intro p hp; simp [(chunksInsts_codes _ _ p hp).1, h]
        have hfind_none : rest.find? (fun x => ofW x.code == c) = none := by
          rw [List.find?_eq_none]
          intro x hx; rw [beq_eq_false_iff_ne]
          intro heq
          have hceq : x.code = e.code := (ofW_eq _ _).mp (heq.trans h.symm)
          exact hnodup.1 (List.mem_map.mpr ⟨x, hx, hceq⟩)
        have hih := ih hnodup.2
        rw [hfind_none] at hih
        simp [h, hfilt_e, hih]
      · have hfilt_e : (chunksInsts (ofW e.code) (entryBytes e values)).filter (fun p => p.1 == c) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp; rw [beq_eq_false_iff_ne, (chunksInsts_codes _ _ p hp).1]; exact h
        have hbeq : (ofW e.code == c) = false := beq_eq_false_iff_ne.mpr h
        simp [hfilt_e, hbeq, ih hnodup.2]
  have hgt_of_split : ∀ c, 1 < (rd.instances.filter (fun p => p.1 == c)).length →
      ∃ v, rd.msg.opts c = some v ∧ 255 < v.length := by
    intro c hgt
    rw [hfilt_len c] at hgt
    cases hf : options.val.find? (fun e => ofW e.code == c) with
    | none => rw [hf] at hgt; simp at hgt
    | some e =>
      rw [hf] at hgt
      refine ⟨entryBytes e values, by rw [hmsg]; simp [targetMessage, hf], ?_⟩
      by_contra hle; push Not at hle
      rw [chunksInsts_short _ _ hle] at hgt; simp at hgt
  refine ⟨?_, ?_, ?_⟩
  · -- Whole for every option with len ≤ 255
    intro c hle rd' hdec'
    rw [hdec, Except.ok.injEq] at hdec'; subst hdec'
    rw [hfilt_len c]
    cases hf : options.val.find? (fun e => ofW e.code == c) with
    | none => simp
    | some e =>
      have hv : rd.msg.opts c = some (entryBytes e values) := by rw [hmsg]; simp [targetMessage, hf]
      have hlen := hle _ hv
      rw [chunksInsts_short _ _ hlen]; simp
  · -- SplitsOnlyForced
    intro _ c hnotwhole ⟨b', ⟨⟨rd', hdec', hmsg', -⟩, -⟩, hwb', -⟩
    have hgt : 1 < (rd.instances.filter (fun p => p.1 == c)).length := by
      by_contra hle; push Not at hle
      apply hnotwhole; intro rd1 hdec1
      rw [hdec, Except.ok.injEq] at hdec1; subst hdec1; exact hle
    obtain ⟨v, hv, hv255⟩ := hgt_of_split c hgt
    exact not_whole_of_len_gt_255 b' rd' c v hdec' (hmsg' ▸ hv) hv255 (hwb' rd' hdec')
  · -- EncodingShould
    intro hnul
    refine ⟨hpads, fun rd1 hdec1 => ?_⟩
    rw [hdec, Except.ok.injEq] at hdec1; subst hdec1
    refine ⟨hnul, fun c hgt _ ⟨b', rd', -, hdec', hmsg', -, hle'⟩ => ?_⟩
    obtain ⟨v, hv, hv255⟩ := hgt_of_split c hgt
    exact not_whole_of_len_gt_255 b' rd' c v hdec' (hmsg' ▸ hv) hv255 hle'

/-- Helper: `pack_overload` only sets `alloc_f` to non-zero when `f_cap ≥ 2`, and `alloc_s` to
non-zero when `s_cap ≥ 2`. We prove this purely structurally on `pack_overload` / `try_pack_with_skip`
so soundness of `encode_message_padded` does not need DP optimality! -/
private theorem relax_preserves_cap (table : Array U8 32768#usize) (idx : Usize) (val : U8)
    (h : idx.val < 32768) :
    ∃ t', dhcp.relax table idx val = ok t' := by
  unfold dhcp.relax
  rw [array_idx table idx (by simp; omega), bind_ok]
  split
  · obtain ⟨t', ht', -⟩ := array_update_ok table idx val (by simp; omega)
    exact ⟨t', ht'⟩
  · exact ⟨table, rfl⟩

private theorem greedy_fill_zero_cap (options : Slice dhcp.OptionEntry) :
    ∀ k (rem_f rem_s : Usize) (af as_ af' as_' : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      dhcp.greedy_fill_loop options rem_f rem_s af as_ i = ok (af', as_') →
      (rem_f.val < 2 → af' = af) ∧ (rem_s.val < 2 → as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s af as_ af' as_' i hk hi h
    rw [dhcp.greedy_fill_loop] at h
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro rem_f rem_s af as_ af' as_' i hk hi h
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.greedy_fill_loop] at h
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at h
    obtain ⟨⟨rem_f1, rem_s1, af1, as1⟩, hst, h⟩ := bind_eq_ok h
    have hstep : (rem_f.val < 2 → rem_f1 = rem_f ∧ af1 = af) ∧
        (rem_s.val < 2 → rem_s1 = rem_s ∧ as1 = as_) := by
      by_cases h52 : options.val[i.val].code != 52#u8
      · simp only [h52, ↓reduceIte] at hst
        obtain ⟨i2, -, hst⟩ := bind_eq_ok hst
        simp only [lift, bind_ok] at hst
        obtain ⟨i3, -, hst⟩ := bind_eq_ok hst
        simp only [lift, bind_ok] at hst
        set af_u : Usize := UScalar.cast .Usize i2
        set as_u : Usize := UScalar.cast .Usize i3
        obtain ⟨i4, hi4, _⟩ := area_cap_spec af_u
        obtain ⟨i5, hi5, _⟩ := area_cap_spec as_u
        rw [hi4, bind_ok, hi5, bind_ok] at hst
        obtain ⟨used, -, hst⟩ := bind_eq_ok hst
        simp only [lift, bind_ok] at hst
        obtain ⟨⟨rem_f2, af2, rem_l1, moved_empty⟩, hfs, hst⟩ := bind_eq_ok hst
        obtain ⟨⟨rem_s2, as2⟩, hss, hst⟩ := bind_eq_ok hst
        rw [Result.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
        constructor
        · intro hlt2
          have hfalse : (((af_u = 0#usize) && (rem_f >= 2#usize)) && _) = false := by
            have hge : (rem_f >= 2#usize) = false := decide_eq_false (by change ¬ (2 ≤ rem_f.val); omega)
            simp [hge]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hfs
          exact ⟨hfs.1.symm, hfs.2.1.symm⟩
        · intro hlt2
          have hfalse : (((as_u = 0#usize) && (rem_s >= 2#usize)) && _) = false := by
            have hge : (rem_s >= 2#usize) = false := decide_eq_false (by change ¬ (2 ≤ rem_s.val); omega)
            simp [hge]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hss
          exact ⟨hss.1.symm, hss.2.symm⟩
      · simp only [h52, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok] at h
    have hrec := ih rem_f1 rem_s1 af1 as1 af' as_' i2 (by omega) (by omega) h
    exact ⟨fun hlt2 => by obtain ⟨rfl, rfl⟩ := hstep.1 hlt2; exact hrec.1 hlt2,
      fun hlt2 => by obtain ⟨rfl, rfl⟩ := hstep.2 hlt2; exact hrec.2 hlt2⟩

private theorem expand_long_zero_cap (options : Slice dhcp.OptionEntry) :
    ∀ k (rem_f rem_s rem_f' rem_s' : Usize) (af as_ af' as_' : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      dhcp.expand_long_loop options rem_f rem_s af as_ i = ok (rem_f', rem_s', af', as_') →
      (rem_f.val = 0 → rem_f'.val = 0 ∧ af' = af) ∧ (rem_s.val = 0 → rem_s'.val = 0 ∧ as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s rem_f' rem_s' af as_ af' as_' i hk hi h
    rw [dhcp.expand_long_loop] at h
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun hz => ⟨hz, rfl⟩, fun hz => ⟨hz, rfl⟩⟩
  | succ k ih =>
    intro rem_f rem_s rem_f' rem_s' af as_ af' as_' i hk hi h
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.expand_long_loop] at h
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at h
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    by_cases hgt : options.val[i.val].len > 255#usize
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨v1, -, h⟩ := bind_eq_ok h
      by_cases hrf : (rem_f > 0#usize) && (v1 >= 2#u8)
      · have hpos_f : 0 < rem_f.val := by
          have := (Bool.and_eq_true _ _).mp hrf; exact decide_eq_true_eq.mp this.1
        simp only [hrf, ↓reduceIte, lift, bind_ok] at h
        obtain ⟨v4, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, back⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨v5, -, h⟩ := bind_eq_ok h
        by_cases hrs : (rem_s > 0#usize) && (v5 >= 2#u8)
        · have hpos_s : 0 < rem_s.val := by
            have := (Bool.and_eq_true _ _).mp hrs; exact decide_eq_true_eq.mp this.1
          exact ⟨fun hz => by omega, fun hz => by omega⟩
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h
          have hrec := ih 0#usize rem_s rem_f' rem_s' (back v4) as_ af' as_' i2 (by omega) (by omega) h
          exact ⟨fun hz => by omega, hrec.2⟩
      · simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v3, -, h⟩ := bind_eq_ok h
        by_cases hrs : (rem_s > 0#usize) && (v3 >= 2#u8)
        · have hpos_s : 0 < rem_s.val := by
            have := (Bool.and_eq_true _ _).mp hrs; exact decide_eq_true_eq.mp this.1
          simp only [hrs, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨v5, -, h⟩ := bind_eq_ok h
          obtain ⟨a', -, h⟩ := bind_eq_ok h
          rw [hi2, bind_ok] at h
          have hrec := ih rem_f 0#usize rem_f' rem_s' af a' af' as_' i2 (by omega) (by omega) h
          exact ⟨hrec.1, fun hz => by omega⟩
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h
          exact ih rem_f rem_s rem_f' rem_s' af as_ af' as_' i2 (by omega) (by omega) h
    · simp only [hgt, ↓reduceIte, hi2, bind_ok] at h
      exact ih rem_f rem_s rem_f' rem_s' af as_ af' as_' i2 (by omega) (by omega) h

private theorem find_prev_zero_cap (dp : Array U8 32768#usize) (win : dhcp.DpWin) (len : Usize)
    (in_file : Bool) (prev : dhcp.DpWin)
    (h : dhcp.find_prev dp win len in_file = ok (some prev)) :
    (in_file = true → 2 ≤ win.f.val ∧ prev.f.val ≤ win.f.val ∧ prev.s = win.s) ∧
    (in_file = false → 2 ≤ win.s.val ∧ prev.s.val ≤ win.s.val ∧ prev.f = win.f) := by
  unfold dhcp.find_prev at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have hw_ge2 : 2 ≤ w.val := by have := usize_add_of_ok hw; simp at this; omega
  by_cases hlt : UScalar.cast .Usize win.g < w
  · simp only [hlt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  simp only [hlt, ↓reduceIte] at h
  set exp : Usize := if len > 255#usize then 1#usize else 0#usize
  have hexp : (if len > 255#usize then ok 1#usize else ok 0#usize) = ok exp := by
    by_cases h1 : len > 255#usize <;> simp [exp, h1]
  rw [hexp, bind_ok, lift, bind_ok] at h
  obtain ⟨ng, -, h⟩ := bind_eq_ok h
  cases in_file with
  | true =>
    simp only [↓reduceIte] at h
    by_cases hf : win.f < w
    · simp only [hf, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    have hf_ge : w.val ≤ win.f.val := by
      have : ¬ win.f.val < w.val := hf; omega
    simp only [hf, ↓reduceIte] at h
    have hloop : ∀ k ef0, 2 - ef0.val = k → ef0.val ≤ 2 →
        dhcp.find_prev_loop0 dp win.ef win.es win.f win.s w exp ng ef0 = ok (some prev) →
        prev.f.val ≤ win.f.val ∧ prev.s = win.s := by
      intro k; induction k with
      | zero =>
        intro ef0 hk hle hl; rw [dhcp.find_prev_loop0] at hl
        have hnot : ¬ (ef0 < 2#usize) := by change ¬ (ef0.val < 2); omega
        simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
      | succ k ih =>
        intro ef0 hk hle hl; rw [dhcp.find_prev_loop0] at hl
        have hlt' : ef0 < 2#usize := by change ef0.val < 2; omega
        simp only [hlt', ↓reduceIte, lift, bind_ok] at hl
        by_cases he : (ef0 ||| exp) = win.ef
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := win.f) (y := w) (by change w.val ≤ win.f.val; omega))
          have hi5v' : i5.val = win.f.val - w.val := by have h1 := hi5v.1; change i5.val = win.f.val - w.val at h1; exact h1
          rw [hi5, bind_ok] at hl
          obtain ⟨idx, -, hl⟩ := bind_eq_ok hl
          obtain ⟨pg, -, hl⟩ := bind_eq_ok hl
          by_cases hok : (pg != 255#u8) && (pg >= ng)
          · simp only [hok, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
            subst hl; exact ⟨by omega, rfl⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨ef1, hef1, hef1v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
            have hef1v' : ef1.val = ef0.val + 1 := by simpa using hef1v
            rw [hef1, bind_ok] at hl; exact ih ef1 (by omega) (by omega) hl
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨ef1, hef1, hef1v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
          have hef1v' : ef1.val = ef0.val + 1 := by simpa using hef1v
          rw [hef1, bind_ok] at hl; exact ih ef1 (by omega) (by omega) hl
    have ⟨h1, h2⟩ := hloop 2 0#usize (by simp) (by simp) h
    exact ⟨fun _ => ⟨by omega, h1, h2⟩, fun hf => by cases hf⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hs : win.s < w
    · simp only [hs, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    have hs_ge : w.val ≤ win.s.val := by
      have : ¬ win.s.val < w.val := hs; omega
    simp only [hs, ↓reduceIte] at h
    have hloop : ∀ k es0, 2 - es0.val = k → es0.val ≤ 2 →
        dhcp.find_prev_loop1 dp win.ef win.es win.f win.s w exp ng es0 = ok (some prev) →
        prev.s.val ≤ win.s.val ∧ prev.f = win.f := by
      intro k; induction k with
      | zero =>
        intro es0 hk hle hl; rw [dhcp.find_prev_loop1] at hl
        have hnot : ¬ (es0 < 2#usize) := by change ¬ (es0.val < 2); omega
        simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
      | succ k ih =>
        intro es0 hk hle hl; rw [dhcp.find_prev_loop1] at hl
        have hlt' : es0 < 2#usize := by change es0.val < 2; omega
        simp only [hlt', ↓reduceIte, lift, bind_ok] at hl
        by_cases he : (es0 ||| exp) = win.es
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := win.s) (y := w) (by change w.val ≤ win.s.val; omega))
          have hi5v' : i5.val = win.s.val - w.val := by have h1 := hi5v.1; change i5.val = win.s.val - w.val at h1; exact h1
          rw [hi5, bind_ok] at hl
          obtain ⟨idx, -, hl⟩ := bind_eq_ok hl
          obtain ⟨pg, -, hl⟩ := bind_eq_ok hl
          by_cases hok : (pg != 255#u8) && (pg >= ng)
          · simp only [hok, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
            subst hl; exact ⟨by omega, rfl⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨es1, hes1, hes1v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
            have hes1v' : es1.val = es0.val + 1 := by simpa using hes1v
            rw [hes1, bind_ok] at hl; exact ih es1 (by omega) (by omega) hl
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨es1, hes1, hes1v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
          have hes1v' : es1.val = es0.val + 1 := by simpa using hes1v
          rw [hes1, bind_ok] at hl; exact ih es1 (by omega) (by omega) hl
    have ⟨h1, h2⟩ := hloop 2 0#usize (by simp) (by simp) h
    exact ⟨fun hf => by cases hf, fun _ => ⟨by omega, h1, h2⟩⟩

private theorem try_pack_loop_zero_cap (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Usize) :
    ∀ k (af as_ af' as_' : Array U8 256#usize) (dp next : Array U8 32768#usize) (cur : dhcp.DpWin) (i : Usize),
      i.val = k →
      dhcp.try_pack_with_skip_loop options skip f_cap s_cap af as_ dp next cur i = ok (af', as_') →
      (cur.f.val = 0 → af' = af) ∧ (cur.s.val = 0 → as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro af as_ af' as_' dp next cur i hk h
    rw [dhcp.try_pack_with_skip_loop] at h
    have hnot : ¬ (i > 0#usize) := by change ¬ (0 < i.val); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro af as_ af' as_' dp next cur i hk h
    rw [dhcp.try_pack_with_skip_loop] at h
    have hgt : i > 0#usize := by change 0 < i.val; omega
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    have hi1v' : i1.val = k := by have h1 := hi1v.1; change i1.val = i.val - 1 at h1; omega
    rw [hi1, bind_ok] at h
    obtain ⟨oe, -, h⟩ := bind_eq_ok h
    by_cases hsk : (i1 = skip) || (oe.code = 52#u8)
    · simp only [hsk, ↓reduceIte] at h
      exact ih af as_ af' as_' dp next cur i1 hi1v' h
    simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨dp1, next1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨stay, -, h⟩ := bind_eq_ok h
    by_cases hkeep : (stay != 255#u8) && (stay >= cur.g)
    · simp only [hkeep, ↓reduceIte] at h
      exact ih af as_ af' as_' dp1 next1 cur i1 hi1v' h
    simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨w, -, h⟩ := bind_eq_ok h
    obtain ⟨of_, hpf, h⟩ := bind_eq_ok h
    cases of_ with
    | some prev =>
      have hfp := (find_prev_zero_cap dp1 cur oe.len true prev hpf).1 rfl
      simp only [lift, bind_ok] at h
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      have hrec := ih a as_ af' as_' dp1 next1 prev i1 hi1v' h
      exact ⟨fun hf0 => by omega, fun hs0 => hrec.2 (by rw [hfp.2.2]; exact hs0)⟩
    | none =>
      obtain ⟨os_, hps, h⟩ := bind_eq_ok h
      cases os_ with
      | none => exact ih af as_ af' as_' dp1 next1 cur i1 hi1v' h
      | some prev =>
        have hsp := (find_prev_zero_cap dp1 cur oe.len false prev hps).2 rfl
        simp only [lift, bind_ok] at h
        obtain ⟨a, -, h⟩ := bind_eq_ok h
        have hrec := ih af a af' as_' dp1 next1 prev i1 hi1v' h
        exact ⟨fun hf0 => hrec.1 (by rw [hsp.2.2]; exact hf0), fun hs0 => by omega⟩

private theorem find_win_bounds (dp : Array U8 32768#usize) (f_cap s_cap need : Usize)
    (split_len : Option Usize) (win : dhcp.DpWin)
    (h : dhcp.find_win dp f_cap s_cap need split_len = ok (some win)) :
    win.f.val ≤ f_cap.val ∧ win.s.val ≤ s_cap.val := by
  have hloop : ∀ k idx, 32768 - idx.val = k → idx.val ≤ 32768 →
      dhcp.find_win_loop dp f_cap s_cap need split_len idx = ok (some win) →
      win.f.val ≤ f_cap.val ∧ win.s.val ≤ s_cap.val := by
    intro k; induction k with
    | zero =>
      intro idx hk hle hl; rw [dhcp.find_win_loop] at hl
      have hnot : ¬ (idx < 32768#usize) := by change ¬ (idx.val < 32768); omega
      simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
    | succ k ih =>
      intro idx hk hle hl; rw [dhcp.find_win_loop] at hl
      have hlt : idx < 32768#usize := by change idx.val < 32768; omega
      simp only [hlt, ↓reduceIte, array_idx dp idx (by simp; omega), bind_ok] at hl
      obtain ⟨su, hsu, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := idx) (y := 64#usize) (by decide))
      obtain ⟨i, hi, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 64#usize) (by decide))
      obtain ⟨fu, hfu, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := i) (y := 128#usize) (by decide))
      obtain ⟨i1, hi1, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 8192#usize) (by decide))
      obtain ⟨es, hes, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := i1) (y := 2#usize) (by decide))
      obtain ⟨ef, hef, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 16384#usize) (by decide))
      rw [hsu, bind_ok, hi, bind_ok, hfu, bind_ok, hi1, bind_ok, hes, bind_ok, hef, bind_ok] at hl
      obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1v' : idx1.val = idx.val + 1 := by simpa using hidx1v
      by_cases hcond : ((dp.val[idx.val]'(by rw [dp.property]; simp; omega) != 255#u8) && (fu <= f_cap)) && (su <= s_cap)
      · have hle_fs : fu.val ≤ f_cap.val ∧ su.val ≤ s_cap.val := by
          have h1 := (Bool.and_eq_true _ _).mp hcond
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          exact ⟨decide_eq_true_eq.mp h2.2, decide_eq_true_eq.mp h1.2⟩
        simp only [hcond, ↓reduceIte, lift, bind_ok] at hl
        obtain ⟨i3, hi3, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := fu) (by change fu.val ≤ f_cap.val; exact hle_fs.1))
        obtain ⟨i4, hi4, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := su) (by change su.val ≤ s_cap.val; exact hle_fs.2))
        rw [hi3, bind_ok, hi4, bind_ok] at hl
        obtain ⟨tot, -, hl⟩ := bind_eq_ok hl
        by_cases hge : tot >= need
        · simp only [hge, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
          subst hl; exact hle_fs
        · simp only [hge, ↓reduceIte, hidx1, bind_ok] at hl
          exact ih idx1 (by omega) (by omega) hl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hidx1, bind_ok] at hl
        exact ih idx1 (by omega) (by omega) hl
  exact hloop 32768 0#usize (by simp) (by simp) h

private theorem split_item_alloc_bounds (len rem_f rem_s : Usize) (ef es : Bool) (bf bs : Usize)
    (h : dhcp.split_item_alloc len rem_f rem_s ef es = ok (some (bf, bs))) :
    bf.val ≤ rem_f.val ∧ bs.val ≤ rem_s.val := by
  unfold dhcp.split_item_alloc at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, -⟩ := area_cap_spec rem_f
  obtain ⟨cs, hcs, -⟩ := area_cap_spec rem_s
  rw [hcf, bind_ok, hcs, bind_ok] at h
  obtain ⟨csum, -, h⟩ := bind_eq_ok h
  by_cases hgt : r > csum
  · simp only [hgt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  simp only [hgt, ↓reduceIte] at h
  by_cases hef : ef && !es
  · simp only [hef, ↓reduceIte] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    by_cases hs : rem_s >= i2
    · simp only [hs, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, hs⟩
    · simp only [hs, ↓reduceIte] at h
      by_cases h2 : (rem_s >= 2#usize) && (rem_f >= 2#usize)
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨i3, -, h⟩ := bind_eq_ok h
        obtain ⟨bf', -, h⟩ := bind_eq_ok h
        by_cases hle : bf' <= rem_f
        · simp only [hle, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨hle, le_refl _⟩
        · simp only [hle, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [hef, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    by_cases hf : rem_f >= i2
    · simp only [hf, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hf, by simp⟩
    · simp only [hf, ↓reduceIte] at h
      by_cases h2 : (rem_f >= 2#usize) && (rem_s >= 2#usize)
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨i3, -, h⟩ := bind_eq_ok h
        obtain ⟨bs', -, h⟩ := bind_eq_ok h
        by_cases hle : bs' <= rem_s
        · simp only [hle, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨le_refl _, hle⟩
        · simp only [hle, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h

private theorem pack_overload_zero_cap (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (af as_ af' as_' : Array U8 256#usize)
    (h : dhcp.pack_overload options f_cap s_cap need af as_ = ok (true, af', as_')) :
    (f_cap.val = 0 → ∀ j (hj : j < 256), (af'.val.getD j 0#u8).val = 0) ∧
    (s_cap.val = 0 → ∀ j (hj : j < 256), (as_'.val.getD j 0#u8).val = 0) := by
  have htry : ∀ (skip : Usize) (af0 as0 af1 as1 : Array U8 256#usize),
      dhcp.try_pack_with_skip options skip f_cap s_cap need af0 as0 = ok (true, af1, as1) →
      (f_cap.val = 0 → ∀ j (hj : j < 256), (af1.val.getD j 0#u8).val = 0) ∧
      (s_cap.val = 0 → ∀ j (hj : j < 256), (as1.val.getD j 0#u8).val = 0) := by
    intro skip af0 as0 af1 as1 ht
    unfold dhcp.try_pack_with_skip at ht
    obtain ⟨⟨dp1, next1⟩, -, ht⟩ := bind_eq_ok ht
    obtain ⟨split_len, -, ht⟩ := bind_eq_ok ht
    obtain ⟨ow, hfw, ht⟩ := bind_eq_ok ht
    cases ow with
    | none => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at ht
    | some cur =>
      have ⟨hfle, hsle⟩ := find_win_bounds dp1 f_cap s_cap need split_len cur hfw
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice af0) 0#u8
      obtain ⟨s3, hs3, hs3v⟩ := slice_fill_ok (Array.to_slice as0) 0#u8
      simp only [lift, bind_ok, Array.to_slice_mut, hs1, hs3] at ht
      set af_z := (Array.to_slice_mut af0).2 s1
      set as_z := (Array.to_slice_mut as0).2 s3
      have haf_z : ∀ j (hj : j < 256), (af_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hval : af_z.val = List.replicate 256 0#u8 := by
          simp [af_z, Array.to_slice_mut, hs1v, af0.property]
        rw [hval, getD_eq _ j (by simp; omega)]; simp
      have has_z : ∀ j (hj : j < 256), (as_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hval : as_z.val = List.replicate 256 0#u8 := by
          simp [as_z, Array.to_slice_mut, hs3v, as0.property]
        rw [hval, getD_eq _ j (by simp; omega)]; simp
      obtain ⟨⟨af2, as2⟩, hloop, ht⟩ := bind_eq_ok ht
      have hloop_z := try_pack_loop_zero_cap options skip f_cap s_cap (Slice.len options).val
        af_z as_z af2 as2 dp1 next1 cur (Slice.len options) rfl hloop
      obtain ⟨⟨af3, as3⟩, hfin, ht⟩ := bind_eq_ok ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl, rfl⟩ := ht
      -- Unpack finish_alloc
      unfold dhcp.finish_alloc at hfin
      obtain ⟨rf, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := cur.f) (by change cur.f.val ≤ f_cap.val; exact hfle))
      obtain ⟨rs, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := cur.s) (by change cur.s.val ≤ s_cap.val; exact hsle))
      have hrfv' : rf.val = f_cap.val - cur.f.val := by have h1 := hrfv.1; change rf.val = f_cap.val - cur.f.val at h1; exact h1
      have hrsv' : rs.val = s_cap.val - cur.s.val := by have h1 := hrsv.1; change rs.val = s_cap.val - cur.s.val at h1; exact h1
      rw [hrf, bind_ok, hrs, bind_ok] at hfin
      obtain ⟨⟨af2', as2', rf1, rs1⟩, hsp_ev, hfin⟩ := bind_eq_ok hfin
      have hsp_fs :
          (f_cap.val = 0 → rf1.val = 0 ∧ ∀ j (hj : j < 256), (af2'.val.getD j 0#u8).val = 0) ∧
          (s_cap.val = 0 → rs1.val = 0 ∧ ∀ j (hj : j < 256), (as2'.val.getD j 0#u8).val = 0) := by
        have haf2_0 : f_cap.val = 0 → ∀ j (hj : j < 256), (af2.val.getD j 0#u8).val = 0 := by
          intro hfz; rw [hloop_z.1 (by omega)]; exact haf_z
        have has2_0 : s_cap.val = 0 → ∀ j (hj : j < 256), (as2.val.getD j 0#u8).val = 0 := by
          intro hsz; rw [hloop_z.2 (by omega)]; exact has_z
        by_cases hsk : skip < Slice.len options
        · simp only [hsk, ↓reduceIte] at hsp_ev
          obtain ⟨oe, -, hsp_ev⟩ := bind_eq_ok hsp_ev
          obtain ⟨o, hsi, hsp_ev⟩ := bind_eq_ok hsp_ev
          cases o with
          | none =>
            rw [Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
          | some p =>
            obtain ⟨bf, bs⟩ := p
            have ⟨hbfle, hbsle⟩ := split_item_alloc_bounds oe.len rf rs _ _ bf bs hsi
            simp only [lift, bind_ok] at hsp_ev
            obtain ⟨a, hu1, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨a1, hu2, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨rf2, hrf2, hrf2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rf) (y := bf) (by change bf.val ≤ rf.val; exact hbfle))
            obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rs) (y := bs) (by change bs.val ≤ rs.val; exact hbsle))
            have hrf2v' : rf2.val = rf.val - bf.val := by have h1 := hrf2v.1; change rf2.val = rf.val - bf.val at h1; exact h1
            have hrs2v' : rs2.val = rs.val - bs.val := by have h1 := hrs2v.1; change rs2.val = rs.val - bs.val at h1; exact h1
            rw [hrf2, bind_ok, hrs2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            have hskip_lt : skip.val < 256 := by
              unfold Array.update at hu1
              cases hq : af2.val[skip.val]? with
              | none => rw [hq] at hu1; exact absurd hu1 (fail_ne_ok _ _)
              | some _ =>
                have : skip.val < af2.val.length := List.lt_of_getElem?_eq_some hq
                rw [af2.property] at this; exact this
            obtain ⟨a', ha', ha'v⟩ := array_update_ok af2 skip (UScalar.cast .U8 bf) (by simp; omega)
            rw [ha', Result.ok.injEq] at hu1; subst hu1
            obtain ⟨a1', ha1', ha1'v⟩ := array_update_ok as2 skip (UScalar.cast .U8 bs) (by simp; omega)
            rw [ha1', Result.ok.injEq] at hu2; subst hu2
            constructor
            · intro hfz
              have hbf0 : bf.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha'v, List.length_set, af2.property]; simp; omega), ha'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbf0]; simp
              · rw [List.getElem_set_ne hjs, ← getD_eq af2.val j (by rw [af2.property]; simp; omega)]
                exact haf2_0 hfz j hj
            · intro hsz
              have hbs0 : bs.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha1'v, List.length_set, as2.property]; simp; omega), ha1'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbs0]; simp
              · rw [List.getElem_set_ne hjs, ← getD_eq as2.val j (by rw [as2.property]; simp; omega)]
                exact has2_0 hsz j hj
        · simp only [hsk, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
          exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
      obtain ⟨⟨rf2, rs2, af_e, as_e⟩, hexp, hfin⟩ := bind_eq_ok hfin
      have hexp_z := expand_long_zero_cap options options.val.length rf1 rs1 rf2 rs2 af2' as2' af_e as_e 0#usize
        (by simp) (by simp) hexp
      have hgr_z := greedy_fill_zero_cap options options.val.length rf2 rs2 af_e as_e af3 as3 0#usize
        (by simp) (by simp) hfin
      refine ⟨fun hfz => ?_, fun hsz => ?_⟩
      · obtain ⟨hrf1, haf0⟩ := hsp_fs.1 hfz
        obtain ⟨hrf2, rfl⟩ := hexp_z.1 hrf1
        rw [hgr_z.1 (by omega)]; exact haf0
      · obtain ⟨hrs1, has0⟩ := hsp_fs.2 hsz
        obtain ⟨hrs2, rfl⟩ := hexp_z.2 hrs1
        rw [hgr_z.2 (by omega)]; exact has0
  unfold dhcp.pack_overload at h
  obtain ⟨⟨b, af1, as1⟩, h1, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact htry _ af as_ af' as_' h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : (f_cap < 2#usize) || (s_cap < 2#usize)
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · have hge : 2 ≤ f_cap.val ∧ 2 ≤ s_cap.val := by
        have hf : ¬ (f_cap < 2#usize) := fun hf => hlt (by simp [hf])
        have hs : ¬ (s_cap < 2#usize) := fun hs => hlt (by simp [hs])
        exact ⟨by change ¬ f_cap.val < 2 at hf; omega, by change ¬ s_cap.val < 2 at hs; omega⟩
      exact ⟨fun hz => by omega, fun hz => by omega⟩

/-- Main soundness theorem for `encode_message_padded`: whenever it succeeds and returns
`(Ok len, out')`, the prefix `b = wire (out'.val.take len.val)` satisfies:
* `Dhcp.Conforms b m`, `Dhcp.EncodeOk (min out.val.length 65507) m b`, `Dhcp.PadsAfterEnd b`,
  and `Dhcp.DatagramSizeOk b d` for any valid IPv4 header fitting `b.length + d.ipHeaderLength + 8 ≤ 65535`;
* `min_len.val ≤ len.val ≤ min out.val.length 65507`;
* and whenever `fixed.overload = .None` (or `total_cost ≤ opt_cap`, i.e. the direct path),
  `rd.instances = directInsts options.val values`, giving `Dhcp.Whole` for every option of
  length ≤ 255, `Dhcp.SplitsOnlyForced`, and (when `Dhcp.TextNulFree m`) `Dhcp.EncodingShould`. -/
theorem encode_message_padded_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (min_len : Usize) (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message_padded fixed sname file options values min_len out =
      ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ min_len.val ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  intro b m lim
  unfold dhcp.encode_message_padded at hok
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  rw [hwf, bind_ok] at hok
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  | Ok u =>
    cases u
    obtain ⟨hf_ok, hhdr1, htail1⟩ := hwf_post
    simp only [Library.result_branch_ok, bind_ok] at hok
    obtain ⟨r1, hvo, hok⟩ := bind_eq_ok hok
    cases r1 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
    | Ok tc =>
      simp only [Library.result_branch_ok, bind_ok] at hok
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc hvo
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
      set limit : Usize := if Slice.len out1 > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else Slice.len out1
      have hlim_ev : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok limit := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE <;> simp [limit, h]
      have hlimv : limit.val = lim := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE
        · have h1 : 65507 < out.val.length := by
            have := (UScalar.lt_equiv _ _).mp h; rw [hmax65] at this; omega
          simp [limit, h, hmax65, lim]; omega
        · have h1 : out.val.length ≤ 65507 := by
            have : ¬ dhcp.MAX_MESSAGE.val < out1.val.length := fun hc => h ((UScalar.lt_equiv _ _).mpr hc); omega
          simp [limit, h, lim, hl1]; omega
      rw [hlim_ev, bind_ok] at hok
      by_cases hlim_bad : (limit <= dhcp.MIN_MESSAGE) || (min_len > limit)
      · simp only [hlim_bad, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
      have hlim_gt : 240 < lim ∧ min_len.val ≤ lim := by
        have h1 : ¬ (limit <= dhcp.MIN_MESSAGE) := fun h => hlim_bad (by simp [h])
        have h2 : ¬ (min_len > limit) := fun h => hlim_bad (by simp [h])
        exact ⟨by change ¬ limit.val ≤ dhcp.MIN_MESSAGE.val at h1; omega,
          by change ¬ limit.val < min_len.val at h2; omega⟩
      simp only [hlim_bad, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := limit) (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ limit.val; omega))
      have hi1v' : i1.val = lim - 240 := by have h1 := hi1v.1; change i1.val = limit.val - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by change 1 ≤ i1.val; omega))
      have hocv' : opt_cap.val = lim - 241 := by have h1 := hocv.1; change opt_cap.val = i1.val - 1 at h1; omega
      rw [hi1, bind_ok, hoc, bind_ok] at hok
      by_cases hdir : tc <= opt_cap
      · -- Direct path!
        have htc_le : tc.val ≤ lim - 241 := by have : tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte] at hok
        obtain ⟨dlen, out2, hed, hdlenv, hl2, hopt2, hf2, hs2, hpres2⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hed, bind_ok] at hok
        obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
          pad_tail_spec out2 dlen min_len (by omega) (by omega)
        rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        have hhdr3 : HeaderWritten fixed sname file out'.val := by
          apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
          intro j hj hcond
          have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
            exact h1
          rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
          apply hpres2 j hj
          rcases hcond with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
            (out'.val.slice 108 236).map ofW = 255 :: List.replicate 127 0 := by
          intro hfu
          have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
            apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
            exact h1
          rw [hsame]; exact hf2 hfu
        have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
            (out'.val.slice 44 108).map ofW = 255 :: List.replicate 63 0 := by
          intro hsu
          have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
            apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
            exact h1
          rw [hsame]; exact hs2 hsu
        have h52_opt : Dhcp.collect (directInsts options.val values) 52 =
            match ovOf fixed.overload with
            | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
          rw [collect_directInsts options values hval.nodup 52]
          cases hov : fixed.overload with
          | None =>
            have hnone : options.val.find? (fun e => ofW e.code == 52) = none := by
              rw [List.find?_eq_none]
              intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
              rw [beq_eq_false_iff_ne]
              intro h; exact hval.ov_52.1 hov j hj ((ofW_eq _ _).mp h)
            simp [hnone, ovOf]
          | File | Sname | Both =>
            have hne : fixed.overload ≠ .None := by rw [hov]; intro h; cases h
            obtain ⟨j, hj, hc52, hentry⟩ := hval.ov_52.2 hne
            have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hc52]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
              simp only [beq_iff_eq]; intro h
              have hc' : options.val[j'].code = 52#u8 := (ofW_eq _ _).mp h
              have hnd := hval.nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52] using hc')
              simp at heq; omega
            rw [hfind, Option.map_some, hentry, hov]; rfl
        have hopt_ok : ∀ p ∈ directInsts options.val values, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
          intro p hp
          rw [directInsts, List.mem_flatMap] at hp
          obtain ⟨e, he, hp'⟩ := hp
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have ⟨h0, h255⟩ := hval.codes_ne j hj
          have h1 := chunksInsts_codes _ _ p hp'
          exact ⟨h1.1 ▸ fun h => h0 ((ofW_eq _ _).mp h), h1.1 ▸ fun h => h255 ((ofW_eq _ _).mp h), h1.2⟩
        obtain ⟨rd, hrd, hmsg, hinsts, -, hconf, hpads⟩ :=
          conforms_of_encoded_areas fixed sname file options values out' len.val
            (by omega) (by omega) (by omega)
            ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
            (directInsts options.val values) [] [] (len.val - dlen.val)
            (by rw [hopt3, hopt2, List.append_assoc]; rfl)
            hopt_ok
            (fun hfu => ⟨127, by simpa using hf3 hfu, by simp⟩) (fun _ => rfl)
            (fun hsu => ⟨63, by simpa using hs3 hsu, by simp⟩) (fun _ => rfl)
            h52_opt
            (fun c => by simpa using collect_directInsts options values hval.nodup c)
        have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
        refine ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads, fun _ => ?_⟩
        have hinsts' : rd.instances = directInsts options.val values := by simpa using hinsts
        refine ⟨rd, hrd, hmsg, hinsts', ?_, ?_, ?_⟩
        · intro c hle
          exact (direct_path_whole_and_should fixed sname file options values b rd lim false
            hrd hmsg hinsts' hval.nodup hpads).1 c (by simpa [hmsg] using hle)
        · intro peerSplits
          have := (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.1
          simpa [hmsg] using this
        · intro peerSplits hnul
          exact (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.2 (by simpa [hmsg] using hnul)
      · -- Overload path!
        have htc_gt : lim - 241 < tc.val := by
          have : ¬ tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec] at hok
        set f_cap : Usize := if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize
        set s_cap : Usize := if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize
        have hfcap_ev : (if Dhcp.usesFile (ovOf fixed.overload) = true then ok 127#usize else ok 0#usize) = ok f_cap := by
          cases Dhcp.usesFile (ovOf fixed.overload) <;> rfl
        have hscap_ev : (if Dhcp.usesSname (ovOf fixed.overload) = true then ok 63#usize else ok 0#usize) = ok s_cap := by
          cases Dhcp.usesSname (ovOf fixed.overload) <;> rfl
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc) (y := opt_cap) (by change opt_cap.val ≤ tc.val; omega))
        have hneedv' : need.val = tc.val - (lim - 241) := by have h1 := hneedv.1; change need.val = tc.val - opt_cap.val at h1; omega
        obtain ⟨cap_sum, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by
          have hf1 : f_cap.val ≤ 127 := by cases Dhcp.usesFile (ovOf fixed.overload) <;> simp [f_cap]
          have hs1 : s_cap.val ≤ 63 := by cases Dhcp.usesSname (ovOf fixed.overload) <;> simp [s_cap]
          scalar_tac))
        have hcsv' : cap_sum.val = f_cap.val + s_cap.val := by simpa using hcsv
        rw [hfcap_ev, bind_ok, hscap_ev, bind_ok, hneed, bind_ok, hcs, bind_ok] at hok
        by_cases hgt : need > cap_sum
        · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        simp only [hgt, ↓reduceIte] at hok
        have hov_ne : fixed.overload ≠ .None := by
          intro hnone
          have hf0 : f_cap.val = 0 := by simp [f_cap, hnone, ovOf, Dhcp.usesFile]
          have hs0 : s_cap.val = 0 := by simp [s_cap, hnone, ovOf, Dhcp.usesSname]
          have : ¬ cap_sum.val < need.val := hgt; omega
        obtain ⟨⟨b2, af1, as1⟩, hpo, hok⟩ := bind_eq_ok hok
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        | true =>
          simp only [↓reduceIte] at hok
          have hpo_z := pack_overload_zero_cap options f_cap s_cap need _ _ af1 as1 hpo
          have hopt_le254 := optionsValid_length_le fixed options values hval
          have helen_le : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507 := by
            intro j hj
            have hmem : minTlvCost options.val[j].len.val ∈ options.val.map (fun e => minTlvCost e.len.val) :=
              List.mem_map.mpr ⟨options.val[j]'hj, List.getElem_mem hj, rfl⟩
            have hle := List.le_sum_of_mem hmem
            have hge := minTlvCost_ge options.val[j].len.val
            have := hval.cost_le; omega
          -- Show out1.val.length ≥ 244 (from emit_allocated succeeding!)
          have hroom244 : 244 ≤ out1.val.length := by
            by_contra hlt244
            unfold dhcp.emit_allocated at hok
            have hlim1 : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok (Slice.len out1) := by
              have : ¬ Slice.len out1 > dhcp.MAX_MESSAGE := by
                change ¬ dhcp.MAX_MESSAGE.val < out1.val.length; omega
              simp [this]
            have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
              cases hov : fixed.overload with
              | None => exact absurd hov hov_ne
              | File => rfl | Sname => rfl | Both => rfl
            rw [hlim1, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok, hb_true] at hok
            simp only [↓reduceIte, overload_octet_spec, bind_ok] at hok
            set ovByte : U8 := match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8
            set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
            rw [array_idx initCur0 0#usize (by simp), bind_ok, lift, bind_ok] at hok
            have h240lt : out1.val.length = 240 ∨ out1.val.length = 241 ∨ out1.val.length = 242 ∨ out1.val.length = 243 := by omega
            rcases h240lt with hl | hl | hl | hl
            · obtain ⟨_, htlv, -⟩ := bind_eq_ok hok
              unfold dhcp.write_tlv at htlv
              obtain ⟨_, hu1, -⟩ := bind_eq_ok htlv
              have hnone : out1.val[240]? = none := List.getElem?_eq_none (by omega)
              simp only [Slice.update, hmin240, hnone] at hu1
              exact absurd hu1 (fail_ne_ok _ _)
            · obtain ⟨_, htlv, -⟩ := bind_eq_ok hok
              unfold dhcp.write_tlv at htlv
              obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
              rw [ho1, bind_ok] at htlv
              obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
              have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
              rw [hp1, bind_ok, lift, bind_ok] at htlv
              obtain ⟨_, hu2, -⟩ := bind_eq_ok htlv
              have hnone : o1.val[p1.val]? = none := List.getElem?_eq_none (by rw [ho1v, List.length_set]; omega)
              simp only [Slice.update, hnone] at hu2
              exact absurd hu2 (fail_ne_ok _ _)
            · obtain ⟨_, htlv, -⟩ := bind_eq_ok hok
              unfold dhcp.write_tlv at htlv
              obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
              obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
              have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
              obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 p1 _ (by rw [ho1v, List.length_set]; omega)
              obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 2#usize) (by rw [hmin240]; scalar_tac))
              have hp2v' : p2.val = 242 := by have h1 : p2.val = dhcp.MIN_MESSAGE.val + 2 := hp2v; omega
              obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := p2) (y := Slice.len (Array.to_slice (Array.make 1#usize [ovByte]))) (by scalar_tac))
              have hp3v' : p3.val = 243 := by have h1 : p3.val = p2.val + 1 := hp3v; omega
              rw [ho1, bind_ok, hp1, bind_ok, lift, bind_ok, ho2, bind_ok, hp2, bind_ok, hp3, bind_ok] at htlv
              obtain ⟨_, hm, -⟩ := bind_eq_ok htlv
              simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
              have hnot : ¬ (p2 ≤ p3 ∧ p3.val ≤ o2.val.length) := by rw [ho2v, List.length_set, ho1v, List.length_set]; omega
              simp only [hnot, ↓reduceIte] at hm
              exact absurd hm (fail_ne_ok _ _)
            · have htlv_len : ∀ (b : Slice U8) p c ch p' b', dhcp.write_tlv b p c ch = ok (p', b') → b'.val.length = b.val.length := by
                intro b p c ch p' b' ht
                unfold dhcp.write_tlv at ht
                obtain ⟨b1, hu1, ht⟩ := bind_eq_ok ht
                have hl_1 : b1.val.length = b.val.length := by
                  unfold Slice.update at hu1; split at hu1
                  · exact absurd hu1 (fail_ne_ok _ _)
                  · rw [Result.ok.injEq] at hu1; subst hu1; simp
                obtain ⟨q1, -, ht⟩ := bind_eq_ok ht
                simp only [lift, bind_ok] at ht
                obtain ⟨b2, hu2, ht⟩ := bind_eq_ok ht
                have hl_2 : b2.val.length = b1.val.length := by
                  unfold Slice.update at hu2; split at hu2
                  · exact absurd hu2 (fail_ne_ok _ _)
                  · rw [Result.ok.injEq] at hu2; subst hu2; simp
                obtain ⟨q2, -, ht⟩ := bind_eq_ok ht
                obtain ⟨q3, -, ht⟩ := bind_eq_ok ht
                obtain ⟨⟨s, bk⟩, hm, ht⟩ := bind_eq_ok ht
                obtain ⟨s1, -, ht⟩ := bind_eq_ok ht
                obtain ⟨_, -, ht⟩ := bind_eq_ok ht
                rw [Result.ok.injEq, Prod.mk.injEq] at ht
                obtain ⟨-, rfl⟩ := ht
                simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
                split at hm
                · rw [Result.ok.injEq, Prod.mk.injEq] at hm
                  obtain ⟨-, rfl⟩ := hm
                  simp [List.length_setSlice!, hl_2, hl_1]
                · exact absurd hm (fail_ne_ok _ _)
              have hcur_mono : ∀ (k : Nat) (buf : Slice U8) (cur : Array Usize 3#usize) (i : Usize) r' out'',
                  options.val.length - i.val = k → i.val ≤ options.val.length →
                  buf.val.length = 243 → 243 ≤ (cur.val[0]'(by rw [cur.property]; simp)).val →
                  dhcp.emit_allocated_loop options values af1 as1 buf (Slice.len out1) cur fixed.overload i = ok (r', out'') →
                  ∃ e, r' = .Err e := by
                intro k; induction k with
                | zero =>
                  intro buf cur i r' out'' hk hi hbl hc0 hlp
                  rw [dhcp.emit_allocated_loop] at hlp
                  have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
                  simp only [hnot, ↓reduceIte, array_idx cur 0#usize (by simp), bind_ok] at hlp
                  obtain ⟨_, hm, -⟩ := bind_eq_ok hlp
                  have hnone : buf.val[(cur.val[0]'(by rw [cur.property]; simp)).val]? = none :=
                    List.getElem?_eq_none (by omega)
                  simp only [Slice.index_mut_usize, Slice.index_usize, hnone, bind_fail] at hm
                  exact absurd hm (fail_ne_ok _ _)
                | succ k ih =>
                  intro buf cur i r' out'' hk hi hbl hc0 hlp
                  have hlt : i.val < options.val.length := by omega
                  have hlt_u : i < Slice.len options := hlt
                  rw [dhcp.emit_allocated_loop] at hlp
                  simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hlp
                  by_cases h52 : options.val[i.val].code != 52#u8
                  · simp only [h52, ↓reduceIte] at hlp
                    rw [array_idx af1 i (by simp; omega), bind_ok, lift, bind_ok,
                      array_idx as1 i (by simp; omega), bind_ok, lift, bind_ok] at hlp
                    obtain ⟨⟨r1, cur1, buf1⟩, h1, hlp⟩ := bind_eq_ok hlp
                    cases r1 with
                    | Err e =>
                      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
                        Result.ok.injEq, Prod.mk.injEq] at hlp
                      exact ⟨e, hlp.1.symm⟩
                    | Ok u =>
                      cases u
                      simp only [Library.result_branch_ok, bind_ok] at hlp
                      obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
                      have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
                      rw [hi6, bind_ok] at hlp
                      have hmono1 : buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
                        unfold dhcp.emit_one_allocated at h1
                        obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := options.val[i.val].start) (y := options.val[i.val].len) (by have := hval.bounds i.val hlt; scalar_tac))
                        obtain ⟨val, hval_r, -⟩ := DhcpValues.range_index values options.val[i.val].start endp (by have := hval.bounds i.val hlt; simp at hendpv; omega) (by have := hval.bounds i.val hlt; simp at hendpv; omega)
                        obtain ⟨fcap, hfcap, -⟩ := area_cap_spec _
                        obtain ⟨scap, hscap, -⟩ := area_cap_spec _
                        rw [hendp, bind_ok, hval_r, bind_ok, hfcap, bind_ok, hscap, bind_ok] at h1
                        obtain ⟨df, -, h1⟩ := bind_eq_ok h1
                        obtain ⟨rem1, -, h1⟩ := bind_eq_ok h1
                        obtain ⟨ds, -, h1⟩ := bind_eq_ok h1
                        obtain ⟨ol, -, h1⟩ := bind_eq_ok h1
                        by_cases ho : (ol > 0#usize) || (((options.val[i.val].len = 0#usize) && _) && _)
                        · simp only [ho, ↓reduceIte] at h1
                          obtain ⟨need, -, h1⟩ := bind_eq_ok h1
                          obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := 1#usize) (by change 1 ≤ out1.val.length; omega))
                          have hi2v' : i2.val = 242 := by have h := hi2v.1; change i2.val = out1.val.length - 1 at h; omega
                          rw [hi2, bind_ok, array_idx cur 0#usize (by simp), bind_ok] at h1
                          obtain ⟨_, hsub, -⟩ := bind_eq_ok h1
                          unfold HSub.hSub instHSub UScalar.sub at hsub
                          simp only [show ¬ (cur.val[0]'(by rw [cur.property]; simp)).val ≤ i2.val by omega, ↓reduceIte] at hsub
                          exact absurd hsub (fail_ne_ok _ _)
                        · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h1
                          have hs_step : ∀ (b0 : Slice U8) (c0 : Array Usize 3#usize) (off : Usize),
                              b0.val.length = 243 → 243 ≤ (c0.val[0]'(by rw [c0.property]; simp)).val →
                              (if _ then do
                                 let i8 ← ds + 2#usize
                                 let i9 ← dhcp.FILE_AT - 1#usize
                                 let i10 ← Array.index_usize c0 2#usize
                                 let i11 ← i9 - i10
                                 if i8 > i11 then ok (.Err .NoRoom, c0, b0)
                                 else do
                                   let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val { start := off, «end» := options.val[i.val].len }
                                   let (i12, b_2) ← dhcp.write_tlv b0 i10 options.val[i.val].code s2
                                   let c_2 ← Array.update c0 2#usize i12
                                   ok (.Ok (), c_2, b_2)
                               else ok (.Ok (), c0, b0)) = ok (.Ok (), cur1, buf1) →
                              buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
                            intro b0 c0 off hb0 hc0' hs_h
                            split at hs_h
                            · obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                              obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                              rw [array_idx c0 2#usize (by simp), bind_ok] at hs_h
                              obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                              split at hs_h
                              · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hs_h
                              · obtain ⟨s2, -, hs_h⟩ := bind_eq_ok hs_h
                                obtain ⟨⟨i12, b_2⟩, ht2, hs_h⟩ := bind_eq_ok hs_h
                                have hlb2 := htlv_len _ _ _ _ _ _ ht2
                                obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok c0 2#usize i12 (by simp)
                                rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hs_h
                                obtain ⟨-, rfl, rfl⟩ := hs_h
                                refine ⟨by omega, ?_⟩
                                rw [hc_2v, List.getElem_set_ne (by decide)]; exact hc0'
                            · rw [Result.ok.injEq, Prod.mk.injEq] at hs_h
                              obtain ⟨-, rfl, rfl⟩ := hs_h; exact ⟨hb0, hc0'⟩
                          split at h1
                          · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                            obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                            rw [array_idx cur 1#usize (by simp), bind_ok] at h1
                            obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                            split at h1
                            · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                            · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                              obtain ⟨s, -, h1⟩ := bind_eq_ok h1
                              obtain ⟨⟨i7, b_1⟩, ht1, h1⟩ := bind_eq_ok h1
                              have hlb1 := htlv_len _ _ _ _ _ _ ht1
                              obtain ⟨_, bk1, hmut1, -, hbk1⟩ := array_index_mut_ok cur 1#usize (by simp)
                              rw [hmut1, bind_ok] at h1
                              have hc0_1 : 243 ≤ ((bk1 i7).val[0]'(by rw [(bk1 i7).property]; simp)).val := by
                                rw [hbk1, List.getElem_set_ne (by decide)]; exact hc0
                              exact hs_step b_1 (bk1 i7) i6' (by omega) hc0_1 h1
                          · split at h1
                            · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                              rw [array_idx cur 2#usize (by simp), bind_ok] at h1
                              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                              split at h1
                              · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                              · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                                obtain ⟨s2, -, h1⟩ := bind_eq_ok h1
                                obtain ⟨⟨i7, b_2⟩, ht2, h1⟩ := bind_eq_ok h1
                                have hlb2 := htlv_len _ _ _ _ _ _ ht2
                                obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok cur 2#usize i7 (by simp)
                                rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h1
                                obtain ⟨-, rfl, rfl⟩ := h1
                                refine ⟨by omega, ?_⟩
                                rw [hc_2v, List.getElem_set_ne (by decide)]; exact hc0
                            · rw [Result.ok.injEq, Prod.mk.injEq] at h1
                              obtain ⟨-, rfl, rfl⟩ := h1; exact ⟨hbl, hc0⟩
                      exact ih buf1 cur1 i6 r' out'' (by omega) (by omega) hmono1.1 hmono1.2 hlp
                  · simp only [h52, Bool.false_eq_true, ↓reduceIte] at hlp
                    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
                    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
                    rw [hi2, bind_ok] at hlp
                    exact ih buf cur i2 r' out'' (by omega) (by omega) hbl hc0 hlp
              obtain ⟨i3, out2, htlv, hi3v, hl2, -, -⟩ :=
                write_tlv_spec out1 dhcp.MIN_MESSAGE 52#u8 (Array.to_slice (Array.make 1#usize [ovByte]))
                  (by simp) (by rw [hmin240]; simp; omega)
              obtain ⟨cur1, hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
              rw [htlv, bind_ok, hcur1, bind_ok] at hok
              obtain ⟨⟨rl, ol⟩, hlp, hok⟩ := bind_eq_ok hok
              have ⟨e, he⟩ := hcur_mono options.val.length out2 cur1 0#usize rl ol (by simp) (by simp)
                (by omega) (by rw [hcur1v, List.getElem_set_self]; simp at hi3v; omega) hlp
              rw [he] at hok
              simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
                Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
              -- Now emit_allocated_spec applies cleanly!
              obtain ⟨r2, out2, hea, hl2, hea_post⟩ :=
                emit_allocated_spec fixed options values out1 af1 as1 (by omega) hval.bounds helen_le
                  (by split <;> omega)
                  (fun hnf j hj _ => by
                    have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
                    have := hpo_z.1 hf0 j (by omega); omega)
                  (fun hns j hj _ => by
                    have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
                    have := hpo_z.2 hs0 j (by omega); omega)
              rw [hea, bind_ok] at hok
              cases r2 with
              | Err e =>
                simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
                  Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
              | Ok alen =>
                simp only [Library.result_branch_ok, bind_ok] at hok
                obtain ⟨hfit0, hfit1, hfit2, halenv, hopt2, hf2, hs2, hpres2⟩ := hea_post
                have hbase_ge : 240 ≤ (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240) := by split <;> omega
                obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
                  pad_tail_spec out2 alen min_len (by omega) (by omega)
                rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hok
                obtain ⟨rfl, rfl⟩ := hok
                have hhdr3 : HeaderWritten fixed sname file out'.val := by
                  apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
                  intro j hj hcond
                  have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
                    have h1 := congrArg (fun l => l[j]?) htake3
                    simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                      List.getElem?_eq_getElem (by omega : j < out'.val.length),
                      List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
                    exact h1
                  rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
                  apply hpres2 j hj
                  rcases hcond with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                set areas := allocatedAreas options values af1 as1 0
                set ovInst : List (UInt8 × Dhcp.Bytes) :=
                  match ovOf fixed.overload with
                  | none => [] | some .file => [(52, [1])] | some .sname => [(52, [2])] | some .both => [(52, [3])]
                have ⟨ha1_ok, ha2_ok, ha3_ok⟩ :=
                  allocatedAreas_ok options values af1 as1 hval.codes_ne options.val.length 0 (by simp) (by simp)
                have h52_opt : Dhcp.collect (ovInst ++ areas.1) 52 =
                    match ovOf fixed.overload with
                    | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
                  have hareas1_no52 : Dhcp.collect areas.1 52 = none := by
                    rw [collect_eq]
                    have hf : areas.1.filter (fun p => p.1 == 52) = [] := by
                      apply List.filter_eq_nil_iff.mpr
                      intro p hp; rw [beq_eq_false_iff_ne]; exact (ha1_ok p hp).2.2.1
                    simp [hf, joinAll]
                  rw [collect_append, hareas1_no52, joinO_none_right]
                  cases fixed.overload <;> simp [ovInst, ovOf, collect_cons]
                have hcollect_all : ∀ c : UInt8,
                    Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c = m.opts c := by
                  intro c
                  by_cases hc52 : c = 52
                  · subst hc52
                    have hno52_f : Dhcp.collect areas.2.1 52 = none := by
                      rw [collect_eq]
                      have hf : areas.2.1.filter (fun p => p.1 == 52) = [] :=
                        List.filter_eq_nil_iff.mpr (fun p hp => beq_eq_false_iff_ne.mpr (ha2_ok p hp).2.2.1)
                      simp [hf, joinAll]
                    have hno52_s : Dhcp.collect areas.2.2 52 = none := by
                      rw [collect_eq]
                      have hf : areas.2.2.filter (fun p => p.1 == 52) = [] :=
                        List.filter_eq_nil_iff.mpr (fun p hp => beq_eq_false_iff_ne.mpr (ha3_ok p hp).2.2.1)
                      simp [hf, joinAll]
                    rw [collect_append, collect_append, h52_opt, hno52_f, hno52_s, joinO_none_right, joinO_none_right]
                    obtain ⟨j, hj, hc52j, hentry⟩ := hval.ov_52.2 hov_ne
                    have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
                      rw [List.find?_eq_some_iff_getElem]
                      refine ⟨by rw [hc52j]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
                      simp only [beq_iff_eq]; intro h
                      have hc' : options.val[j'].code = 52#u8 := (ofW_eq _ _).mp h
                      have hnd := hval.nodup; rw [List.nodup_iff_injective_getElem] at hnd
                      have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52j] using hc')
                      simp at heq; omega
                    simp only [m, targetMessage, hfind, Option.map_some, hentry]
                    cases hov : fixed.overload with
                    | None => exact absurd hov hov_ne
                    | File => rfl | Sname => rfl | Both => rfl
                  · have hov_none : Dhcp.collect ovInst c = none := by
                      cases fixed.overload <;> simp [ovInst, ovOf, collect_cons, Ne.symm hc52]
                    have hre : Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c =
                        Dhcp.collect (areas.1 ++ areas.2.1 ++ areas.2.2) c := by
                      simp [collect_append, hov_none]
                    rw [hre]
                    simpa [m, targetMessage] using
                      collect_allocatedAreas options values af1 as1 hval.nodup options.val.length 0 (by simp) (by simp) c hc52
                have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
                    ∃ fPad, (out'.val.slice 108 236).map ofW =
                      areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) ∧
                    ∀ p ∈ areas.2.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
                  intro hfu
                  have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
                    apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
                    intro j hj1 hj2
                    have h1 := congrArg (fun l => l[j]?) htake3
                    simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                      List.getElem?_eq_getElem (by omega : j < out'.val.length),
                      List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
                    exact h1
                  exact ⟨127 - (allocatedCosts options af1 as1 0).2.1, by rw [hsame]; exact hf2 hfu, ha2_ok⟩
                have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
                    ∃ sPad, (out'.val.slice 44 108).map ofW =
                      areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) ∧
                    ∀ p ∈ areas.2.2, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
                  intro hsu
                  have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
                    apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
                    intro j hj1 hj2
                    have h1 := congrArg (fun l => l[j]?) htake3
                    simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                      List.getElem?_eq_getElem (by omega : j < out'.val.length),
                      List.getElem?_eq_getElem (by omega : j < out2.val.length), Option.some.injEq] at h1
                    exact h1
                  exact ⟨63 - (allocatedCosts options af1 as1 0).2.2, by rw [hsame]; exact hs2 hsu, ha3_ok⟩
                have hfile_none : Dhcp.usesFile (ovOf fixed.overload) = false → areas.2.1 = [] := by
                  intro hnf
                  have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
                  have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                      (allocatedAreas options values af1 as1 i).2.1 = [] := by
                    intro k; induction k with
                    | zero => intro i hk hi; have : i = options.val.length := by omega; subst this; simp [allocatedAreas]
                    | succ k ih =>
                      intro i hk hi
                      have hlt : i < options.val.length := by omega
                      rw [allocatedAreas_step options values af1 as1 i hlt]
                      have hfi0 := hpo_z.1 hf0 i (by omega)
                      split
                      · simp [allocFileInsts, hfi0, ih (i + 1) (by omega) (by omega)]
                      · exact ih (i + 1) (by omega) (by omega)
                  exact haux options.val.length 0 (by simp) (by simp)
                have hsname_none : Dhcp.usesSname (ovOf fixed.overload) = false → areas.2.2 = [] := by
                  intro hns
                  have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
                  have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                      (allocatedAreas options values af1 as1 i).2.2 = [] := by
                    intro k; induction k with
                    | zero => intro i hk hi; have : i = options.val.length := by omega; subst this; simp [allocatedAreas]
                    | succ k ih =>
                      intro i hk hi
                      have hlt : i < options.val.length := by omega
                      rw [allocatedAreas_step options values af1 as1 i hlt]
                      have hsi0 := hpo_z.2 hs0 i (by omega)
                      split
                      · simp [allocSnameInsts, hsi0, ih (i + 1) (by omega) (by omega)]
                      · exact ih (i + 1) (by omega) (by omega)
                  exact haux options.val.length 0 (by simp) (by simp)
                have hopt_ok : ∀ p ∈ ovInst ++ areas.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
                  intro p hp
                  rcases List.mem_append.mp hp with ho | ha
                  · cases fixed.overload <;> simp [ovInst, ovOf] at ho <;> (subst ho; decide)
                  · have h := ha1_ok p ha; exact ⟨h.1, h.2.1, h.2.2.2⟩
                obtain ⟨_, _, _, _, -, hconf, hpads⟩ :=
                  conforms_of_encoded_areas fixed sname file options values out' len.val
                    (by omega) (by omega) (by omega)
                    ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
                    (ovInst ++ areas.1) areas.2.1 areas.2.2 (len.val - alen.val)
                    (by rw [hopt3, hopt2, List.append_assoc]; rfl)
                    hopt_ok hf3 hfile_none hs3 hsname_none h52_opt hcollect_all
                have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
                exact ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads,
                  fun hnone => absurd hnone hov_ne⟩

theorem encode_message_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message fixed sname file options values out = ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (∀ d : Dhcp.Dest, 20 ≤ d.ipHeaderLength → d.ipHeaderLength ≤ 60 → d.ipHeaderLength % 4 = 0 →
      lim + d.ipHeaderLength + 8 ≤ 65535 → Dhcp.DatagramSizeOk b d) ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  have h := encode_message_padded_sound fixed sname file options values 0#usize out out' len hok
  obtain ⟨hl, h240, -, hlim, hval, hconf, heok, hpads, hdirect⟩ := h
  refine ⟨hl, h240, hlim, hval, hconf, heok, hpads, ?_, hdirect⟩
  intro d h20 h60 h4 htot
  have hblen : ((out'.val.take len.val).map ofW).length = len.val := by
    simp [List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
  exact ⟨h20, h60, h4, by omega⟩

end DhcpEncode
