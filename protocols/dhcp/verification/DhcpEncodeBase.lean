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

private theorem headerIs_of_agree28 (h : dhcp.Header) (l1 l2 : List U8)
    (hl1 : 28 ≤ l1.length) (hl2 : 28 ≤ l2.length)
    (hagree : ∀ j (_ : j < 28), l1[j]! = l2[j]!) (hh : HeaderIs l2 h) :
    HeaderIs l1 h := by
  have hget : ∀ j (_ : j < 28), l1.getD j 0#u8 = l2.getD j 0#u8 := by
    intro j hj
    rw [getD_eq l1 j (by omega), getD_eq l2 j (by omega),
      ← getElem!_pos l1 j (by omega), ← getElem!_pos l2 j (by omega)]
    exact hagree j hj
  have hw16 : ∀ p, p + 2 ≤ 28 → w16 l1 p = w16 l2 p := by
    intro p hp; unfold w16; rw [hget p (by omega), hget (p + 1) (by omega)]
  have hw32 : ∀ p, p + 4 ≤ 28 → w32 l1 p = w32 l2 p := by
    intro p hp; unfold w32; rw [hw16 p (by omega), hw16 (p + 2) (by omega)]
  exact ⟨by rw [hget 0 (by omega)]; exact hh.op,
    by rw [hget 1 (by omega)]; exact hh.htype,
    by rw [hget 2 (by omega)]; exact hh.hlen,
    by rw [hget 3 (by omega)]; exact hh.hops,
    by rw [hw32 4 (by omega)]; exact hh.xid,
    by rw [hw16 8 (by omega)]; exact hh.secs,
    by rw [hw16 10 (by omega)]; exact hh.flags,
    by rw [hw32 12 (by omega)]; exact hh.ciaddr,
    by rw [hw32 16 (by omega)]; exact hh.yiaddr,
    by rw [hw32 20 (by omega)]; exact hh.siaddr,
    by rw [hw32 24 (by omega)]; exact hh.giaddr⟩

private theorem write_header_prefix28 (hdr : dhcp.Header) (out : Slice U8)
    (hlen : 240 ≤ out.val.length) :
    ∃ o11,
      (do
        let out1 ← Slice.update out 0#usize hdr.op
        let out2 ← Slice.update out1 1#usize hdr.htype
        let out3 ← Slice.update out2 2#usize hdr.hlen
        let out4 ← Slice.update out3 3#usize hdr.hops
        let out5 ← dhcp.write_be32 out4 4#usize hdr.xid
        let out6 ← dhcp.write_be16 out5 8#usize hdr.secs
        let out7 ← dhcp.write_be16 out6 10#usize hdr.flags
        let out8 ← dhcp.write_be32 out7 12#usize hdr.ciaddr
        let out9 ← dhcp.write_be32 out8 16#usize hdr.yiaddr
        let out10 ← dhcp.write_be32 out9 20#usize hdr.siaddr
        dhcp.write_be32 out10 24#usize hdr.giaddr) = ok o11 ∧
      o11.val.length = out.val.length ∧
      HeaderIs o11.val hdr ∧
      (∀ j (_ : j < out.val.length), 28 ≤ j → o11.val[j]! = out.val[j]!) := by
  obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out 0#usize hdr.op (by simp; omega)
  have hl1 : o1.val.length = out.val.length := by rw [ho1v, List.length_set]
  obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 1#usize hdr.htype (by simp; omega)
  have hl2 : o2.val.length = out.val.length := by rw [ho2v, List.length_set, hl1]
  obtain ⟨o3, ho3, ho3v⟩ := slice_update_ok o2 2#usize hdr.hlen (by simp; omega)
  have hl3 : o3.val.length = out.val.length := by rw [ho3v, List.length_set, hl2]
  obtain ⟨o4, ho4, ho4v⟩ := slice_update_ok o3 3#usize hdr.hops (by simp; omega)
  have hl4 : o4.val.length = out.val.length := by rw [ho4v, List.length_set, hl3]
  obtain ⟨o5, ho5, hl5, hx0, hx1, hx2, hx3, hxp⟩ := write_be32_spec o4 4#usize hdr.xid (by simp; omega)
  obtain ⟨o6, ho6, hl6, hs0, hs1, hsp⟩ := write_be16_spec o5 8#usize hdr.secs (by simp; omega)
  obtain ⟨o7, ho7, hl7, hf0, hf1, hfp⟩ := write_be16_spec o6 10#usize hdr.flags (by simp; omega)
  obtain ⟨o8, ho8, hl8, hc0, hc1, hc2, hc3, hcp⟩ := write_be32_spec o7 12#usize hdr.ciaddr (by simp; omega)
  obtain ⟨o9, ho9, hl9, hy0, hy1, hy2, hy3, hyp⟩ := write_be32_spec o8 16#usize hdr.yiaddr (by simp; omega)
  obtain ⟨o10, ho10, hl10, hsi0, hsi1, hsi2, hsi3, hsip⟩ := write_be32_spec o9 20#usize hdr.siaddr (by simp; omega)
  obtain ⟨o11, ho11, hl11, hg0, hg1, hg2, hg3, hgp⟩ := write_be32_spec o10 24#usize hdr.giaddr (by simp; omega)
  have hl11' : o11.val.length = out.val.length := by omega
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
  have hset_ne : ∀ (l : List U8) (k j : Nat) (v : U8), j < l.length → j ≠ k →
      (l.set k v)[j]! = l[j]! := by
    intro l k j v hj hne
    rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne.symm,
      ← getElem!_pos l j hj]
  have hset_self : ∀ (l : List U8) (k j : Nat) (v : U8), k < l.length → j = k →
      (l.set k v)[j]! = v := by
    intro l k j v hk heq; subst heq
    rw [getElem!_pos _ j (by rw [List.length_set]; exact hk), List.getElem_set_self]
  refine ⟨o11, by simp only [ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, bind_ok],
    hl11', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_eq _ 0 (by omega), ← getElem!_pos _ _ (by omega), hpre11 0 (by omega),
        ho4v, hset_ne o3.val (3#usize).val 0 hdr.hops (by omega) (by decide),
        ho3v, hset_ne o2.val (2#usize).val 0 hdr.hlen (by omega) (by decide),
        ho2v, hset_ne o1.val (1#usize).val 0 hdr.htype (by omega) (by decide),
        ho1v, hset_self out.val (0#usize).val 0 hdr.op (by simp; omega) rfl]
    · rw [getD_eq _ 1 (by omega), ← getElem!_pos _ _ (by omega), hpre11 1 (by omega),
        ho4v, hset_ne o3.val (3#usize).val 1 hdr.hops (by omega) (by decide),
        ho3v, hset_ne o2.val (2#usize).val 1 hdr.hlen (by omega) (by decide),
        ho2v, hset_self o1.val (1#usize).val 1 hdr.htype (by simp; omega) rfl]
    · rw [getD_eq _ 2 (by omega), ← getElem!_pos _ _ (by omega), hpre11 2 (by omega),
        ho4v, hset_ne o3.val (3#usize).val 2 hdr.hops (by omega) (by decide),
        ho3v, hset_self o2.val (2#usize).val 2 hdr.hlen (by simp; omega) rfl]
    · rw [getD_eq _ 3 (by omega), ← getElem!_pos _ _ (by omega), hpre11 3 (by omega),
        ho4v, hset_self o3.val (3#usize).val 3 hdr.hops (by simp; omega) rfl]
    · symm; apply w32_of_bytes _ 4 _ (by omega)
      · rw [hpre4_8 4 (by omega)]; exact hx0
      · rw [hpre4_8 5 (by omega)]; exact hx1
      · rw [hpre4_8 6 (by omega)]; exact hx2
      · rw [hpre4_8 7 (by omega)]; exact hx3
    · symm; apply w16_of_bytes _ 8 _ (by omega)
      · rw [hpre8_10 8 (by omega)]; exact hs0
      · rw [hpre8_10 9 (by omega)]; exact hs1
    · symm; apply w16_of_bytes _ 10 _ (by omega)
      · rw [hpre10_12 10 (by omega)]; exact hf0
      · rw [hpre10_12 11 (by omega)]; exact hf1
    · symm; apply w32_of_bytes _ 12 _ (by omega)
      · rw [hpre12_16 12 (by omega)]; exact hc0
      · rw [hpre12_16 13 (by omega)]; exact hc1
      · rw [hpre12_16 14 (by omega)]; exact hc2
      · rw [hpre12_16 15 (by omega)]; exact hc3
    · symm; apply w32_of_bytes _ 16 _ (by omega)
      · rw [hpre16_20 16 (by omega)]; exact hy0
      · rw [hpre16_20 17 (by omega)]; exact hy1
      · rw [hpre16_20 18 (by omega)]; exact hy2
      · rw [hpre16_20 19 (by omega)]; exact hy3
    · symm; apply w32_of_bytes _ 20 _ (by omega)
      · rw [hpre20_24 20 (by omega)]; exact hsi0
      · rw [hpre20_24 21 (by omega)]; exact hsi1
      · rw [hpre20_24 22 (by omega)]; exact hsi2
      · rw [hpre20_24 23 (by omega)]; exact hsi3
    · symm; apply w32_of_bytes _ 24 _ (by omega)
      · exact hg0
      · exact hg1
      · exact hg2
      · exact hg3
  · intro j hj hge
    rw [hgp j (by omega) (by simp; omega), hsip j (by omega) (by simp; omega),
      hyp j (by omega) (by simp; omega), hcp j (by omega) (by simp; omega),
      hfp j (by omega) (by simp; omega) (by simp; omega),
      hsp j (by omega) (by simp; omega) (by simp; omega),
      hxp j (by omega) (by simp; omega),
      ho4v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp; omega),
      ← getElem!_pos _ _ (by omega), ho3v, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (by simp; omega), ← getElem!_pos _ _ (by omega), ho2v,
      getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by simp; omega),
      ← getElem!_pos _ _ (by omega), ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (by simp; omega), ← getElem!_pos out.val j hj]

private theorem write_cookie_step (o14 : Slice U8) (hlen : 240 ≤ o14.val.length) :
    ∃ o18,
      (do
        let out15 ← Slice.update o14 dhcp.OPTIONS_AT 99#u8
        let i ← dhcp.OPTIONS_AT + 1#usize
        let out16 ← Slice.update out15 i 130#u8
        let i1 ← dhcp.OPTIONS_AT + 2#usize
        let out17 ← Slice.update out16 i1 83#u8
        let i2 ← dhcp.OPTIONS_AT + 3#usize
        Slice.update out17 i2 99#u8) = ok o18 ∧
      o18.val.length = o14.val.length ∧
      o18.val.slice 236 240 = [99#u8, 130#u8, 83#u8, 99#u8] ∧
      (∀ p q, q ≤ 236 → o18.val.slice p q = o14.val.slice p q) ∧
      (∀ j (_ : j < o14.val.length), j < 236 ∨ 240 ≤ j → o18.val[j]! = o14.val[j]!) := by
  have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  obtain ⟨o15, ho15, ho15v⟩ := slice_update_ok o14 dhcp.OPTIONS_AT 99#u8 (by omega)
  obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 1#usize) (by rw [hop_at]; scalar_tac))
  obtain ⟨c2, hc2, hc2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 2#usize) (by rw [hop_at]; scalar_tac))
  obtain ⟨c3, hc3, hc3v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT) (y := 3#usize) (by rw [hop_at]; scalar_tac))
  have hc1v' : c1.val = 237 := by have h1 : c1.val = dhcp.OPTIONS_AT.val + 1 := hc1v; omega
  have hc2v' : c2.val = 238 := by have h1 : c2.val = dhcp.OPTIONS_AT.val + 2 := hc2v; omega
  have hc3v' : c3.val = 239 := by have h1 : c3.val = dhcp.OPTIONS_AT.val + 3 := hc3v; omega
  have hl15 : o15.val.length = o14.val.length := by rw [ho15v, List.length_set]
  obtain ⟨o16, ho16, ho16v⟩ := slice_update_ok o15 c1 130#u8 (by omega)
  have hl16 : o16.val.length = o14.val.length := by rw [ho16v, List.length_set, hl15]
  obtain ⟨o17, ho17, ho17v⟩ := slice_update_ok o16 c2 83#u8 (by omega)
  have hl17 : o17.val.length = o14.val.length := by rw [ho17v, List.length_set, hl16]
  obtain ⟨o18, ho18, ho18v⟩ := slice_update_ok o17 c3 99#u8 (by omega)
  have hl18 : o18.val.length = o14.val.length := by rw [ho18v, List.length_set, hl17]
  have hset_ne : ∀ (l : List U8) (k j : Nat) (v : U8), j < l.length → j ≠ k →
      (l.set k v)[j]! = l[j]! := by
    intro l k j v hj hne
    rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne.symm,
      ← getElem!_pos l j hj]
  have hset_self : ∀ (l : List U8) (k j : Nat) (v : U8), k < l.length → j = k →
      (l.set k v)[j]! = v := by
    intro l k j v hk heq; subst heq
    rw [getElem!_pos _ j (by rw [List.length_set]; exact hk), List.getElem_set_self]
  refine ⟨o18, by simp only [ho15, hc1, ho16, hc2, ho17, hc3, ho18, bind_ok], hl18, ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · rw [DhcpValues.slice_length _ _ _ (by omega)]; simp
    · intro j hj1 hj2
      simp only [List.length_cons, List.length_nil] at hj2
      simp only [List.slice, List.getElem_take, List.getElem_drop]
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [Nat.add_zero]
        rw [← getElem!_pos o18.val 236 (by omega),
          ho18v, hset_ne _ _ _ _ (by omega) (by omega),
          ho17v, hset_ne _ _ _ _ (by omega) (by omega),
          ho16v, hset_ne _ _ _ _ (by omega) (by omega),
          ho15v, hset_self _ _ _ _ (by omega) hop_at.symm]; rfl
      · simp only [Nat.reduceAdd]
        rw [← getElem!_pos o18.val 237 (by omega),
          ho18v, hset_ne _ _ _ _ (by omega) (by omega),
          ho17v, hset_ne _ _ _ _ (by omega) (by omega),
          ho16v, hset_self _ _ _ _ (by omega) hc1v'.symm]; rfl
      · simp only [Nat.reduceAdd]
        rw [← getElem!_pos o18.val 238 (by omega),
          ho18v, hset_ne _ _ _ _ (by omega) (by omega),
          ho17v, hset_self _ _ _ _ (by omega) hc2v'.symm]; rfl
      · simp only [Nat.reduceAdd]
        rw [← getElem!_pos o18.val 239 (by omega),
          ho18v, hset_self _ _ _ _ (by omega) hc3v'.symm]; rfl
  · intro p q hq
    rw [ho18v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho17v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho16v, set_preserves_slice_left _ _ _ _ _ (by omega),
      ho15v, set_preserves_slice_left _ _ _ _ _ (by omega)]
  · intro j hj hcond
    rw [ho18v, hset_ne _ _ _ _ (by omega) (by omega),
      ho17v, hset_ne _ _ _ _ (by omega) (by omega),
      ho16v, hset_ne _ _ _ _ (by omega) (by omega),
      ho15v, hset_ne _ _ _ _ (by omega) (by omega)]

theorem write_header_bytes_spec (fixed : dhcp.Fixed) (sname file out : Slice U8)
    (hlen : 240 ≤ out.val.length)
    (hsname : Dhcp.usesSname (ovOf fixed.overload) = false → sname.val.length ≤ 63)
    (hfile : Dhcp.usesFile (ovOf fixed.overload) = false → file.val.length ≤ 127) :
    ∃ out', dhcp.write_header_bytes fixed sname file out = ok out' ∧
      out'.val.length = out.val.length ∧
      HeaderWritten fixed sname file out'.val ∧
      (∀ j (_ : j < out.val.length), 240 ≤ j → out'.val[j]! = out.val[j]!) := by
  obtain ⟨o11, ho11_eval, hl11', hhdr11, hpres11⟩ := write_header_prefix28 fixed.header out hlen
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
  obtain ⟨o18, hck_eval, hl18, hck_slice, hck_pre_sl, hck_pres⟩ := write_cookie_step o14 (by omega)
  have heval : dhcp.write_header_bytes fixed sname file out = ok o18 := by
    unfold dhcp.write_header_bytes
    obtain ⟨o1, ho1, hrest⟩ := bind_eq_ok ho11_eval
    obtain ⟨o2, ho2, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o3, ho3, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o4, ho4, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o5, ho5, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o6, ho6, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o7, ho7, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o8, ho8, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o9, ho9, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o10, ho10, ho11⟩ := bind_eq_ok hrest
    rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok, ho5, bind_ok,
      ho6, bind_ok, ho7, bind_ok, ho8, bind_ok, ho9, bind_ok, ho10, bind_ok, ho11, bind_ok]
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut hmut1 ho13 ho14 ⊢
    simp [hmut, lift, hcopy, ← ho12_eq, hmut1, hs4, overload_sname_spec,
      ← ho12z_eq, ho13, overload_file_spec, ho14, hck_eval]
  rw [heval]
  have htake_eq : ∀ (l1 l2 : List U8) (k j : Nat), j < k → (hl1 : j < l1.length) → (hl2 : j < l2.length) →
      l1.take k = l2.take k → l1[j]'hl1 = l2[j]'hl2 := by
    intro l1 l2 k j hjk hl1 hl2 htk
    have := congrArg (fun l => l[j]?) htk
    rw [List.getElem?_take_of_lt hjk, List.getElem?_take_of_lt hjk,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.some.injEq] at this
    exact this
  have hpre28 : ∀ j (_ : j < 28), o18.val[j]! = o11.val[j]! := by
    intro j hj
    have h18 : o18.val[j]! = o14.val[j]! := hck_pres j (by omega) (Or.inl (by omega))
    have h14 : o14.val[j]! = o13.val[j]! := by
      rw [getElem!_pos o14.val j (by omega), getElem!_pos o13.val j (by omega)]
      exact htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
    have h13 : o13.val[j]! = o12z.val[j]! := by
      rw [getElem!_pos o13.val j (by omega), getElem!_pos o12z.val j (by omega)]
      exact htake_eq o13.val o12z.val 44 j (by omega) (by omega) (by omega) ho13_pre
    rw [h18, h14, h13, ho12zv,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o12.val j (by omega), ho12v,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o11.val j (by omega)]
  refine ⟨o18, rfl, by omega, ⟨by omega, ?_, ?_, ?_, ?_, hck_slice⟩, ?_⟩
  · exact headerIs_of_agree28 fixed.header o18.val o11.val (by omega) (by omega) hpre28 hhdr11
  · -- chaddr
    rw [hck_pre_sl 28 44 (by omega)]
    have h1 : o14.val.slice 28 44 = o12.val.slice 28 44 := by
      apply slice_eq_of_getElem _ _ 28 44 (by omega) (by omega)
      intro j hj1 hj2
      have ha : o14.val[j]'(by omega) = o13.val[j]'(by omega) :=
        htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
      have hb : o13.val[j]'(by omega) = o12z.val[j]'(by omega) :=
        htake_eq o13.val o12z.val 44 j (by omega) (by omega) (by omega) ho13_pre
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
    rw [hck_pre_sl 44 108 (by omega)]
    have h1 : o14.val.slice 44 108 = o13.val.slice 44 108 := by
      apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
      intro j hj1 hj2
      exact htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
    rw [h1]; exact ho13_sn hsf
  · -- file_text
    intro hov
    have hff : Dhcp.usesFile (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [hck_pre_sl 108 236 (by omega)]
    exact ho14_fi hff
  · -- tail preserved for j ≥ 240
    intro j hj hge
    have h18 : o18.val[j]! = o14.val[j]! := hck_pres j (by omega) (Or.inr hge)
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
      have heq : 236 + (j - (44 + 192)) = j := by omega
      simp only [heq]
      rw [← getElem!_pos o12.val j (by omega)]
    have h12 : o12.val[j]! = o11.val[j]! := by
      rw [ho12v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega)]
      simp only [List.length_append, List.length_take, fixed.chaddr.property,
        Nat.min_eq_left (by omega : 28 ≤ o11.val.length), List.getElem_drop]
      have heq : 44 + (j - (28 + (16#usize : Usize).val)) = j := by
        change 44 + (j - (28 + 16)) = j; omega
      simp only [heq]
      rw [← getElem!_pos o11.val j (by omega)]
    rw [h18, h14, h13, h12z, h12, hpres11 j hj (by omega)]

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


end DhcpEncode
