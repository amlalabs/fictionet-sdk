import DhcpOptionKind
import DhcpDecode
import DhcpDerived

/-! # Soundness of the DHCP message encoder and reply option ordering

Proves the pure `#![no_std]` wire encoder (`write_fixed`, `validate_options`,
`emit_direct`, `emit_allocated`, `encode_message_padded`, `encode_message`)
and reply option ordering (`order_reply_options`) in `crates/protocols/dhcp/src/dhcp.rs`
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


namespace DhcpEncodeBaseInternal
theorem copy_text_field_step (buf txt : Slice U8) (start : Usize) (fieldEnd : Nat)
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


end DhcpEncodeBaseInternal
open DhcpEncodeBaseInternal

namespace DhcpEncodeBaseInternal
theorem headerIs_of_agree28 (h : dhcp.Header) (l1 l2 : List U8)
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


end DhcpEncodeBaseInternal

namespace DhcpEncodeBaseInternal
theorem write_header_prefix28 (hdr : dhcp.Header) (out : Slice U8)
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


end DhcpEncodeBaseInternal

namespace DhcpEncodeBaseInternal
theorem write_cookie_step (o14 : Slice U8) (hlen : 240 ≤ o14.val.length) :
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
  have hop_at : dhcp.OPTIONS_AT.val = 236 := DhcpRead.options_val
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


end DhcpEncodeBaseInternal

/-- Minimum wire cost (tag + length + data) for an option value of length `n`. -/
def minTlvCost (n : Nat) : Nat :=
  if n = 0 then 2 else n + 2 * ((n - 1) / 255 + 1)

theorem usize_max_ge_2_32 : 2 ^ 32 - 1 ≤ Usize.max := by
  scalar_tac

theorem minTlvCost_ge (n : Nat) : n ≤ minTlvCost n := by
  unfold minTlvCost
  split <;> omega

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

theorem find?_take_succ_ne {α : Type _} (l : List α) (p : α → Bool) (i : Nat)
    (hi : i < l.length) (hp : p l[i] = false) :
    (l.take (i + 1)).find? p = (l.take i).find? p := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append]
  cases (l.take i).find? p with
  | some x => rfl
  | none => simp [hp]

theorem find?_take_succ_eq {α : Type _} (l : List α) (p : α → Bool) (i : Nat)
    (hi : i < l.length) (hnone : (l.take i).find? p = none) (hp : p l[i] = true) :
    (l.take (i + 1)).find? p = some l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append, hnone]
  simp [hp]

theorem find?_take_none_of_nodup (options : Slice dhcp.OptionEntry) (i : Nat)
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

end DhcpEncode
