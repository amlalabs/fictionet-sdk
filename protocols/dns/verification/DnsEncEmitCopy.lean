import DnsEncEmitDefs
import PzBe

/-! # Writing a piece whole into `out`

The translated `copy_part` and `copy_fixed` write a part that fits in `out`
after `written` whole, and report it complete. These lemmas give the
result of each: the octets written, and `out`'s length kept. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

open DnsEncWalk

/-! ## Octets and numbers -/

theorem ofW_toNat (x : U8) : (UInt8.ofBitVec x.bv).toNat = x.val := rfl

theorem ofW_eq (x : U8) : UInt8.ofBitVec x.bv = x.val.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [ofW_toNat]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  have : x.val < 256 := by scalar_tac
  omega

/-- The spec's two-octet encoding of `v`. -/
theorem beBytes_two_eq (v : Nat) :
    Dns.beBytes 2 v = [((v / 256) % 256).toUInt8, (v % 256).toUInt8] := by
  simp [Dns.beBytes]

/-- The spec's four-octet encoding of `v`. -/
theorem beBytes_four_eq (v : Nat) :
    Dns.beBytes 4 v = [((v / 256 / 256 / 256) % 256).toUInt8, ((v / 256 / 256) % 256).toUInt8,
      ((v / 256) % 256).toUInt8, (v % 256).toUInt8] := by
  simp [Dns.beBytes, Nat.div_div_eq_div_mul]

/-- Two translated octets are the spec's two-octet encoding of `v`. -/
theorem wire_two (a b : U8) (v : Nat) (hv : v < 65536) (ha : a.val = v / 256)
    (hb : b.val = v % 256) :
    [a, b].map (fun x : U8 => UInt8.ofBitVec x.bv) = Dns.beBytes 2 v := by
  rw [beBytes_two_eq]
  have h1 : v / 256 % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
  simp only [List.map_cons, List.map_nil, ofW_eq, ha, hb, h1]

/-- Four translated octets are the spec's four-octet encoding of `v`. -/
theorem wire_four (a b c d : U8) (v : Nat) (hv : v < 2 ^ 32) (ha : a.val = v / 256 / 256 / 256)
    (hb : b.val = v / 256 / 256 % 256) (hc : c.val = v / 256 % 256) (hd : d.val = v % 256) :
    [a, b, c, d].map (fun x : U8 => UInt8.ofBitVec x.bv) = Dns.beBytes 4 v := by
  rw [beBytes_four_eq]
  have h1 : v / 256 / 256 / 256 % 256 = v / 256 / 256 / 256 := Nat.mod_eq_of_lt (by omega)
  simp only [List.map_cons, List.map_nil, ofW_eq, ha, hb, hc, hd, h1]

/-- The two octets `to_be_bytes` gives for a 16-bit number. -/
theorem be16_octets (x : Std.U16) :
    ∃ a b : U8, (core.num.U16.to_be_bytes x).val = [a, b] ∧ a.val = x.val / 256 ∧
      b.val = x.val % 256 := by
  have hv := (core.num.U16.to_be_bytes x).property
  match hl : (core.num.U16.to_be_bytes x).val, hv with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have hback := Pz.be16_from_to x
    have hmk : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [a, b] :=
      Std.Array.ext _ _ (by simp [hl])
    rw [hmk] at hback
    have hval := Pz.be16_val a b
    rw [hback] at hval
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    omega

/-- The four octets `to_be_bytes` gives for a 32-bit number. -/
theorem be32_octets (x : Std.U32) :
    ∃ a b c d : U8, (core.num.U32.to_be_bytes x).val = [a, b, c, d] ∧
      a.val = x.val / 256 / 256 / 256 ∧ b.val = x.val / 256 / 256 % 256 ∧
      c.val = x.val / 256 % 256 ∧ d.val = x.val % 256 := by
  have hv := (core.num.U32.to_be_bytes x).property
  match hl : (core.num.U32.to_be_bytes x).val, hv with
  | [a, b, c, d], _ =>
    refine ⟨a, b, c, d, rfl, ?_⟩
    have hback := Pz.be32_from_to x
    have hmk : core.num.U32.to_be_bytes x = Std.Array.make 4#usize [a, b, c, d] :=
      Std.Array.ext _ _ (by simp [hl])
    rw [hmk] at hback
    have hval := Pz.be32_val a b c d
    rw [hback] at hval
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    have hc : c.val < 256 := by scalar_tac
    have hd : d.val < 256 := by scalar_tac
    omega

/-! ## Indexing a small array -/

theorem index_usize_of {n : Usize} (v : Std.Array U8 n) (i : Usize) (x : U8)
    (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  simp [Array.index_usize, Array.getElem?_Usize_eq, h]

/-! ## Saturating arithmetic on `Usize` -/

theorem sat_add_eq (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [Library.usize_sat_add_val]
  exact Nat.min_eq_right h

theorem sat_sub_eq (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

/-! ## Slices: ranges, writes, and the spec's octets -/

/-- Translated octets as the spec's octets. -/
theorem spec_val (bytes : Slice U8) :
    spec bytes = bytes.val.map (fun b : U8 => UInt8.ofBitVec b.bv) := rfl

/-- A write of `d` at `a` into a list, as the list `take`, `d` and `drop`. -/
theorem setSlice_eq (l d : List U8) (a : Nat) (h : a + d.length ≤ l.length) :
    l.setSlice! a d = l.take a ++ d ++ l.drop (a + d.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega)]
  simp only [List.take_of_length_le (show d.length ≤ d.length from le_refl _)]

theorem setSlice_length (l d : List U8) (a : Nat) :
    (l.setSlice! a d).length = l.length :=
  List.length_setSlice! l a d

/-- A write of `d` at `a` into a list, as the spec's octets. -/
theorem map_setSlice {β : Type} (f : U8 → β) (l d : List U8) (a : Nat)
    (h : a + d.length ≤ l.length) :
    (l.setSlice! a d).map f = (l.map f).take a ++ d.map f ++ (l.map f).drop (a + d.length) := by
  rw [setSlice_eq l d a h]
  simp [List.map_take, List.map_drop]

/-- A `Slice` range read: the subslice `[a, b)` when it lies in `s`. -/
theorem get_range (s : Slice U8) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.length) :
    ∃ sub : Slice U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := a, «end» := b } = ok (some sub) ∧
      sub.val = (s.val.drop a.val).take (b.val - a.val) := by
  have h' : a ≤ b ∧ b.val ≤ s.length := ⟨by rw [UScalar.le_equiv]; exact h.1, h.2⟩
  refine ⟨Slice.from (s.val.slice a.val b.val) (by scalar_tac), ?_, ?_⟩
  swap
  · rw [Slice.from_val]
    simp [List.slice]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, h', and_self,
    ↓reduceIte]

/-- A `Slice` range write: the subslice `[a, b)` for writing, and the write
back of a slice of the same length. -/
theorem get_mut_range (s : Slice U8) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.length) :
    ∃ (sub : Slice U8) (back : Option (Slice U8) → Slice U8),
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
          { start := a, «end» := b } = ok (some sub, back) ∧
      sub.length = b.val - a.val ∧
      ∀ t : Slice U8, t.length = b.val - a.val →
        (back (some t)).val = s.val.setSlice! a.val t.val := by
  have h' : a ≤ b ∧ b.val ≤ s.length := ⟨by rw [UScalar.le_equiv]; exact h.1, h.2⟩
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, h', and_self, ↓reduceIte]
  refine ⟨_, _, rfl, ?_, fun t ht => ?_⟩
  · have hb : b.val ≤ s.val.length := h.2
    have ha : a.val ≤ b.val := h.1
    simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    omega
  · simp only [ht, ↓reduceDIte]
    rw [Slice.from_val, List.setSlice!]

theorem copy_from_slice_ok (s0 s1 : Slice U8) (h : s0.length = s1.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1 = ok s1 := by
  unfold core.slice.Slice.copy_from_slice
  have hl : s0.len = s1.len := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using h)
  simp only [hl, ↓reduceIte]

/-- A pair bound from `ok` is the body at its components. -/
theorem bind_pair_ok {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b : Result γ) = f x y := by
  simp only [bind_ok]
  rfl

/-! ## `copy_part` and `copy_fixed` on a part that fits -/

/-- `copy_part` writes a part that fits after `written`, whole, and reports
it complete. -/
theorem copy_part_fit (part out : Slice U8) (written : Usize)
    (h : written.val + part.length ≤ out.length) :
    ∃ (n : Usize) (out' : Slice U8), n.val = part.length ∧
      dns_message.copy_part part 0#usize out written = ok ((n, true), out') ∧
      out'.val = out.val.setSlice! written.val part.val ∧ out'.length = out.length := by
  have h2 : written.val + part.val.length ≤ out.val.length := h
  have hsa : (core.num.Usize.saturating_sub (Slice.len out) written).val =
      out.val.length - written.val := by
    rw [sat_sub_eq, Slice.len_val]
  have hsb : (core.num.Usize.saturating_sub (Slice.len part) 0#usize).val = part.val.length := by
    rw [sat_sub_eq, Slice.len_val]; simp
  have hmin : core.cmp.impls.OrdUsize.min
      (core.num.Usize.saturating_sub (Slice.len part) 0#usize)
      (core.num.Usize.saturating_sub (Slice.len out) written) = Slice.len part := by
    apply UScalar.eq_of_val_eq
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> rename_i h1 <;> simp only [UScalar.lt_equiv] at h1 <;> simp only [hsa, hsb, Slice.len_val]
    all_goals omega
  have hend : core.num.Usize.saturating_add 0#usize (Slice.len part) = Slice.len part := by
    apply UScalar.eq_of_val_eq
    rw [sat_add_eq _ _ (by scalar_tac), Slice.len_val]
    simp
  have hob : (core.num.Usize.saturating_add written (Slice.len part)).val =
      written.val + part.length := by
    rw [sat_add_eq _ _ (by scalar_tac), Slice.len_val]
  obtain ⟨sub, hget, hsubv⟩ := get_range part 0#usize (Slice.len part)
    (by simp)
  have hsl : sub.length = part.length := by
    rw [Slice.length, hsubv]; simp
  have hsub : sub.val = part.val := by
    rw [hsubv]; simp
  obtain ⟨sub2, back, hgm, hsub2l, hback⟩ := get_mut_range out written
    (core.num.Usize.saturating_add written (Slice.len part))
    ⟨by rw [hob]; omega, by rw [hob]; omega⟩
  have hl2 : sub2.length = sub.length := by
    rw [hsub2l, hob, hsl]; omega
  have hback' : (back (some sub)).val = out.val.setSlice! written.val part.val := by
    rw [hback sub (by rw [hob, hsl] at *; omega), hsub]
  unfold dns_message.copy_part
  simp only [lift, bind_ok, hmin, hend]
  rw [hget]
  simp only [bind_ok]
  rw [hgm]
  refine ⟨Slice.len part, back (some sub), Slice.len_val part, ?_, hback', ?_⟩
  · rw [bind_pair_ok]
    simp only [bind_ok, copy_from_slice_ok sub2 sub hl2]
    simp
  · simp only [Slice.length, hback']
    exact setSlice_length _ _ _

/-- `copy_fixed` writes `N` octets that fit after `written`, whole, and
reports them complete. -/
theorem copy_fixed_fit {N : Usize} (part : Std.Array U8 N) (out : Slice U8) (written : Usize)
    (h : written.val + N.val ≤ out.length) :
    ∃ (out' : Slice U8), dns_message.copy_fixed part 0#usize out written = ok ((N, true), out') ∧
      out'.val = out.val.setSlice! written.val part.val ∧ out'.length = out.length := by
  have hmax := Slice.length_ineq out
  have h' : written.val + N.val ≤ out.val.length := h
  have hob : (core.num.Usize.saturating_add written N).val = written.val + N.val :=
    sat_add_eq _ _ (by omega)
  obtain ⟨sub, back, hgm, hsl, hback⟩ := get_mut_range out written
    (core.num.Usize.saturating_add written N)
    ⟨by rw [hob]; omega, by rw [hob]; omega⟩
  have hsl' : sub.length = N.val := by rw [hsl, hob]; omega
  have hsN : Slice.len sub = N := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl'])
  have hta : (Array.to_slice part).length = N.val := by
    rw [Slice.length, Array.val_to_slice]
    exact part.length_eq
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub (Array.to_slice part)
      = ok (Array.to_slice part) := copy_from_slice_ok _ _ (by rw [hta, hsl'])
  have hbk := hback (Array.to_slice part) (by rw [hta, hob]; omega)
  rw [Array.val_to_slice] at hbk
  unfold dns_message.copy_fixed
  simp only [lift, bind_ok, ↓reduceIte]
  rw [hgm]
  refine ⟨back (some (Array.to_slice part)), ?_, hbk, ?_⟩
  · rw [bind_pair_ok]
    simp only [hsN, ↓reduceIte, hcopy, bind_ok]
  · simp only [Slice.length, hbk]
    exact setSlice_length _ _ _

theorem take_setSlice (l d : List U8) (a : Nat) : (l.setSlice! a d).take a = l.take a := by
  simp only [List.setSlice!, List.append_assoc]
  by_cases ha : a ≤ l.length
  · rw [List.take_append_of_le_length (by simp; omega)]
    simp
  · have h0 : min d.length (l.length - a) = 0 := by omega
    rw [h0]
    simp only [List.take_zero, List.nil_append, Nat.add_zero]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil,
      List.take_of_length_le (show l.length ≤ a by omega), List.take_of_length_le (show l.length ≤ a by omega)]

/-- What a range write of a slice gives back: the slice's length, the
octets before the range. -/
theorem get_mut_gen (s : Slice U8) (a b : Usize) (o : Option (Slice U8))
    (back : Option (Slice U8) → Slice U8)
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = ok (o, back)) :
    ∀ x, (back x).length = s.length ∧ (back x).val.take a.val = s.val.take a.val := by
  unfold core.slice.Slice.get_mut at h
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some t =>
      dsimp only
      split
      · refine ⟨?_, ?_⟩
        · simp only [Slice.length, Slice.from_val]; exact List.length_setSlice! _ _ _
        · rw [Slice.from_val]; exact take_setSlice _ _ _
      · exact ⟨rfl, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x
    exact ⟨rfl, rfl⟩

/-- `copy_part` keeps the output's length and its octets before `written`. -/
theorem copy_part_gen (part : Slice U8) (at' : Usize) (out : Slice U8) (written : Usize)
    (r : Usize × Bool) (out1 : Slice U8)
    (h : dns_message.copy_part part at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.copy_part at h
  obtain ⟨i1, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨i3, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨tk, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨en, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨oe, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨⟨o1, back⟩, hgm, h⟩ := bind_inv _ _ _ h
  obtain ⟨out2, ho2, h⟩ := bind_inv _ _ _ h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hg := get_mut_gen out written _ o1 back hgm
  split at ho2
  · rw [ok.injEq] at ho2; rw [← ho2]; exact hg _
  · split at ho2
    · rw [ok.injEq] at ho2; rw [← ho2]; exact hg _
    · obtain ⟨t, -, ho2⟩ := bind_inv _ _ _ ho2
      rw [ok.injEq] at ho2; rw [← ho2]; exact hg _

/-- `copy_fixed` keeps the output's length and its octets before `written`. -/
theorem copy_fixed_gen {N : Usize} (part : Std.Array U8 N) (at' : Usize) (out : Slice U8)
    (written : Usize) (r : Usize × Bool) (out1 : Slice U8)
    (h : dns_message.copy_fixed part at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.copy_fixed at h
  split at h
  · obtain ⟨i, -, h⟩ := bind_inv _ _ _ h
    obtain ⟨⟨o, back⟩, hgm, h⟩ := bind_inv _ _ _ h
    have hg := get_mut_gen out written _ o back hgm
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨s, -, h⟩ := bind_inv _ _ _ h
      obtain ⟨hl, ht⟩ := copy_part_gen _ _ _ _ _ _ h
      obtain ⟨hl', ht'⟩ := hg none
      exact ⟨hl.trans hl', ht.trans ht'⟩
    · split at h
      · obtain ⟨s, -, h⟩ := bind_inv _ _ _ h
        obtain ⟨t1, -, h⟩ := bind_inv _ _ _ h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hg _
      · obtain ⟨s, -, h⟩ := bind_inv _ _ _ h
        obtain ⟨hl, ht⟩ := copy_part_gen _ _ _ _ _ _ h
        obtain ⟨hl', ht'⟩ := hg _
        exact ⟨hl.trans hl', ht.trans ht'⟩
  · obtain ⟨s, -, h⟩ := bind_inv _ _ _ h
    exact copy_part_gen _ _ _ _ _ _ h

theorem copy_part_complete (part out : Slice U8) (written tk : Usize) (out1 : Slice U8)
    (hw : written.val ≤ out.length)
    (h : dns_message.copy_part part 0#usize out written = ok ((tk, true), out1)) :
    written.val + part.length ≤ out.length := by
  unfold dns_message.copy_part at h
  obtain ⟨i1, hi1, h⟩ := bind_inv _ _ _ h
  obtain ⟨i3, hi3, h⟩ := bind_inv _ _ _ h
  obtain ⟨t, ht, h⟩ := bind_inv _ _ _ h
  obtain ⟨en, hen, h⟩ := bind_inv _ _ _ h
  obtain ⟨oe, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨⟨o1, back⟩, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨out2, -, h⟩ := bind_inv _ _ _ h
  simp only [lift, ok.injEq] at hi1 hi3 ht hen
  subst hi1 hi3 ht hen
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨-, hc⟩, -⟩ := h
  have hc0 : Slice.len part ≤
      core.num.Usize.saturating_add 0#usize (core.cmp.impls.OrdUsize.min
        (core.num.Usize.saturating_sub (Slice.len part) 0#usize)
        (core.num.Usize.saturating_sub (Slice.len out) written)) := by
    simpa using hc
  have hc' := (UScalar.le_equiv _ _).mp hc0
  rw [sat_val, ord_usize_min_val, sat_sub_eq, sat_sub_eq, Slice.len_val, Slice.len_val] at hc'
  simp only [Slice.length]
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0] at hc'
  have : out.val.length ≤ Usize.max := by scalar_tac
  simp only [Slice.length] at *
  omega

theorem copy_fixed_complete {N : Usize} (part : Std.Array U8 N) (out : Slice U8) (written tk : Usize)
    (out1 : Slice U8) (hw : written.val ≤ out.length)
    (h : dns_message.copy_fixed part 0#usize out written = ok ((tk, true), out1)) :
    written.val + N.val ≤ out.length := by
  have hpl : (Array.to_slice part).length = N.val := by
    rw [Slice.length, Array.val_to_slice]; exact part.length_eq
  unfold dns_message.copy_fixed at h
  simp only [↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := bind_inv _ _ _ h
  obtain ⟨⟨o, back⟩, hgm, h⟩ := bind_inv _ _ _ h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  simp only [lift, ok.injEq] at hi
  subst hi
  cases o with
  | none =>
    obtain ⟨sl, hsl, h⟩ := bind_inv _ _ _ h
    simp only [lift, ok.injEq] at hsl; subst hsl
    have := copy_part_complete _ _ written tk out1 (by rw [(get_mut_gen _ _ _ _ _ hgm none).1]; exact hw) h
    rw [hpl, (get_mut_gen _ _ _ _ _ hgm none).1] at this
    exact this
  | some t0 =>
    have hrange : written ≤ core.num.Usize.saturating_add written N ∧
        (core.num.Usize.saturating_add written N).val ≤ out.length := by
      unfold core.slice.Slice.get_mut at hgm
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at hgm
      split at hgm
      · rename_i hc; exact hc
      · simp at hgm
    have hto : t0.length = (core.num.Usize.saturating_add written N).val - written.val := by
      unfold core.slice.Slice.get_mut at hgm
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, hrange.1, hrange.2, and_self,
        ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at hgm
      rw [← hgm.1]
      simp [Slice.length, List.slice]
      have := hrange.1; scalar_tac
    split at h
    · rename_i heq; simp at heq
    rename_i to' heq
    simp only [Option.some.injEq] at heq
    subst heq
    split at h
    · rename_i hN
      have hNv : t0.length = N.val := by
        have := congrArg UScalar.val hN; rw [Slice.len_val] at this; exact this
      have h1 := (UScalar.le_equiv _ _).mp hrange.1
      have h2 := hrange.2
      omega
    · obtain ⟨sl, hsl, h⟩ := bind_inv _ _ _ h
      simp only [lift, ok.injEq] at hsl; subst hsl
      have hb := get_mut_gen _ _ _ _ _ hgm (some t0)
      have := copy_part_complete _ _ written tk out1 (by rw [hb.1]; exact hw) h
      rw [hpl, hb.1] at this
      exact this

end DnsEncEmit
