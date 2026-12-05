import DomainNamesProofs.Lemmas.Uri
import DomainNamesProofs.Lemmas.HostFacts

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameHost

set_option backward.isDefEq.respectTransparency false

theorem range_index (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s = ok part ∧
      part.val = (s.val.drop a.val).take (b.val - a.val) := by
  have hs := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    (α := U8) { start := a, «end» := b } s (by scalar_tac) (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s <;>
    simp_all
  rfl

theorem to_index (s : Slice U8) (b : Usize) (h : b.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := b } s = ok part ∧
      part.val = s.val.take b.val := by
  have hs := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    (α := U8) { «end» := b } s (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := b } s <;> simp_all

theorem from_index (s : Slice U8) (a : Usize) (h : a.val ≤ s.val.length) :
    ∃ part, core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := a } s = ok part ∧
      part.val = s.val.drop a.val := by
  have hs := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    (α := U8) { start := a } s (by scalar_tac)
  cases he : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := a } s <;> simp_all

theorem index_at (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  have hs := Slice.index_usize_spec s i h
  cases he : Slice.index_usize s i <;> simp_all

theorem add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  have hs := Usize.add_spec (x := a) (y := b) h
  cases he : a + b <;> simp_all

theorem add_one (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ c, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  have hs := Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac)
  cases he : a + 1#usize <;> simp_all

theorem add_two (a : Usize) (h : a.val + 2 ≤ Usize.max) :
    ∃ c, a + 2#usize = ok c ∧ c.val = a.val + 2 := by
  have hs := Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)
  cases he : a + 2#usize <;> simp_all

theorem sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c, a - b = ok c ∧ c.val = a.val - b.val := by
  have hs := Usize.sub_spec (x := a) (y := b) (by scalar_tac)
  cases he : a - b <;> simp_all

/-- The octet class each translated `Class` stands for. -/
theorem class_clone_spec (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.Class.Insts.CoreCloneClone.clone c = ok c := rfl

def classView : fictionet_proto_domain_names.Class → (Wire.Byte → Bool)
  | .Hex => DomainNames.hex
  | .Digit => DomainNames.digit
  | .Future => DomainNameHostFacts.future

theorem member_spec (b : U8) (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.member b c = ok (classView c b) := by
  cases c with
  | Hex => simp only [fictionet_proto_domain_names.member, classView, DomainNameUri.hex_spec]
  | Digit => simp only [fictionet_proto_domain_names.member, classView, DomainNameSyntax.digit_spec]
  | Future =>
    simp only [fictionet_proto_domain_names.member, classView, DomainNameUri.reg_name_character_spec, bind_ok,
      DomainNameHostFacts.future]
    have h : decide (b = 58#u8) = (b.val == 58) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    rw [h]

theorem all_in_loop_body_spec (s : Slice U8) (c : fictionet_proto_domain_names.Class) (i : Usize) :
    fictionet_proto_domain_names.all_in_loop.body s c i =
      if h : i.val < s.val.length then
        if classView c s.val[i.val] then do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.all_in_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, index_at s i h, bind_ok, member_spec]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem all_in_loop_spec (s : Slice U8) (c : fictionet_proto_domain_names.Class) (i : Usize)
    (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.all_in_loop s c i = ok ((s.val.drop i.val).all (classView c)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.all_in_loop, loop, all_in_loop_body_spec]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hv : classView c s.val[i.val] = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ := add_ok i 1#usize (by scalar_tac)
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.all_in_loop,
          ih (s.val.length - j.val) (by simp at hjv; omega) j (by simp at hjv; omega) rfl]
        simp at hjv
        rw [hjv]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz]

theorem all_in_spec (s : Slice U8) (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.all_in s c = ok (s.val.all (classView c)) := by
  simpa [fictionet_proto_domain_names.all_in] using all_in_loop_spec s c 0#usize (by simp)

theorem h16_spec (s : Slice U8) : fictionet_proto_domain_names.h16 s = ok (DomainNames.h16 s.val) := by
  unfold fictionet_proto_domain_names.h16
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · simp [h0, DomainNames.h16]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h1 : 1 ≤ s.val.length := by omega
    by_cases h4 : s.val.length ≤ 4
    · have hn : ¬ Slice.len s > 4#usize := by scalar_tac
      simp [hn, all_in_spec, classView, DomainNames.h16, h1, h4]
    · have hn : Slice.len s > 4#usize := by scalar_tac
      simp [hn, DomainNames.h16, h4]

theorem group_pieces_spec (s : Slice U8) (a b : Usize) (allow : Bool)
    (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    ∃ n, fictionet_proto_domain_names.group_pieces s a b allow = ok n ∧
      n.val = DomainNameHostFacts.groupPieces allow ((s.val.drop a.val).take (b.val - a.val)) := by
  obtain ⟨part, hp, hpv⟩ := range_index s a b h1 h2
  unfold fictionet_proto_domain_names.group_pieces
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hp, bind_ok, h16_spec,
    DomainNameSyntax.dotted_quad_spec .UriOctet _ DomainNameSyntax.quad_uri_spec,
    ← DomainNameSyntaxFacts.quad_ipv4, hpv,
    DomainNameHostFacts.groupPieces]
  by_cases hh : DomainNames.h16 ((s.val.drop a.val).take (b.val - a.val)) = true
  · exact ⟨1#usize, by simp only [hh, ↓reduceIte], by simp [hh]⟩
  · have hf := Bool.eq_false_iff.mpr hh
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases allow with
    | false => exact ⟨0#usize, rfl, by simp⟩
    | true =>
      by_cases hv : DomainNames.ipv4 ((s.val.drop a.val).take (b.val - a.val)) = true
      · exact ⟨2#usize, by simp only [hv, ↓reduceIte], by simp [hv]⟩
      · have hvf := Bool.eq_false_iff.mpr hv
        exact ⟨0#usize, by simp only [hvf, Bool.false_eq_true, ↓reduceIte], by simp [hvf]⟩

theorem colon_group (s : Slice U8) (start : Usize) (hstart : start.val ≤ s.val.length) :
    ∃ last, fictionet_proto_domain_names.boundary s start 58#u8 = ok last ∧
      last.val = start.val + ((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length ∧
      start.val ≤ last.val ∧ last.val ≤ s.val.length ∧
      (s.val.drop start.val).take (last.val - start.val) =
        (s.val.drop start.val).takeWhile (fun b => b.val != 58) := by
  obtain ⟨last, hl, hlv0⟩ := DomainNameSyntax.boundary_spec s start 58#u8
  have hlv : last.val = start.val +
      ((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length := by simpa using hlv0
  have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 58)
    (l := s.val.drop start.val)).length_le
  simp only [List.length_drop] at hlen
  refine ⟨last, hl, hlv, by omega, by omega, ?_⟩
  rw [show last.val - start.val =
    ((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length by omega]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem ipv6_pieces_loop_body_spec (s : Slice U8) (allow : Bool)
    (start count last : Usize) (hstart : start.val ≤ last.val)
    (hlast : last.val ≤ s.val.length)
    (hboundary : fictionet_proto_domain_names.boundary s start 58#u8 = ok last) :
    ∃ n, n.val = DomainNameHostFacts.groupPieces
        (if last = Slice.len s then allow else false)
        ((s.val.drop start.val).take (last.val - start.val)) ∧
      fictionet_proto_domain_names.ipv6_pieces_loop.body s allow start count = (
        if last = Slice.len s then
          if n = 0#usize then ok (done none)
          else do let total ← count + n; ok (done (some total))
        else if n = 0#usize then ok (done none)
        else do
          let total ← count + 1#usize
          let next ← last + 1#usize
          ok (cont (next, total))) := by
  obtain ⟨n, hn, hnv⟩ := group_pieces_spec s start last
    (if last = Slice.len s then allow else false) hstart hlast
  refine ⟨n, hnv, ?_⟩
  unfold fictionet_proto_domain_names.ipv6_pieces_loop.body
  rw [hboundary, bind_ok]
  split <;> simp_all only [↓reduceIte, bind_ok]

theorem ipv6_pieces_loop_spec (s : Slice U8) (allow : Bool) (start count : Usize)
    (hstart : start.val ≤ s.val.length) (hcount : count.val ≤ start.val) :
    ∃ r, fictionet_proto_domain_names.ipv6_pieces_loop s allow start count = ok r ∧
      r.map (fun x : Usize => x.val) =
        (DomainNameHostFacts.groupsPieces allow
          (DomainNames.split (Wire.byte 58) (s.val.drop start.val))).map (count.val + ·) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start count with
  | _ k ih =>
    obtain ⟨last, hl, hlv, hr1, hr2, hpart⟩ := colon_group s start hstart
    obtain ⟨n, hnv, hbody⟩ :=
      ipv6_pieces_loop_body_spec s allow start count last hr1 hr2 hl
    have hs := s.property
    rw [fictionet_proto_domain_names.ipv6_pieces_loop, loop]
    simp only []
    rw [hbody]
    rw [DomainNameHostFacts.split_split]
    simp only [show (Wire.byte 58).val = 58 from rfl]
    by_cases he : last = Slice.len s
    · have heq : last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun b => b.val != 58) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]
        omega
      have hn : ¬ ((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length <
          (s.val.drop start.val).length := by rw [hp]; omega
      simp only [he, ↓reduceIte, hn]
      simp only [he, ↓reduceIte] at hnv
      have hview : (s.val.drop start.val).take ((Slice.len s).val - start.val) =
          s.val.drop start.val := by
        rw [show (Slice.len s).val = last.val by scalar_tac, hpart, hp]
      rw [hview] at hnv
      have hle := DomainNameHostFacts.groupPieces_le_length allow (s.val.drop start.val)
      simp only [List.length_drop] at hle
      simp only [DomainNameHostFacts.groupsPieces]
      by_cases hz : n = 0#usize
      · have hz' : DomainNameHostFacts.groupPieces allow (s.val.drop start.val) = 0 := by
          rw [← hnv, hz]; rfl
        exact ⟨none, by simp only [hz, ↓reduceIte, bind_ok], by simp [hz']⟩
      · have hz' : DomainNameHostFacts.groupPieces allow (s.val.drop start.val) ≠ 0 := by
          rw [← hnv]
          intro hh
          exact hz (UScalar.eq_of_val_eq (by simp [hh]))
        obtain ⟨c, hc, hcv⟩ := add_ok count n (by scalar_tac)
        refine ⟨some c, by simp only [hz, ↓reduceIte, hc, bind_ok], ?_⟩
        simp [hz', hcv, hnv]
    · have hlast : last.val < s.val.length := by
        have hn : last.val ≠ s.val.length := by
          intro heq
          exact he (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      have hn : ((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length <
          (s.val.drop start.val).length := by simp only [List.length_drop]; omega
      simp only [he, ↓reduceIte, hn]
      simp only [he, ↓reduceIte] at hnv
      rw [hpart] at hnv
      obtain ⟨g2, rest, hsplit⟩ : ∃ g2 rest, DomainNames.split (Wire.byte 58)
          ((s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length + 1)) = g2 :: rest := by
        cases hx : DomainNames.split (Wire.byte 58) ((s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length + 1)) with
        | nil => exact absurd hx (DomainNameHostFacts.split_nonempty _ _)
        | cons g2 rest => exact ⟨g2, rest, rfl⟩
      rw [hsplit]
      simp only [DomainNameHostFacts.groupsPieces]
      by_cases hz : n = 0#usize
      · have hz' : DomainNameHostFacts.groupPieces false
            ((s.val.drop start.val).takeWhile (fun b => b.val != 58)) = 0 := by
          rw [← hnv, hz]; rfl
        exact ⟨none, by simp only [hz, ↓reduceIte, bind_ok], by simp [hz']⟩
      · have hz' : DomainNameHostFacts.groupPieces false
            ((s.val.drop start.val).takeWhile (fun b => b.val != 58)) ≠ 0 := by
          rw [← hnv]
          intro hh
          exact hz (UScalar.eq_of_val_eq (by simp [hh]))
        obtain ⟨c, hc, hcv⟩ := add_ok count 1#usize (by scalar_tac)
        obtain ⟨j, hj, hjv⟩ := add_ok last 1#usize (by scalar_tac)
        simp only [UScalar.ofNatCore_val_eq] at hcv hjv
        simp only [hz, ↓reduceIte, hc, hj, bind_ok]
        obtain ⟨r, hr, hrv⟩ := ih (s.val.length - j.val) (by omega) j c (by omega) (by omega) rfl
        refine ⟨r, by rw [← fictionet_proto_domain_names.ipv6_pieces_loop, hr], ?_⟩
        have hd : (s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun b => b.val != 58)).length + 1) =
              s.val.drop j.val := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [hd] at hsplit
        rw [hrv, hsplit, ite_eq_right hz', Option.map_map]
        congr 1
        funext x
        simp only [Function.comp]
        omega

theorem ipv6_pieces_spec (s : Slice U8) (allow : Bool) :
    ∃ r, fictionet_proto_domain_names.ipv6_pieces s allow = ok r ∧
      r.map (fun x : Usize => x.val) = DomainNames.ipv6Pieces s.val allow := by
  unfold fictionet_proto_domain_names.ipv6_pieces
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    refine ⟨some 0#usize, by simp [h0], ?_⟩
    simp [he, DomainNames.ipv6Pieces]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hrv⟩ := ipv6_pieces_loop_spec s allow 0#usize 0#usize (by simp) (by simp)
    refine ⟨r, hr, ?_⟩
    have hne : s.val ≠ [] := fun he => h0 (by simp [he])
    rw [hrv, DomainNameHostFacts.ipv6Pieces_groups allow s.val hne]
    simp

theorem double_colon_loop_body_spec (s : Slice U8) (p : Usize)
    (hp : p.val = 0 ∨ p.val < s.val.length) :
    ∃ i, i.val = p.val + 1 ∧
      fictionet_proto_domain_names.double_colon_loop.body s p =
        if h : p.val + 1 < s.val.length then
          if s.val[p.val]'(by omega) = 58#u8 ∧ s.val[p.val + 1] = 58#u8
          then ok (done p) else ok (cont i)
        else ok (done (Slice.len s)) := by
  have hs := s.property
  obtain ⟨i, hi, hiv⟩ := add_ok p 1#usize (by scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at hiv
  refine ⟨i, hiv, ?_⟩
  unfold fictionet_proto_domain_names.double_colon_loop.body
  rw [hi, bind_ok]
  by_cases h : p.val + 1 < s.val.length
  · have hlt : i < Slice.len s := by scalar_tac
    have hx := index_at s p (by omega)
    have hy := index_at s i (by omega)
    have hpi : s.val[i.val] = s.val[p.val + 1] := by simp [hiv]
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte, hx, bind_ok]
    by_cases ha : s.val[p.val] = 58#u8 <;>
      simp only [ha, ↓reduceIte, hy, bind_ok, hpi, true_and, false_and]
  · have hlt : ¬ i < Slice.len s := by scalar_tac
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte]

theorem double_colon_loop_spec (s : Slice U8) (p : Usize)
    (hp : p.val = 0 ∨ p.val < s.val.length) :
    ∃ q, fictionet_proto_domain_names.double_colon_loop s p = ok q ∧
      match DomainNames.doubleColon (s.val.drop p.val) with
      | none => q.val = s.val.length
      | some lr => q.val = p.val + lr.1.length := by
  generalize hk : s.val.length - p.val = k
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    have hs := s.property
    obtain ⟨i, hiv, hbody⟩ := double_colon_loop_body_spec s p hp
    rw [fictionet_proto_domain_names.double_colon_loop, loop]
    rw [hbody]
    by_cases hlt : i.val < s.val.length
    · have hpl : p.val < s.val.length := by omega
      have hd : s.val.drop p.val = s.val[p.val] :: s.val[p.val + 1] :: s.val.drop (p.val + 2) := by
        rw [List.drop_eq_getElem_cons hpl, List.drop_eq_getElem_cons (by omega)]
      have hd1 : s.val.drop i.val = s.val[p.val + 1] :: s.val.drop (p.val + 2) := by
        rw [hiv, List.drop_eq_getElem_cons (by omega)]
      simp only [show p.val + 1 < s.val.length by omega, ↓reduceDIte,
        hd, DomainNameHostFacts.doubleColon_cons]
      obtain ⟨q, hq, hqv⟩ := ih (s.val.length - i.val) (by omega) i (Or.inr hlt) rfl
      rw [hd1] at hqv
      have hcont : fictionet_proto_domain_names.double_colon_loop s i = ok q := hq
      by_cases ha : s.val[p.val] = 58#u8
      · have ha' : s.val[p.val].val = 58 := by rw [ha]; rfl
        by_cases hb : s.val[p.val + 1] = 58#u8
        · have hb' : s.val[p.val + 1].val = 58 := by rw [hb]; rfl
          refine ⟨p, by simp only [ha, hb, and_self, ↓reduceIte, bind_ok], ?_⟩
          simp [ha', hb']
        · have hb' : s.val[p.val + 1].val ≠ 58 := fun hh => hb (UScalar.eq_of_val_eq (by
            rw [hh]; rfl))
          refine ⟨q, by
            simp only [ha, hb, and_false, ↓reduceIte, bind_ok]
            rw [← fictionet_proto_domain_names.double_colon_loop, hcont], ?_⟩
          simp only [ha', beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne.mpr hb',
            Bool.false_eq_true, ↓reduceIte]
          cases hdc : DomainNames.doubleColon (s.val[p.val + 1] :: s.val.drop (p.val + 2)) with
          | none => simp only [hdc] at hqv; simpa using hqv
          | some lr =>
            simp only [hdc] at hqv
            simp only [Option.map_some, List.length_cons]
            omega
      · have ha' : s.val[p.val].val ≠ 58 := fun hh => ha (UScalar.eq_of_val_eq (by rw [hh]; rfl))
        refine ⟨q, by
          simp only [ha, false_and, ↓reduceIte, bind_ok]
          rw [← fictionet_proto_domain_names.double_colon_loop, hcont], ?_⟩
        simp only [beq_eq_false_iff_ne.mpr ha', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hdc : DomainNames.doubleColon (s.val[p.val + 1] :: s.val.drop (p.val + 2)) with
        | none => simp only [hdc] at hqv; simpa using hqv
        | some lr =>
          simp only [hdc] at hqv
          simp only [Option.map_some, List.length_cons]
          omega
    · refine ⟨Slice.len s, by
        simp only [show ¬ p.val + 1 < s.val.length by omega, ↓reduceDIte, bind_ok], ?_⟩
      rw [DomainNameHostFacts.doubleColon_short _ (by simp only [List.length_drop]; omega)]
      simp

theorem double_colon_spec (s : Slice U8) :
    ∃ q, fictionet_proto_domain_names.double_colon s = ok q ∧
      match DomainNames.doubleColon s.val with
      | none => q.val = s.val.length
      | some lr => q.val = lr.1.length := by
  obtain ⟨q, hq, hqv⟩ := double_colon_loop_spec s 0#usize (Or.inl rfl)
  exact ⟨q, by simpa only [fictionet_proto_domain_names.double_colon] using hq,
    by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] using hqv⟩

theorem ipv6_spec (s : Slice U8) : fictionet_proto_domain_names.ipv6 s = ok (DomainNames.ipv6 s.val) := by
  have hs := s.property
  obtain ⟨q, hq, hqv⟩ := double_colon_spec s
  unfold fictionet_proto_domain_names.ipv6
  simp only [hq, bind_ok]
  unfold DomainNames.ipv6
  cases hd : DomainNames.doubleColon s.val with
  | none =>
    simp only [hd] at hqv
    have he : q = Slice.len s := UScalar.eq_of_val_eq (by simp [hqv])
    obtain ⟨r, hr, hrv⟩ := ipv6_pieces_spec s true
    simp only [he, ↓reduceIte, hr, bind_ok, ← hrv]
    cases r with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      apply congrArg ok
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq, Option.some.injEq]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  | some lr =>
    obtain ⟨l, r⟩ := lr
    simp only [hd] at hqv
    have hsplit := DomainNameHostFacts.doubleColon_some s.val l r hd
    have hlen : s.val.length = l.length + 2 + r.length := by
      rw [hsplit]; simp; omega
    have htake : s.val.take l.length = l := by
      rw [hsplit, List.take_left' rfl]
    have hdrop : s.val.drop (l.length + 2) = r := by
      rw [hsplit, ← List.drop_drop, List.drop_left' rfl]
      rfl
    clear hsplit hd
    have hne : q ≠ Slice.len s := by
      intro h
      have := congrArg UScalar.val h
      simp at this
      omega
    obtain ⟨left, hl, hlv⟩ := to_index s q (by omega)
    have hleft : left.val = l := by
      rw [hlv, hqv, htake]
    obtain ⟨j, hj, hjv⟩ := add_ok q 2#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at hjv
    obtain ⟨right, hr, hrv⟩ := from_index s j (by omega)
    have hright : right.val = r := by
      rw [hrv, hjv, hqv, hdrop]
    obtain ⟨a, ha, hav⟩ := ipv6_pieces_spec left false
    obtain ⟨b, hb, hbv⟩ := ipv6_pieces_spec right true
    rw [hleft] at hav
    rw [hright] at hbv
    simp only [hne, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, hl, bind_ok, ha,
      ← hav]
    cases a with
    | none => rfl
    | some x =>
      simp only [hj, Slice.index_SliceIndexRangeFromUsizeSliceInst, hr, bind_ok, hb, ← hbv,
        Option.map_some]
      cases b with
      | none => rfl
      | some y =>
        simp only [Option.map_some]
        by_cases hx : x.val ≤ 7
        · have hgt : ¬ x > 7#usize := by scalar_tac
          obtain ⟨d, hd7, hdv⟩ : ∃ d, 7#usize - x = ok d ∧ d.val = 7 - x.val := by
            have hs := Usize.sub_spec (x := 7#usize) (y := x) (by scalar_tac)
            cases he : 7#usize - x <;> simp_all
          simp only [hgt, ↓reduceIte, hd7, bind_ok]
          apply congrArg ok
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor <;> intro h <;> scalar_tac
        · have hgt : x > 7#usize := by scalar_tac
          simp only [hgt, ↓reduceIte]
          apply congrArg ok
          symm
          simp only [decide_eq_false_iff_not]
          omega

theorem ipv_future_spec (s : Slice U8) :
    fictionet_proto_domain_names.ipv_future s = ok (DomainNames.ipvFuture s.val) := by
  have hs := s.property
  unfold fictionet_proto_domain_names.ipv_future
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he, DomainNames.ipvFuture]
  · obtain ⟨v, rest, hv⟩ : ∃ v rest, s.val = v :: rest := by
      cases h : s.val with
      | nil => simp [h] at h0
      | cons v rest => exact ⟨v, rest, rfl⟩
    have hlen : s.val.length = rest.length + 1 := by simp [hv]
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hx : Slice.index_usize s 0#usize = ok v := by
      rw [index_at s 0#usize (by simp [hlen])]
      simp [hv]
    simp only [hx, bind_ok]
    rw [hv]
    unfold DomainNames.ipvFuture
    simp only []
    have hvv : (v.val == 86 || v.val == 118) = !((v != 118#u8) && (v != 86#u8)) := by
      by_cases h1 : v = 118#u8
      · subst h1; rfl
      · by_cases h2 : v = 86#u8
        · subst h2; rfl
        · have h1' : v.val ≠ 118 := fun hh => h1 (UScalar.eq_of_val_eq (by rw [hh]; rfl))
          have h2' : v.val ≠ 86 := fun hh => h2 (UScalar.eq_of_val_eq (by rw [hh]; rfl))
          rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h1',
            beq_eq_false_iff_ne.mpr h2']
          rfl
    by_cases hc : ((v != 118#u8) && (v != 86#u8)) = true
    · simp only [hc, ↓reduceIte]
      have hf : (v.val == 86 || v.val == 118) = false := by rw [hvv, hc]; rfl
      simp [hf]
    · have hc' := Bool.eq_false_iff.mpr hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      have ht : (v.val == 86 || v.val == 118) = true := by rw [hvv, hc']; rfl
      simp only [ht, Bool.true_and]
      obtain ⟨dot, hdot, hdv0⟩ := DomainNameSyntax.boundary_spec s 1#usize 46#u8
      have hdrop1 : s.val.drop 1 = rest := by simp [hv]
      have hdv : dot.val = 1 + (rest.takeWhile (fun b => b.val != 46)).length := by
        simpa [hdrop1] using hdv0
      have hvl := (List.takeWhile_prefix (fun b : U8 => b.val != 46) (l := rest)).length_le
      simp only [hdot, bind_ok]
      by_cases h1 : dot = 1#usize
      · have hz : (rest.takeWhile (fun b => b.val != 46)).length = 0 := by
          have := congrArg UScalar.val h1
          simp at this
          omega
        have he : (rest.takeWhile (fun b => b.val != 46)).isEmpty = true :=
          List.isEmpty_iff_length_eq_zero.mpr hz
        simp [h1, he]
      · have hz : (rest.takeWhile (fun b => b.val != 46)).length ≠ 0 := by
          intro hh
          exact h1 (UScalar.eq_of_val_eq (by simp; omega))
        have he : (rest.takeWhile (fun b => b.val != 46)).isEmpty = false := by
          cases hh : rest.takeWhile (fun b => b.val != 46) with
          | nil => simp [hh] at hz
          | cons _ _ => rfl
        simp only [h1, ↓reduceIte, he, Bool.not_false, Bool.true_and]
        obtain ⟨version, hver, hverv⟩ := range_index s 1#usize dot (by scalar_tac) (by omega)
        have hversion : version.val = rest.takeWhile (fun b => b.val != 46) := by
          rw [hverv]
          simp only [UScalar.ofNatCore_val_eq, hdrop1]
          rw [show dot.val - 1 = (rest.takeWhile (fun b => b.val != 46)).length by omega]
          exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hver, bind_ok, all_in_spec,
          hversion, classView]
        by_cases hh : (rest.takeWhile (fun b => b.val != 46)).all DomainNames.hex = true
        · simp only [hh, ↓reduceIte, Bool.true_and]
          obtain ⟨gap, hgap, hgapv0⟩ := sub_ok (Slice.len s) dot (by scalar_tac)
          have hgapv : gap.val = s.val.length - dot.val := by simpa using hgapv0
          simp only [hgap, bind_ok]
          have htail : rest.drop ((rest.takeWhile (fun b => b.val != 46)).length + 1) =
              s.val.drop (dot.val + 1) := by
            rw [hv, hdv]
            simp only [List.drop_succ_cons]
            congr 1
            omega
          rw [htail]
          by_cases hg : gap.val < 2
          · have hg' : gap < 2#usize := by scalar_tac
            have hemp : (s.val.drop (dot.val + 1)).isEmpty = true := by
              simp only [List.isEmpty_iff_length_eq_zero, List.length_drop]
              omega
            simp [hg', hemp]
          · have hg' : ¬ gap < 2#usize := by scalar_tac
            have hemp : (s.val.drop (dot.val + 1)).isEmpty = false := by
              cases hd : s.val.drop (dot.val + 1) with
              | nil =>
                have hl := congrArg List.length hd
                simp only [List.length_drop, List.length_nil] at hl
                omega
              | cons _ _ => rfl
            obtain ⟨k, hk, hkv⟩ := add_one dot (by scalar_tac)
            obtain ⟨tail, htl, htlv⟩ := from_index s k (by omega)
            simp only [hg', ↓reduceIte, hk, bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst,
              htl, htlv, hkv, hemp, Bool.not_false, Bool.true_and]
            rfl
        · have hf := Bool.eq_false_iff.mpr hh
          simp [hf]

theorem ip_literal_spec (s : Slice U8) :
    fictionet_proto_domain_names.ip_literal s = ok (DomainNames.ipLiteral s.val) := by
  have hs := s.property
  unfold fictionet_proto_domain_names.ip_literal DomainNames.ipLiteral
  by_cases h2 : s.val.length < 2
  · have h2' : Slice.len s < 2#usize := by scalar_tac
    simp only [h2', ↓reduceIte]
    match hv : s.val, h2 with
    | [], _ => rfl
    | [b], _ =>
      simp only [List.head?_cons, List.getLast?_singleton]
      by_cases hb : b = Wire.byte 91
      · subst hb; rfl
      · simp [hb]
  · have h2' : ¬ Slice.len s < 2#usize := by scalar_tac
    simp only [h2', ↓reduceIte]
    obtain ⟨last, hl, hlv⟩ : ∃ last, Slice.len s - 1#usize = ok last ∧
        last.val = s.val.length - 1 := by
      have hs := Usize.sub_spec (x := Slice.len s) (y := 1#usize) (by scalar_tac)
      cases he : Slice.len s - 1#usize <;> simp_all
    have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
      have h := Slice.index_usize_spec s 0#usize (by scalar_tac)
      cases he : Slice.index_usize s 0#usize <;> simp_all
    have hy := index_at s last (by omega)
    have hhead : s.val.head? = some s.val[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hlast : s.val.getLast? = some s.val[last.val] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [hlv]
    simp only [hl, bind_ok, hx, hhead, hlast]
    by_cases ha : s.val[0] = 91#u8
    · have hb91 : (some s.val[0] == some (Wire.byte 91)) = true := by rw [ha]; rfl
      simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hy, bind_ok]
      simp only [← ha] at hb91 ⊢
      by_cases hc : s.val[last.val] = 93#u8
      · have hb93 : (some s.val[last.val] == some (Wire.byte 93)) = true := by rw [hc]; rfl
        simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        simp only [← hc] at hb93 ⊢
        obtain ⟨inner, hi, hiv⟩ := range_index s 1#usize last (by scalar_tac) (by omega)
        have hinner : inner.val = (s.val.drop 1).dropLast := by
          rw [hiv, List.dropLast_eq_take]
          simp only [UScalar.ofNatCore_val_eq, List.length_drop, hlv]
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hi, bind_ok, ipv6_spec, hinner,
          ipv_future_spec, hb91, hb93, Bool.true_and]
        by_cases h6 : DomainNames.ipv6 s.val.tail.dropLast = true
        · simp [h6]
        · simp [Bool.eq_false_iff.mpr h6]
      · have hb93 : (some s.val[last.val] == some (Wire.byte 93)) = false := by
          rw [show Wire.byte 93 = 93#u8 from rfl]
          simp [hc]
        have hne : (s.val[last.val] != 93#u8) = true := by simp [hc]
        simp only [hne, ↓reduceIte, hb93, Bool.and_false, Bool.false_and]
    · have hb91 : (some s.val[0] == some (Wire.byte 91)) = false := by
        rw [show Wire.byte 91 = 91#u8 from rfl]
        simp [ha]
      have hne : (s.val[0] != 91#u8) = true := by simp [ha]
      simp only [hne, ↓reduceIte, hb91, Bool.false_and]

theorem uri_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.uri_host s = ok (DomainNames.uriHost s.val) := by
  simp only [fictionet_proto_domain_names.uri_host, DomainNameUri.reg_name_spec, bind_ok, ip_literal_spec,
    DomainNames.uriHost]
  by_cases h : DomainNames.regName s.val = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

theorem host_end_spec (s : Slice U8) :
    ∃ r, fictionet_proto_domain_names.host_end s = ok r ∧
      r.map (fun x : Usize => x.val) = DomainNameHostFacts.hostEnd s.val := by
  have hs := s.property
  unfold fictionet_proto_domain_names.host_end DomainNameHostFacts.hostEnd
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    exact ⟨some 0#usize, by simp [h0], by simp [he]⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hx : Slice.index_usize s 0#usize = ok s.val[0] := by
      have h := Slice.index_usize_spec s 0#usize (by scalar_tac)
      cases he : Slice.index_usize s 0#usize <;> simp_all
    have hhead : s.val.head? = some s.val[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [hx, bind_ok, hhead]
    by_cases ha : s.val[0] = 91#u8
    · have hb : (some s.val[0] == some (Wire.byte 91)) = true := by rw [ha]; rfl
      simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp only [← ha] at hb ⊢
      simp only [hb, ↓reduceIte]
      obtain ⟨close, hc, hcv0⟩ := DomainNameSyntax.boundary_spec s 0#usize 93#u8
      have hcv : close.val = (s.val.takeWhile (fun b => b.val != 93)).length := by
        simpa using hcv0
      have hle := (List.takeWhile_prefix (fun b : U8 => b.val != 93) (l := s.val)).length_le
      simp only [hc, bind_ok]
      by_cases hk : close = Slice.len s
      · have hk' : ¬ (s.val.takeWhile (fun b => b.val != 93)).length < s.val.length := by
          have := congrArg UScalar.val hk
          simp at this
          omega
        exact ⟨none, by simp only [hk, ↓reduceIte], by simp [hk']⟩
      · have hk' : (s.val.takeWhile (fun b => b.val != 93)).length < s.val.length := by
          have hn : close.val ≠ s.val.length := fun hh => hk (UScalar.eq_of_val_eq (by simp [hh]))
          omega
        obtain ⟨e, he, hev⟩ := add_ok close 1#usize (by scalar_tac)
        exact ⟨some e, by simp only [hk, ↓reduceIte, he, bind_ok], by simp [hk', hev, hcv]⟩
    · have hb : (some s.val[0] == some (Wire.byte 91)) = false := by
        rw [show Wire.byte 91 = 91#u8 from rfl]
        simp [ha]
      have hne : (s.val[0] != 91#u8) = true := by simp [ha]
      obtain ⟨colon, hc, hcv0⟩ := DomainNameSyntax.boundary_spec s 0#usize 58#u8
      have hcv : colon.val = (s.val.takeWhile (fun b => b.val != 58)).length := by
        simpa using hcv0
      exact ⟨some colon, by simp only [hne, ↓reduceIte, hc, bind_ok], by simp [hb, hcv]⟩

theorem http_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.http_host s = ok (DomainNames.httpHost s.val) := by
  have hs := s.property
  obtain ⟨r, hr, hrv⟩ := host_end_spec s
  rw [DomainNameHostFacts.httpHost_end, ← hrv]
  unfold fictionet_proto_domain_names.http_host
  simp only [hr, bind_ok]
  cases r with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    have hle : e.val ≤ s.val.length := by
      unfold DomainNameHostFacts.hostEnd at hrv
      split at hrv
      · split at hrv
        · rename_i hk
          simp only [Option.map_some, Option.some.injEq] at hrv
          omega
        · simp at hrv
      · simp only [Option.map_some, Option.some.injEq] at hrv
        rw [hrv]
        exact (List.takeWhile_prefix _).length_le
    obtain ⟨host, hh, hhv⟩ := to_index s e hle
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hh, bind_ok, uri_host_spec, hhv]
    by_cases hu : DomainNames.uriHost (s.val.take e.val) = true
    · simp only [hu, ↓reduceIte, Bool.true_and]
      by_cases he : e = Slice.len s
      · have hev : e.val = s.val.length := by simp [he]
        have hemp : (s.val.drop e.val).isEmpty = true := by
          simp [hev]
        simp [he]
      · have hlt : e.val < s.val.length := by
          have hn : e.val ≠ s.val.length := fun hh => he (UScalar.eq_of_val_eq (by simp [hh]))
          omega
        have hd : s.val.drop e.val = s.val[e.val] :: s.val.drop (e.val + 1) :=
          List.drop_eq_getElem_cons hlt
        simp only [he, ↓reduceIte, index_at s e hlt, bind_ok, hd, List.isEmpty_cons,
          Bool.false_or, List.head?_cons, List.drop_succ_cons, List.drop_zero]
        by_cases hc : s.val[e.val] = 58#u8
        · have hb : (some s.val[e.val] == some (Wire.byte 58)) = true := by rw [hc]; rfl
          obtain ⟨j, hj, hjv⟩ := add_one e (by scalar_tac)
          obtain ⟨tail, ht, htv⟩ := from_index s j (by omega)
          simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hj, bind_ok,
            Slice.index_SliceIndexRangeFromUsizeSliceInst, ht, all_in_spec, htv, hjv, classView]
          simp only [← hc] at hb ⊢
          simp [hb]
        · have hb : (some s.val[e.val] == some (Wire.byte 58)) = false := by
            rw [show Wire.byte 58 = 58#u8 from rfl]
            simp [hc]
          have hne : (s.val[e.val] != 58#u8) = true := by simp [hc]
          simp only [hne, ↓reduceIte, hb, Bool.false_and]
    · have hf := Bool.eq_false_iff.mpr hu
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

theorem http_uri_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.http_uri_host s = ok (DomainNames.httpUriHost s.val) := by
  unfold fictionet_proto_domain_names.http_uri_host DomainNames.httpUriHost
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he]
  · have he : s.val.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      simpa [List.isEmpty_iff_length_eq_zero] using h0
    simp [h0, he, uri_host_spec]

/-- `uriHostSyntax`, `hostFieldSyntax` and `httpUriSyntax` of
`DomainNames.Conforms`, for every borrowed octet slice. -/
theorem host_obligations :
    (∀ s : Slice U8, Option.ofResult (fictionet_proto_domain_names.uri_host s) = some (DomainNames.uriHost s.val)) ∧
    (∀ s : Slice U8, Option.ofResult (fictionet_proto_domain_names.http_host s) = some (DomainNames.httpHost s.val)) ∧
    (∀ s : Slice U8,
      Option.ofResult (fictionet_proto_domain_names.http_uri_host s) = some (DomainNames.httpUriHost s.val)) := by
  exact ⟨fun s => by rw [uri_host_spec]; rfl, fun s => by rw [http_host_spec]; rfl,
    fun s => by rw [http_uri_host_spec]; rfl⟩

#print axioms class_clone_spec
#print axioms ipv6_pieces_loop_body_spec
#print axioms double_colon_loop_body_spec
#print axioms double_colon_spec
#print axioms ipv6_spec
#print axioms ipv_future_spec
#print axioms uri_host_spec
#print axioms http_host_spec
#print axioms http_uri_host_spec
#print axioms host_obligations

end DomainNameHost
