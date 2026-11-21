import TlsBodies

/-! # TLS extension blocks (RFC 8446 section 4.2)

`Extensions::read_from` in `protocols/tls/src/tls.rs` reads a two-octet
length, then the extensions it covers, marking each type in a bitmap of all
65536 types and refusing a type it has already seen. `extensions_sound`:
what it reads is a valid `extsG ⟨0, 2^16-1⟩` encoding with no type twice
(`Tls.NoDupExts`); `extensions_complete`: every such encoding with no type
twice is read back. Every theorem is about the Aeneas translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead TlsBodies

namespace TlsExtensions

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- Whether `seen` marks the extension type `n`. -/
abbrev Has (seen : Std.Array U64 1024#usize) (n : Nat) : Prop :=
  (seen.val[n / 64]!).val.testBit (n % 64) = true

/-- `seen` marks exactly the types of `xs`. -/
def Marks (seen : Std.Array U64 1024#usize) (xs : List Tls.Extension) : Prop :=
  ∀ n, n < 65536 → (Has seen n ↔ ∃ x ∈ xs, x.etype.toNat = n)

theorem and_pow_ne (w j : Nat) : w &&& 2 ^ j ≠ 0 ↔ w.testBit j = true := by
  constructor
  · intro h
    by_contra hb
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : j = i
    · subst hij; simp only [Bool.not_eq_true] at hb; simp [hb]
    · simp [hij]
  · intro hb h
    have := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, hb] at this
    simp at this

theorem getBang_set (l : List U64) (i j : Nat) (v : U64) (hi : i < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all

theorem div_mod_eq (a b : Nat) (h1 : a / 64 = b / 64) (h2 : a % 64 = b % 64) : a = b := by omega

/-- `mark_extension`: a type already marked is refused, `seen` unchanged;
else it is marked. -/
theorem mark_spec (seen : Std.Array U64 1024#usize) (kind : U16) :
    tls.mark_extension seen kind ⦃ out seen' =>
      if Has seen kind.val then out = .Err .DuplicateExtension ∧ seen' = seen
      else out = .Ok () ∧ ∀ n, (Has seen' n ↔ Has seen n ∨ n = kind.val) ⦄ := by
  have hk := kind.hBounds
  simp only [UScalarTy.numBits] at hk
  have hlen : seen.val.length = 1024 := by simp
  unfold tls.mark_extension
  step as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨bit, hbit, hbit'⟩
  have hidx : (core.convert.num.FromUsizeU16.from i).val = kind.val / 64 := by
    rw [core.convert.num.FromUsizeU16.from_val_eq, hi]
  have hj : i1.val = kind.val % 64 := hi1
  have hbitv : bit.val = 2 ^ (kind.val % 64) := by
    rw [hbit, ← hj, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    have : i1.val < 64 := by omega
    calc 2 ^ i1.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) this
      _ = U64.size := by simp [U64.size, U64.numBits]
  step as ⟨word, hword⟩
  have hw : word = seen.val[kind.val / 64]! := by
    rw [hword, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show kind.val / 64 < seen.val.length by omega), Option.getD_some]
    simp [hidx]
  have hand : (word &&& bit != 0#u64) = true ↔ Has seen kind.val := by
    rw [bne_iff_ne, ne_eq]
    have : (word &&& bit = 0#u64) ↔ (word &&& bit).val = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [h]; rfl
    rw [this, UScalar.val_and, hbitv, ← ne_eq, and_pow_ne, hw]
  by_cases hhas : Has seen kind.val
  · have hb : (word &&& bit != 0#u64) = true := hand.mpr hhas
    simp only [hb, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    split_ifs
    simp
  · have hb : ¬ (word &&& bit != 0#u64) = true := fun h => hhas (hand.mp h)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hhas]
    step as ⟨seen1, hseen1⟩
    intro n
    have hs1 : seen1.val = seen.val.set (kind.val / 64) (word ||| bit) := by
      rw [hseen1, Std.Array.set_val_eq, hidx]
    simp only [Has, hs1]
    rw [getBang_set _ _ _ _ (by omega)]
    by_cases hq : kind.val / 64 = n / 64
    · rw [ite_eq_left hq, UScalar.val_or, hbitv, Nat.testBit_or, Nat.testBit_two_pow, hw, hq]
      constructor
      · intro h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (div_mod_eq _ _ hq.symm h.symm)
      · intro h
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases h with h | h
        · exact Or.inl h
        · subst h; exact Or.inr rfl
    · rw [ite_eq_right hq]
      constructor
      · exact Or.inl
      · intro h
        rcases h with h | h
        · exact h
        · exact absurd (by rw [h]) hq

theorem marks_nil : Marks (Std.Array.repeat 1024#usize 0#u64) [] := by
  intro n hn
  simp only [Has, Std.Array.repeat_val, List.not_mem_nil, false_and, exists_false, iff_false]
  have : (List.replicate (1024#usize).val (0#u64))[n / 64]! = 0#u64 := by
    have h1 : n / 64 < 1024 := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp [h1]
  rw [this]
  simp

theorem marks_snoc (seen seen' : Std.Array U64 1024#usize) (prev : List Tls.Extension)
    (x : Tls.Extension) (kind : U16) (hk : x.etype.toNat = kind.val) (hm : Marks seen prev)
    (h : ∀ n, (Has seen' n ↔ Has seen n ∨ n = kind.val)) : Marks seen' (prev ++ [x]) := by
  intro n hn
  rw [h n, hm n hn]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨y, hy, hyn⟩ | rfl)
    · exact ⟨y, Or.inl hy, hyn⟩
    · exact ⟨x, Or.inr rfl, hk⟩
  · rintro ⟨y, hy | rfl, hyn⟩
    · exact Or.inl ⟨y, hy, hyn⟩
    · exact Or.inr (hyn.symm.trans hk)

/-- What `Extensions::entry` gives: one extension, its type marked. -/
def EntryPost (r : Rd) (seen : Std.Array U64 1024#usize) (prev : List Tls.Extension)
    (out : core.result.Result Unit tls.Error) (r' : Rd) (seen' : Std.Array U64 1024#usize) : Prop :=
  ∃ k, k ≤ (win r).length ∧ Moved r r' k ∧
    (out = .Ok () → 0 < k ∧ ∃ x, Tls.extensionG.Parses (octs ((win r).take k)) x ∧
      (∀ y ∈ prev, y.etype ≠ x.etype) ∧ Marks seen' (prev ++ [x]))

theorem ext_len (x : Tls.Extension) : 4 ≤ (Tls.extensionG.enc x).length := by
  show 4 ≤ (Tls.be 2 x.etype.toNat ++ (Tls.be (Tls.lenWidth (2 ^ 16 - 1)) x.data.length ++
    x.data)).length
  rw [lenWidth_16, List.length_append, List.length_append, be_length, be_length]
  omega

theorem entry_sound (r : Rd) (hw : Wf r) (seen : Std.Array U64 1024#usize)
    (prev : List Tls.Extension) (hm : Marks seen prev) :
    tls.Extensions.entry r seen ⦃ out r' seen' => EntryPost r seen prev out r' seen' ⦄ := by
  unfold tls.Extensions.entry
  step with extension_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm1, hv⟩ := h
  cases out with
  | Err e =>
    err_simp
    exact ⟨k, hk, hm1, fun h => by cases h⟩
  | Ok v =>
    obtain ⟨x, hx, -, hr, -⟩ := hv v rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with mark_spec seen v.kind as ⟨out2, seen1, h2⟩
    have hkpos : 0 < k := by
      have := congrArg List.length hx.2
      simp only [octs_length, List.length_take] at this
      have := ext_len x; omega
    split_ifs at h2 with hhas
    · obtain ⟨rfl, rfl⟩ := h2
      try simp only [WP.spec_ok, WP.uncurry'_pair]
      exact ⟨k, hk, hm1, fun h => by cases h⟩
    · obtain ⟨rfl, h2⟩ := h2
      try simp only [WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k, hk, hm1, fun _ => ⟨hkpos, x, hx, ?_, marks_snoc seen seen1 prev x v.kind hr hm h2⟩⟩
      intro y hy he
      apply hhas
      rw [hm v.kind.val (by have := v.kind.hBounds; simpa using this)]
      exact ⟨y, hy, by rw [he, hr]⟩

/-- What the loop of `Extensions::entries` gives from `r`. -/
def LoopPost (r : Rd) (count : Usize) (failed : Option tls.Error) (prev : List Tls.Extension)
    (b : Slice U8) (a e c : Usize) (f : Option tls.Error) : Prop :=
  b = r.bytes ∧ a = r.end ∧ e = r.end ∧
    (f = none → failed = none ∧ ∃ xs : List Tls.Extension, (∀ x ∈ xs, Tls.extensionG.syn x) ∧
      xs.flatMap Tls.extensionG.enc = octs (win r) ∧ c.val = count.val + xs.length ∧
      ((prev ++ xs).map (·.etype)).Nodup)

theorem nodup_snoc (prev : List Tls.Extension) (x : Tls.Extension)
    (hnd : (prev.map (·.etype)).Nodup) (hx : ∀ y ∈ prev, y.etype ≠ x.etype) :
    ((prev ++ [x]).map (·.etype)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact hx y hy

/-- With nothing left, the loop stops at once. -/
theorem loop_drain (r : Rd) (seen : Std.Array U64 1024#usize) (count : Usize)
    (failed : Option tls.Error) (hw : Wf r) (h : (win r).length = 0) :
    tls.Extensions.impl.entries_loop r seen count failed ⦃ b a e c f =>
      b = r.bytes ∧ a = r.end ∧ e = r.end ∧ f = failed ⦄ := by
  rw [tls.Extensions.impl.entries_loop]
  unfold tls.wire.Reader.left
  simp only [bind_ok]
  have h0 : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
    intro h'; have := win_pos r hw h'; omega
  simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨?_, at_end r hw h, ?_, ?_⟩ <;> trivial

theorem loop_sound :
    ∀ (n : Nat) (r : Rd) (seen : Std.Array U64 1024#usize) (count : Usize)
      (failed : Option tls.Error) (prev : List Tls.Extension), (win r).length ≤ n → Wf r →
      count.val + (win r).length ≤ Usize.max → Marks seen prev → (prev.map (·.etype)).Nodup →
      tls.Extensions.impl.entries_loop r seen count failed ⦃ b a e c f =>
        LoopPost r count failed prev b a e c f ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r seen count failed prev hn hw hmax hm hnd
    rw [tls.Extensions.impl.entries_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      intro h; have := win_pos r hw h; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨rfl, at_end r hw (by omega), rfl, fun hf => ⟨hf, [], by simp, ?_, by simp, by simpa⟩⟩
    simp [List.eq_nil_of_length_eq_zero (show (win r).length = 0 by omega), octs]
  | succ n ih =>
    intro r seen count failed prev hn hw hmax hm hnd
    rw [tls.Extensions.impl.entries_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    by_cases h0 : (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true
    · simp only [h0, ↓reduceIte]
      have hpos := win_pos r hw h0
      step with entry_sound r hw seen prev hm as ⟨out, r1, seen1, h⟩
      obtain ⟨k, hk, hm1, hv⟩ := h
      have hw1 : Wf r1 := wf_moved hw hm1 hk
      have hl1 : (win r1).length = (win r).length - k := length_moved hw hm1 hk
      cases out with
      | Ok u =>
        obtain ⟨hk0, x, hx, hnew, hmarks⟩ := hv rfl
        simp only
        step as ⟨c1, hc1⟩
        refine WP.spec_mono (ih r1 seen1 c1 failed (prev ++ [x]) (by omega) hw1 (by omega) hmarks
          (nodup_snoc prev x hnd hnew)) ?_
        rintro ⟨b, a, e, c, f⟩ h
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨hb, ha, he, hf⟩ := h
        obtain ⟨hb1, he1, ha1⟩ := hm1
        refine ⟨by rw [hb, hb1], by rw [ha, he1], by rw [he, he1], fun hn => ?_⟩
        obtain ⟨hfail, xs, hxs, hflat, hc, hnd'⟩ := hf hn
        refine ⟨hfail, x :: xs, ?_, ?_, ?_, by simpa using hnd'⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx.1
          · exact hxs y hy
        · rw [List.flatMap_cons, hx.2, hflat, win_moved ⟨hb1, he1, ha1⟩, ← octs_append,
            List.take_append_drop]
        · rw [hc, hc1, List.length_cons]; omega
      | Err err =>
        simp only
        step with rest_spec r1 hw1 as ⟨sp, r2, hsp, hm2⟩
        have hw2 : Wf r2 := wf_moved hw1 hm2 (le_refl _)
        have hl2 : (win r2).length = 0 := by rw [length_moved hw1 hm2 (le_refl _)]; omega
        refine WP.spec_mono (loop_drain r2 seen1 count (some err) hw2 hl2) ?_
        rintro ⟨b, a, e, c, f⟩ h
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨hb, ha, he, hf⟩ := h
        obtain ⟨hb1, he1, -⟩ := hm1
        obtain ⟨hb2, he2, -⟩ := hm2
        refine ⟨by rw [hb, hb2, hb1], by rw [ha, he2, he1], by rw [he, he2, he1], fun hn => ?_⟩
        rw [hf] at hn; cases hn
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      have hnil := win_nil r hw h0
      refine ⟨rfl, at_end r hw hnil, rfl, fun hf => ⟨hf, [], by simp, ?_, by simp, by simpa⟩⟩
      simp [List.eq_nil_of_length_eq_zero hnil, octs]

end TlsExtensions
