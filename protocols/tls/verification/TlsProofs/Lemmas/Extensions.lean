import TlsProofs.Lemmas.Bodies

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

/-- `Extensions::entry` on a valid extension of a new type. -/
def EntryDone (r : Rd) (n : Nat) (prev : List Tls.Extension) (x : Tls.Extension)
    (out : core.result.Result Unit tls.Error) (r' : Rd) (seen' : Std.Array U64 1024#usize) : Prop :=
  out = .Ok () ∧ Moved r r' n ∧ Marks seen' (prev ++ [x])

theorem entry_complete (r : Rd) (hw : Wf r) (seen : Std.Array U64 1024#usize)
    (prev : List Tls.Extension) (hm : Marks seen prev) (pre tail : List U8) (x : Tls.Extension)
    (hwin : win r = pre ++ tail) (hx : Tls.extensionG.Parses (octs pre) x)
    (hnew : ∀ y ∈ prev, y.etype ≠ x.etype) :
    tls.Extensions.entry r seen ⦃ out r' seen' => EntryDone r pre.length prev x out r' seen' ⦄ := by
  unfold tls.Extensions.entry
  step with extension_complete r hw pre tail x hwin hx trivial as ⟨out, r1, h⟩
  obtain ⟨v, hv, hm1, hr, -⟩ := h
  subst hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with mark_spec seen v.kind as ⟨out2, seen1, h2⟩
  have hnot : ¬ Has seen v.kind.val := by
    intro hh
    obtain ⟨y, hy, hyn⟩ := (hm v.kind.val (by have := v.kind.hBounds; simpa using this)).mp hh
    apply hnew y hy
    apply UInt16.toNat_inj.mp
    rw [hyn, hr]
  rw [ite_eq_right hnot] at h2
  obtain ⟨rfl, h2⟩ := h2
  try simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨rfl, hm1, marks_snoc seen seen1 prev x v.kind hr hm h2⟩

theorem loop_complete :
    ∀ (xs : List Tls.Extension) (r : Rd) (seen : Std.Array U64 1024#usize) (count : Usize)
      (prev : List Tls.Extension), Wf r → (∀ x ∈ xs, Tls.extensionG.syn x) →
      octs (win r) = xs.flatMap Tls.extensionG.enc → count.val + (win r).length ≤ Usize.max →
      Marks seen prev → ((prev ++ xs).map (·.etype)).Nodup →
      tls.Extensions.impl.entries_loop r seen count none ⦃ b a e c f =>
        LoopDone count xs.length c f ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro r seen count prev hw _ hflat hmax hm hnd
    have hnil : (win r).length = 0 := by
      have := congrArg List.length hflat; simpa using this
    rw [tls.Extensions.impl.entries_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : ¬ (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      intro h; have := win_pos r hw h; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    intro r seen count prev hw hxs hflat hmax hm hnd
    rw [List.flatMap_cons] at hflat
    have hlen : (Tls.extensionG.enc x).length ≤ (win r).length := by
      have := congrArg List.length hflat; simp only [octs_length, List.length_append] at this
      omega
    have hsplit : octs (win r) = octs ((win r).take (Tls.extensionG.enc x).length) ++
        octs ((win r).drop (Tls.extensionG.enc x).length) := by
      rw [← octs_append, List.take_append_drop]
    have hlt : (octs ((win r).take (Tls.extensionG.enc x).length)).length =
        (Tls.extensionG.enc x).length := by
      rw [octs_length, List.length_take]; omega
    have hpre : octs ((win r).take (Tls.extensionG.enc x).length) = Tls.extensionG.enc x := by
      rw [hsplit] at hflat; exact (List.append_inj hflat hlt).1
    have htail : octs ((win r).drop (Tls.extensionG.enc x).length) = xs.flatMap Tls.extensionG.enc := by
      rw [hsplit] at hflat; exact (List.append_inj hflat hlt).2
    have hne' : 4 ≤ (Tls.extensionG.enc x).length := ext_len x
    have hl := left_val r hw
    have hnew : ∀ y ∈ prev, y.etype ≠ x.etype := by
      intro y hy he
      rw [List.map_append, List.nodup_append] at hnd
      obtain ⟨-, -, hd⟩ := hnd
      exact hd _ (List.mem_map_of_mem hy) _ (by simp) he
    rw [tls.Extensions.impl.entries_loop]
    unfold tls.wire.Reader.left
    simp only [bind_ok]
    have h0 : (core.num.Usize.saturating_sub r.end r.at != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e; have := congrArg UScalar.val e; rw [hl] at this
      have h00 : (0#usize).val = 0 := rfl
      omega
    simp only [h0, ↓reduceIte]
    have hpl : ((win r).take (Tls.extensionG.enc x).length).length = (Tls.extensionG.enc x).length := by
      rw [List.length_take]; omega
    step with entry_complete r hw seen prev hm _ _ x (List.take_append_drop _ _).symm
      ⟨hxs x (List.mem_cons_self ..), hpre.symm⟩ hnew as ⟨out, r1, seen1, h⟩
    obtain ⟨rfl, hm1, hmarks⟩ := h
    simp only
    rw [hpl] at hm1
    have hw1 : Wf r1 := wf_moved hw hm1 hlen
    have hl1 : (win r1).length = (win r).length - (Tls.extensionG.enc x).length :=
      length_moved hw hm1 hlen
    step as ⟨c1, hc1⟩
    refine WP.spec_mono (ih r1 seen1 c1 (prev ++ [x]) hw1
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (by rw [win_moved hm1]; exact htail)
      (by omega) hmarks (by simpa using hnd)) ?_
    rintro ⟨b, a, e, c, f⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨hf, hc⟩ := h
    refine ⟨hf, ?_⟩
    rw [hc, hc1, List.length_cons]; omega

/-- What `Extensions::entries` gives: the extensions to the end of the
part, no type twice, and the reader at its end. -/
def EntriesPost (r : Rd) (out : core.result.Result Usize tls.Error) (r' : Rd) : Prop :=
  r'.at = r.end ∧ ∀ c, out = .Ok c → ∃ xs : List Tls.Extension,
    (∀ x ∈ xs, Tls.extensionG.syn x) ∧ xs.flatMap Tls.extensionG.enc = octs (win r) ∧
    c.val = xs.length ∧ Tls.NoDupExts xs

theorem entries_sound (r : Rd) (hw : Wf r) :
    tls.Extensions.impl.entries r ⦃ out r' => EntriesPost r out r' ⦄ := by
  unfold tls.Extensions.impl.entries
  step with loop_sound _ r (Std.Array.repeat 1024#usize 0#u64) 0#usize none [] (le_refl _) hw
    (by have := win_max r hw; simp; omega) marks_nil (by simp) as ⟨b, a, e, c, f, h⟩
  obtain ⟨-, ha, -, hf⟩ := h
  cases f with
  | none =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨ha, fun c' hc' => ?_⟩
    cases hc'
    obtain ⟨-, xs, hxs, hflat, hc, hnd⟩ := hf rfl
    exact ⟨xs, hxs, hflat, by simp at hc; exact hc, by simpa [Tls.NoDupExts] using hnd⟩
  | some err =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ha, fun c' hc' => by cases hc'⟩

/-- `Extensions::entries` on valid extensions, no type twice. -/
def EntriesDone (r : Rd) (n : Nat) (out : core.result.Result Usize tls.Error) (r' : Rd) : Prop :=
  r'.at = r.end ∧ ∃ c, out = .Ok c ∧ c.val = n

theorem loop_end :
    ∀ (n : Nat) (r : Rd) (seen : Std.Array U64 1024#usize) (count : Usize)
      (failed : Option tls.Error) (prev : List Tls.Extension), (win r).length ≤ n → Wf r →
      count.val + (win r).length ≤ Usize.max → Marks seen prev → (prev.map (·.etype)).Nodup →
      tls.Extensions.impl.entries_loop r seen count failed ⦃ b a e c f => a = r.end ⦄ := by
  intro n r seen count failed prev hn hw hmax hm hnd
  refine WP.spec_mono (loop_sound n r seen count failed prev hn hw hmax hm hnd) ?_
  rintro ⟨b, a, e, c, f⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  exact h.2.1

/-- The loop on valid extensions: it stops at the end with every one read. -/
def LoopEnd (r : Rd) (n : Nat) (b : Slice U8) (a e c : Usize) (f : Option tls.Error) : Prop :=
  a = r.end ∧ LoopDone 0#usize n c f

theorem entries_complete (r : Rd) (hw : Wf r) (xs : List Tls.Extension)
    (hxs : ∀ x ∈ xs, Tls.extensionG.syn x) (hflat : octs (win r) = xs.flatMap Tls.extensionG.enc)
    (hnd : Tls.NoDupExts xs) :
    tls.Extensions.impl.entries r ⦃ out r' => EntriesDone r xs.length out r' ⦄ := by
  have hmax : (0#usize).val + (win r).length ≤ Usize.max := by have := win_max r hw; simp; omega
  have hb : tls.Extensions.impl.entries_loop r (Std.Array.repeat 1024#usize 0#u64) 0#usize none
      ⦃ b a e c f => LoopEnd r xs.length b a e c f ⦄ := by
    refine WP.spec_mono (WP.spec_and (loop_complete xs r (Std.Array.repeat 1024#usize 0#u64) 0#usize
      [] hw hxs hflat hmax marks_nil (by simpa [Tls.NoDupExts] using hnd))
      (loop_end _ r (Std.Array.repeat 1024#usize 0#u64) 0#usize none [] (le_refl _) hw hmax
        marks_nil (by simp))) ?_
    rintro ⟨b, a, e, c, f⟩ ⟨h1, h2⟩
    simp only [WP.uncurry'_pair] at h1 h2 ⊢
    exact ⟨h2, h1⟩
  unfold tls.Extensions.impl.entries
  step with hb as ⟨b, a, e, c, f, h⟩
  obtain ⟨h2, rfl, hc⟩ := h
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨h2, c, rfl, by simp at hc; exact hc⟩

/-- `part`: a reader over the next `n` octets, with the same positions; the
reader past them. -/
theorem part_spec (r : Rd) (n : Usize) (hw : Wf r) :
    tls.wire.Reader.part r n ⦃ out r' =>
      if (win r).length < n.val then out = .Err .Cut ∧ r' = r
      else out = .Ok { bytes := r.bytes, «at» := r.at, «end» := r'.at } ∧ Moved r r' n.val ⦄ := by
  unfold tls.wire.Reader.part
  step with span_spec r n hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    simp only [WP.spec_ok, WP.uncurry'_pair, hc, ↓reduceIte, and_self]
  · obtain ⟨rfl, hm⟩ := h
    simp only [WP.spec_ok, WP.uncurry'_pair, hc, ↓reduceIte]
    refine ⟨?_, hm⟩
    rw [hm.1]

/-- An extension block as the spec's: the octets at its span are the
extensions' encodings, its count theirs, and its span exactly as long. -/
def extsIs (b : List U8) (v : tls.Extensions) (es : List Tls.Extension) : Prop :=
  listIs Tls.extensionG b v.entries es ∧
    v.entries.span.end.val - v.entries.span.start.val = (es.flatMap Tls.extensionG.enc).length

theorem extensions_sound2 :
    Sound tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.extsG ⟨0, 2 ^ 16 - 1⟩) Tls.NoDupExts extsIs := by
  intro r hw
  have hl := win_length r hw
  unfold tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with number_spec r 2#usize hw (by rw [v2]; omega) as ⟨out, r1, h⟩
  have hv2 := v2
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by
      rw [hv]; calc _ < 256 ^ (2#usize).val := hlt
        _ ≤ 2 ^ 32 := by rw [v2]; norm_num)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    have hwf1 : Wf r1 := wf_moved hw hm (by omega)
    have hl1 : (win r1).length = (win r).length - (2#usize).val := length_moved hw hm (by omega)
    step with part_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
    split_ifs at h2 with hc2
    · obtain ⟨rfl, rfl⟩ := h2
      err_simp
      exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
    · obtain ⟨rfl, hm2⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.Reader.impl.at]
      have hwq : Wf { bytes := r1.bytes, «at» := r1.at, «end» := r2.at } := by
        have := hwf1.1; have := hwf1.2; have := win_length r1 hwf1
        refine ⟨?_, ?_⟩
        · show r1.at.val ≤ r2.at.val; rw [hm2.2.2]; omega
        · show r2.at.val ≤ r1.bytes.val.length; rw [hm2.2.2]; omega
      have hwinq : win { bytes := r1.bytes, «at» := r1.at, «end» := r2.at } =
          (win r1).take (UScalar.cast .Usize v).val := by
        have := hwf1.1; have := win_length r1 hwf1
        rw [take_win r1 _ (by omega)]; simp only [win, hm2.2.2]
      step with entries_sound _ hwq as ⟨out3, r3, h3⟩
      obtain ⟨hat3, hv3⟩ := h3
      cases out3 with
      | Err e =>
        err_simp
        exact ⟨_, by omega, moved_trans hm hm2, fun v hv => by cases hv⟩
      | Ok c =>
        obtain ⟨xs, hxs, hflat, hc, hnd⟩ := hv3 c rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
          WP.spec_ok, WP.uncurry'_pair]
        refine ⟨_, by omega, moved_trans hm hm2, fun v' hv' => ?_⟩
        cases hv'
        rw [hn] at hc2 hm2 hwinq
        refine ⟨xs, ?_, hnd, ⟨?_, hc⟩, ?_⟩
        · have hp := list_parse Tls.extensionG 0 (2 ^ 16 - 1) r r1 (2#usize).val v.val
            (by rw [v2]; decide) hm (by omega) hv.symm (by omega)
            (by have : v.val < 256 ^ (2#usize).val := by rw [hv]; exact hlt
                rw [v2] at this; omega) hwf1 (by omega) xs hxs (by rw [hflat, hwinq])
          rw [hn]
          exact hp
        · show octs (seg r.bytes.val r1.at.val r3.at.val) = _
          rw [hat3, ← hm.1, hflat]
          simp only [win]
        · show r3.at.val - r1.at.val = _
          rw [hflat, octs_length, hwinq, take_len r1 _ (by omega), hat3]
          show r2.at.val - r1.at.val = v.val
          rw [hm2.2.2]; omega

theorem extensions_sound :
    Sound tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.extsG ⟨0, 2 ^ 16 - 1⟩) Tls.NoDupExts
      (fun b v es => listIs Tls.extensionG b v.entries es) := by
  intro r hw
  refine WP.spec_mono (extensions_sound2 r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨k, hk, hm, hv⟩ := h
  refine ⟨k, hk, hm, fun v hv' => ?_⟩
  obtain ⟨x, hx, hp, hr, -⟩ := hv v hv'
  exact ⟨x, hx, hp, hr⟩

theorem extensions_complete2 :
    Complete tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.extsG ⟨0, 2 ^ 16 - 1⟩) Tls.NoDupExts extsIs := by
  intro r hw pre tail xs hwin hx hnd
  have hl := win_length r hw
  obtain ⟨hpre, hsyn, -, hle⟩ := listVec_parts Tls.extensionG 0 (2 ^ 16 - 1) 2 (by decide) pre xs hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail 2 _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with number_spec r 2#usize hw (by rw [v2]; omega) as ⟨out, r1, h⟩
  try rw [v2] at h
  have hc1 : ¬ (win r).length < 2 := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap Tls.extensionG.enc).length := by
    rw [cast_usize_val v (by rw [hv]; omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - 2 := length_moved hw hm (by omega)
  step with part_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
  have hc2 : ¬ (win r1).length < (UScalar.cast .Usize v).val := by omega
  simp only [hc2, ↓reduceIte] at h2
  obtain ⟨rfl, hm2⟩ := h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.Reader.impl.at]
  have hwq : Wf { bytes := r1.bytes, «at» := r1.at, «end» := r2.at } := by
    have := hwf1.1; have := hwf1.2; have := win_length r1 hwf1
    refine ⟨?_, ?_⟩
    · show r1.at.val ≤ r2.at.val; rw [hm2.2.2]; omega
    · show r2.at.val ≤ r1.bytes.val.length; rw [hm2.2.2]; omega
  have hwinq : win { bytes := r1.bytes, «at» := r1.at, «end» := r2.at } =
      (win r1).take (UScalar.cast .Usize v).val := by
    have := hwf1.1; have := win_length r1 hwf1
    rw [take_win r1 _ (by omega)]; simp only [win, hm2.2.2]
  step with entries_complete _ hwq xs hsyn (by rw [hwinq, hcn, win_moved hm, hbody]) hnd
    as ⟨out3, r3, h3⟩
  obtain ⟨hat3, c, hc3, hcount⟩ := h3
  subst hc3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
    WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ⟨?_, hcount⟩, ?_⟩
  · have := moved_trans hm hm2
    rw [hcn, hlen] at this
    exact this
  · show octs (seg r.bytes.val r1.at.val r3.at.val) = _
    rw [hat3, ← hm.1]
    have : octs (win { bytes := r1.bytes, «at» := r1.at, «end» := r2.at }) =
        xs.flatMap Tls.extensionG.enc := by rw [hwinq, hcn, win_moved hm, hbody]
    rw [← this]
    simp only [win]
  · show r3.at.val - r1.at.val = _
    rw [hat3]
    show r2.at.val - r1.at.val = _
    rw [hm2.2.2, hcn]; omega

theorem extensions_complete :
    Complete tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.extsG ⟨0, 2 ^ 16 - 1⟩) Tls.NoDupExts
      (fun b v es => listIs Tls.extensionG b v.entries es) := by
  intro r hw pre tail xs hwin hx hnd
  refine WP.spec_mono (extensions_complete2 r hw pre tail xs hwin hx hnd) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, hm, hr, -⟩ := h
  exact ⟨v, hv, hm, hr⟩


end TlsExtensions
