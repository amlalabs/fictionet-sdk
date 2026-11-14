import Checksum.Funs
import Ip.Checksum
import Ip.Header

open Aeneas Aeneas.Std Result ControlFlow

namespace ChecksumProofs

def Equivalent (a b : Nat) : Prop :=
  a % 65535 = b % 65535 ∧ (a = 0 ↔ b = 0)

private theorem equivalent_refl (a : Nat) : Equivalent a a := ⟨rfl, Iff.rfl⟩

private theorem equivalent_trans {a b c : Nat}
    (h : Equivalent a b) (h' : Equivalent b c) : Equivalent a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

private theorem equivalent_add {a b : Nat} (h : Equivalent a b) (c : Nat) :
    Equivalent (a + c) (b + c) := by
  obtain ⟨hm, hz⟩ := h
  constructor
  · omega
  · omega

private theorem equivalent_rep {a b : Nat} (h : Equivalent a b) :
    Ip.Checksum.rep a = Ip.Checksum.rep b := Ip.Checksum.rep_congr h.1 h.2

private theorem byte_or (a b : Nat) (hb : b < 256) :
    b ||| (a * 256) = a * 256 + b := by
  rw [Nat.or_comm]
  simpa [Nat.mul_comm] using (Nat.two_pow_add_eq_or_of_lt (i := 8) hb a).symm

private theorem be16_val (a b : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a, b])).val =
      a.val * 256 + b.val := by
  change (BitVec.fromLEBytes [b.bv, a.bv]).toNat = _
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil,
    BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.zero_mod, Nat.zero_mul, Nat.or_zero]
  have ha := a.hmax
  have hb := b.hmax
  change a.val < 256 at ha
  change b.val < 256 at hb
  simp only [UScalar.val] at ha hb ⊢
  simp (disch := omega) only [Nat.mod_eq_of_lt, byte_or]

private theorem be32_val (a b c d : U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val =
      a.val * 16777216 + b.val * 65536 + c.val * 256 + d.val := by
  change (BitVec.fromLEBytes [d.bv, c.bv, b.bv, a.bv]).toNat = _
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil,
    BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.zero_mod, Nat.zero_mul, Nat.or_zero]
  have ha := a.hmax
  have hb := b.hmax
  have hc := c.hmax
  have hd := d.hmax
  change a.val < 256 at ha
  change b.val < 256 at hb
  change c.val < 256 at hc
  change d.val < 256 at hd
  simp only [UScalar.val] at ha hb hc hd ⊢
  simp (disch := omega) only [Nat.mod_eq_of_lt, byte_or]
  ring

private theorem rep_step (n : Nat) :
    Ip.Checksum.rep (n % 65536 + n / 65536) = Ip.Checksum.rep n := by
  apply Ip.Checksum.rep_congr <;> omega


/-! ## The model's word sum, split as the code splits it -/

/-- A big-endian 32-bit word of four octets, as `Ip.Checksum.quads` reads it. -/
def word : List Nat → Nat
  | [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | _ => 0

private theorem four_bytes {xs : List U8} (h : 4 ≤ xs.length) :
    ∃ a b c d rest, xs = a :: b :: c :: d :: rest := by
  match xs, h with
  | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩

private theorem quads_short (l : List Nat) (h : l.length < 4) :
    Ip.Checksum.quads l = (0, l) := by
  match l, h with
  | [], _ => simp [Ip.Checksum.quads]
  | [_], _ => simp [Ip.Checksum.quads]
  | [_, _], _ => simp [Ip.Checksum.quads]
  | [_, _, _], _ => simp [Ip.Checksum.quads]

private theorem quads_cons (a b c d : Nat) (rest : List Nat) :
    Ip.Checksum.quads (a :: b :: c :: d :: rest) =
      (word [a, b, c, d] + (Ip.Checksum.quads rest).1, (Ip.Checksum.quads rest).2) := by
  simp [Ip.Checksum.quads, word]

/-- Whole words before a word boundary add separately from what follows. -/
private theorem quads_append (n : Nat) (l1 l2 : List Nat) (h : l1.length = 4 * n) :
    (Ip.Checksum.quads (l1 ++ l2)).1 = (Ip.Checksum.quads l1).1 + (Ip.Checksum.quads l2).1 ∧
    (Ip.Checksum.quads (l1 ++ l2)).2 = (Ip.Checksum.quads l2).2 := by
  induction n generalizing l1 with
  | zero =>
    have : l1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [Ip.Checksum.quads]
  | succ n ih =>
    match l1, h with
    | a :: b :: c :: d :: rest, h =>
      have ih' := ih rest (by simp at h; omega)
      simp only [List.cons_append, quads_cons, ih'.1, ih'.2]
      exact ⟨ by omega, trivial ⟩

/-- What `chunks_exact(4)` gives: its chunks are the words `quads` adds, and
its remainder is what `quads` leaves. -/
private theorem quads_chunks (l : List U8) :
    (Ip.Checksum.quads (l.map UScalar.val)).1 =
      ((List.toChunksExact 4 (by decide) l).1.map (fun c => word (c.map UScalar.val))).sum ∧
    (Ip.Checksum.quads (l.map UScalar.val)).2 =
      (List.toChunksExact 4 (by decide) l).2.map UScalar.val ∧
    (∀ c ∈ (List.toChunksExact 4 (by decide) l).1, c.length = 4) ∧
    (List.toChunksExact 4 (by decide) l).1.length = l.length / 4 := by
  rw [List.toChunksExact.eq_1]
  split
  · next h =>
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, true_and]
    rw [quads_short _ (by simpa using h)]
    refine ⟨ rfl, rfl, ?_ ⟩
    omega
  · next h =>
    obtain ⟨a, b, c, d, rest, rfl⟩ := four_bytes (by omega : 4 ≤ l.length)
    obtain ⟨h1, h2, h3, h4⟩ := quads_chunks rest
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, quads_cons, List.sum_cons, List.mem_cons, List.length_cons]
    refine ⟨by rw [h1], h2, ?_, by rw [h4]; omega⟩
    rintro x (rfl | hx)
    · rfl
    · exact h3 x hx
termination_by l.length

/-- `quads` leaves the bytes after the last whole word. -/
private theorem quads_rest (l : List Nat) :
    (Ip.Checksum.quads l).2 = l.drop (l.length / 4 * 4) ∧ (Ip.Checksum.quads l).2.length < 4 := by
  match l with
  | a :: b :: c :: d :: rest =>
    have ih := quads_rest rest
    simp only [quads_cons, List.length_cons]
    have : (rest.length + 1 + 1 + 1 + 1) / 4 * 4 = rest.length / 4 * 4 + 4 := by omega
    rw [this]
    simpa using ih
  | [] => simp [Ip.Checksum.quads]
  | [_] => simp [Ip.Checksum.quads]
  | [_, _] => simp [Ip.Checksum.quads]
  | [_, _, _] => simp [Ip.Checksum.quads]
termination_by l.length

private theorem word_le (c : List U8) (h : c.length = 4) : word (c.map UScalar.val) ≤ 4294967295 := by
  match c, h with
  | [a, b, c, d], _ =>
    have ha := a.hmax
    have hb := b.hmax
    have hc := c.hmax
    have hd := d.hmax
    simp only [List.map_cons, List.map_nil, word]
    scalar_tac

/-! ## The translated code -/

theorem block_spec : checksum.checksum.BLOCK ⦃ b => b.val = 1073741824 ⦄ := by
  unfold checksum.checksum.BLOCK
  have hsize : Usize.size = 2 ^ System.Platform.numBits := by simp [Usize.size, Usize.numBits]
  step as ⟨ b, hb, _ ⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  · rw [hb, hsize]
    rcases System.Platform.numBits_eq with h | h <;> simp [h, Nat.shiftLeft_eq]

private theorem be32_array (w : Array U8 4#usize) :
    (core.num.U32.from_be_bytes w).val = word (w.val.map UScalar.val) := by
  have hl := w.property
  match hw : w.val, hl with
  | [a, b, c, d], _ =>
    have : w = Array.make 4#usize [a, b, c, d] :=
      Aeneas.Std.Array.ext _ _ (by rw [hw, Array.make_val])
    rw [this, be32_val]
    simp [word]

/-- A slice iterator gives the element at its index, if any, and moves past it. -/
private theorem next_spec (it : core.slice.iter.Iter (Array U8 4#usize)) :
    core.slice.iter.IteratorSliceIter.next it ⦃ o it' =>
      it'.slice = it.slice ∧ o = it.slice.val[it.i]? ∧
      it'.i = if it.i < it.slice.val.length then it.i + 1 else it.i ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · next h =>
    have h' : it.i < it.slice.val.length := by scalar_tac
    simp [WP.spec_ok, h']
    rfl
  · next h =>
    have h' : ¬ it.i < it.slice.val.length := by scalar_tac
    simp [WP.spec_ok, h']

theorem words_loop_spec (iter : core.slice.iter.Iter (Array U8 4#usize)) (acc : U64)
    (hroom : acc.val + (iter.slice.val.length - iter.i) * 4294967295 ≤ U64.max) :
    checksum.checksum.words_loop iter acc ⦃ r =>
      r.val = acc.val +
        ((iter.slice.val.drop iter.i).map (fun w => word (w.val.map UScalar.val))).sum ∧
      r.val ≤ acc.val + (iter.slice.val.length - iter.i) * 4294967295 ⦄ := by
  unfold checksum.checksum.words_loop
  apply loop.spec_decr_nat (fun x => x.1.slice.val.length - x.1.i)
    (fun x => x.1.slice = iter.slice ∧
      x.2.val + (x.1.slice.val.length - x.1.i) * 4294967295 ≤
        acc.val + (iter.slice.val.length - iter.i) * 4294967295 ∧
      x.2.val + ((x.1.slice.val.drop x.1.i).map (fun w => word (w.val.map UScalar.val))).sum =
        acc.val + ((iter.slice.val.drop iter.i).map (fun w => word (w.val.map UScalar.val))).sum)
  · rintro ⟨ it, current ⟩ ⟨ hslice, hr, hs ⟩
    dsimp only at hslice hr hs ⊢
    unfold checksum.checksum.words_loop.body
    step with next_spec as ⟨ o, it', hsl, ho, hi' ⟩
    by_cases hlt : it.i < it.slice.val.length
    · rw [List.getElem?_eq_getElem hlt] at ho
      subst ho
      simp only [hlt, ite_true] at hi'
      rw [List.drop_eq_getElem_cons hlt] at hs
      simp only [List.map_cons, List.sum_cons] at hs
      have hword := be32_array it.slice.val[it.i]
      have hwle : word ((it.slice.val[it.i]).val.map UScalar.val) ≤ 4294967295 := by
        rw [← hword]
        scalar_tac
      have hcast : (UScalar.cast .U64 (core.num.U32.from_be_bytes it.slice.val[it.i])).val =
          word ((it.slice.val[it.i]).val.map UScalar.val) := by
        rw [UScalar.cast_val_eq, hword]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      simp only [lift, bind_ok]
      step as ⟨ next, hnext ⟩
      refine ⟨ by rw [hsl, hslice], ?_, ?_, ?_ ⟩
      · rw [hnext, hcast, hsl, hi']
        omega
      · rw [hnext, hcast, hsl, hi', ← hs]
        omega
      · rw [hsl, hi']
        omega
    · rw [List.getElem?_eq_none (by omega)] at ho
      subst ho
      rw [List.drop_eq_nil_of_le (by omega)] at hs
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hs
      simp only [WP.spec_ok]
      have : it.slice.val.length - it.i = 0 := by omega
      rw [this] at hr
      exact ⟨ hs, by omega ⟩
  · exact ⟨ rfl, le_refl _, rfl ⟩

private theorem fold32 (acc : U64) (low high : U64)
    (hlow : low.val = acc.val % 4294967296) (hhigh : high.val = acc.val / 4294967296) :
    Equivalent (low.val + high.val) acc.val ∧ low.val + high.val < 8589934592 := by
  have hdiv := Nat.div_add_mod acc.val 4294967296
  have hr := Nat.mod_lt acc.val (by decide : 4294967296 > 0)
  have hacc : acc.val < 18446744073709551616 := by scalar_tac
  rw [hlow, hhigh]
  generalize acc.val / 4294967296 = q at *
  generalize acc.val % 4294967296 = r at *
  rw [← hdiv]
  unfold Equivalent
  refine ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩ <;> omega

theorem words_spec (acc : U64) (data : Slice U8) (hlen : data.length ≤ 1073741824) :
    checksum.checksum.words acc data ⦃ r =>
      Equivalent r.val (acc.val + (Ip.Checksum.quads (data.val.map UScalar.val)).1) ∧
      r.val < 8589934592 + 268435456 * 4294967295 ⦄ := by
  unfold checksum.checksum.words
  step as ⟨ low, hlow ⟩
  have hlow' : low.val = acc.val % 4294967296 := by
    simp only [UScalar.val_and] at hlow
    change low.val = acc.val &&& (2 ^ 32 - 1) at hlow
    simpa only [Nat.and_two_pow_sub_one_eq_mod] using hlow
  step as ⟨ high, hhigh, _ ⟩
  have hhigh' : high.val = acc.val / 4294967296 := by
    simpa [Nat.shiftRight_eq_div_pow] using hhigh
  obtain ⟨ hequiv, hsmall ⟩ := fold32 acc low high hlow' hhigh'
  step as ⟨ folded, hfolded ⟩
  obtain ⟨ hq1, hq2, hq3, hq4 ⟩ := quads_chunks data.val
  simp only [core.slice.Slice.as_chunks, show 0 < (4#usize).val by decide, ↓reduceDIte,
    bind_ok]
  step as ⟨ iter, hiter, hi ⟩
  have hwords : (iter.slice.val.drop iter.i).map (fun w => word (w.val.map UScalar.val)) =
      (List.toChunksExact 4 (by decide) data.val).1.map (fun c => word (c.map UScalar.val)) := by
    rw [hiter, hi]
    simp
  have hcount : iter.slice.val.length - iter.i = data.val.length / 4 := by
    rw [hiter, hi]
    simp [hq4]
  step with words_loop_spec as ⟨ r, hr, hrle ⟩
  rw [hwords, ← hq1] at hr
  rw [hcount] at hrle
  refine ⟨ ?_, ?_ ⟩
  · rw [hr, hfolded]
    exact equivalent_add hequiv _
  · have : data.val.length / 4 ≤ 268435456 := by scalar_tac
    have := Nat.mul_le_mul_right 4294967295 this
    omega

@[step]
theorem sum_loop_spec (acc : U64) (data : Slice U8) :
    checksum.checksum.sum_loop acc data ⦃ r =>
      r.2.val.length ≤ 1073741824 ∧
      (Ip.Checksum.quads (r.2.val.map UScalar.val)).2 =
        (Ip.Checksum.quads (data.val.map UScalar.val)).2 ∧
      Equivalent (r.1.val + (Ip.Checksum.quads (r.2.val.map UScalar.val)).1)
        (acc.val + (Ip.Checksum.quads (data.val.map UScalar.val)).1) ⦄ := by
  unfold checksum.checksum.sum_loop
  apply loop.spec_decr_nat (fun x => x.2.val.length)
    (fun x => (Ip.Checksum.quads (x.2.val.map UScalar.val)).2 =
        (Ip.Checksum.quads (data.val.map UScalar.val)).2 ∧
      Equivalent (x.1.val + (Ip.Checksum.quads (x.2.val.map UScalar.val)).1)
        (acc.val + (Ip.Checksum.quads (data.val.map UScalar.val)).1))
  · rintro ⟨ current, bytes ⟩ ⟨ hrest, hinv ⟩
    dsimp only
    unfold checksum.checksum.sum_loop.body
    step with block_spec as ⟨ block, hblock ⟩
    split
    · next hbig =>
      step as ⟨ first, after, hfirstlen, hafterlen, hfirst, hafter ⟩
      step with words_spec as ⟨ next, hnext, _ ⟩
      have hsplit : bytes.val.map UScalar.val =
          first.val.map UScalar.val ++ after.val.map UScalar.val := by
        rw [hfirst, hafter, ← List.map_append, List.take_append_drop]
      have happ := quads_append (1073741824 / 4) (first.val.map UScalar.val)
        (after.val.map UScalar.val) (by simp only [List.length_map]; scalar_tac)
      refine ⟨ ?_, ?_, ?_ ⟩
      · rw [← hrest, hsplit, happ.2]
      · apply equivalent_trans _ hinv
        rw [hsplit, happ.1]
        have h := equivalent_add hnext (Ip.Checksum.quads (after.val.map UScalar.val)).1
        simpa only [Nat.add_assoc] using h
      · scalar_tac
    · next hsmall =>
      simp only [WP.spec_ok]
      exact ⟨ by scalar_tac, hrest, hinv ⟩
  · exact ⟨ rfl, equivalent_refl _ ⟩

@[step]
theorem sum_spec (acc : U64) (data : Slice U8) :
    checksum.checksum.sum acc data ⦃ result =>
      Equivalent result.val (Ip.Checksum.sum acc.val (data.val.map UScalar.val)) ⦄ := by
  unfold checksum.checksum.sum
  step as ⟨ acc1, data1, hlen1, hrest1, hequiv1 ⟩
  step with words_spec as ⟨ acc2, hequiv2, hbound2 ⟩
  step as ⟨ quot, hquot ⟩
  step as ⟨ cut, hcut ⟩
  step as ⟨ rest, hrestv, _ ⟩
  obtain ⟨ hqr, hqlen ⟩ := quads_rest (data1.val.map UScalar.val)
  have hrestq : rest.val.map UScalar.val = (Ip.Checksum.quads (data1.val.map UScalar.val)).2 := by
    rw [hqr, hrestv, List.map_drop, List.length_map, hcut, hquot, Slice.len_val]
  rw [hrest1] at hrestq
  have hmodel : Ip.Checksum.sum acc.val (data.val.map UScalar.val) =
      (acc.val + (Ip.Checksum.quads (data.val.map UScalar.val)).1) +
        ((Ip.Checksum.pairs (rest.val.map UScalar.val)).1 +
          Ip.Checksum.odd (Ip.Checksum.pairs (rest.val.map UScalar.val)).2) := by
    simp only [Ip.Checksum.sum, hrestq]
    omega
  have hacc := equivalent_trans hequiv2 hequiv1
  rw [hmodel]
  have hlen : rest.val.length < 4 := by
    have := congrArg List.length hrestq
    simp only [List.length_map] at this
    rw [this, ← hrest1]
    exact hqlen
  have hlenv : rest.len.val = rest.val.length := Slice.len_val rest
  have hsize : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
  have hbound : acc2.val + 65535 + 65280 ≤ U64.max := by rw [U64.max_eq]; omega
  rcases hshape : rest.val with _ | ⟨ a, _ | ⟨ b, _ | ⟨ c, _ | ⟨ d, tail ⟩ ⟩ ⟩ ⟩
  · rw [hshape] at hlenv
    have hshort : ¬ (rest.len ≥ 2#usize) := by scalar_tac
    simp only [hshort, ite_false, bind_ok]
    step as ⟨ parity, hparity ⟩
    have heven : ¬ (parity = 1#usize) := by scalar_tac
    simp only [heven, ite_false, WP.spec_ok]
    simpa [Ip.Checksum.pairs, Ip.Checksum.odd] using hacc
  · rw [hshape] at hlenv
    have hshort : ¬ (rest.len ≥ 2#usize) := by scalar_tac
    simp only [hshort, ite_false, bind_ok]
    step as ⟨ parity, hparity ⟩
    have hodd : parity = 1#usize := by scalar_tac
    simp only [hodd, ite_true]
    step as ⟨ lastIndex, hlastIndex ⟩
    step as ⟨ last, hlast ⟩
    have hlast' : last = a := by simpa [hshape, hlastIndex, hlenv] using hlast
    subst hlast'
    simp only [lift, bind_ok]
    step as ⟨ shifted, hshifted, _ ⟩
    step as ⟨ result, hresult ⟩
    have hl : last.val < 256 := by scalar_tac
    have h := equivalent_add hacc (last.val * 256)
    rw [hresult, hshifted, UScalar.cast_val_eq, hsize]
    simpa [Ip.Checksum.pairs, Ip.Checksum.odd, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show last.val < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show last.val * 256 < 18446744073709551616 by omega)] using h
  · rw [hshape] at hlenv
    have hlong : rest.len ≥ 2#usize := by scalar_tac
    simp only [hlong, ite_true]
    step as ⟨ first, hfirst ⟩
    step as ⟨ second, hsecond ⟩
    have hfirst' : first = a := by simpa [hshape] using hfirst
    have hsecond' : second = b := by simpa [hshape] using hsecond
    subst hfirst' hsecond'
    simp only [lift, bind_ok]
    step as ⟨ paired, hpaired ⟩
    step as ⟨ parity, hparity ⟩
    have heven : ¬ (parity = 1#usize) := by scalar_tac
    simp only [heven, ite_false, WP.spec_ok]
    have hf : first.val < 256 := by scalar_tac
    have hs : second.val < 256 := by scalar_tac
    have h := equivalent_add hacc (first.val * 256 + second.val)
    rw [hpaired, UScalar.cast_val_eq, be16_val]
    simpa [Ip.Checksum.pairs, Ip.Checksum.odd, Nat.add_assoc,
      Nat.mod_eq_of_lt (show first.val * 256 + second.val < 18446744073709551616 by omega)] using h
  · rw [hshape] at hlenv
    have hlong : rest.len ≥ 2#usize := by scalar_tac
    simp only [hlong, ite_true]
    step as ⟨ first, hfirst ⟩
    step as ⟨ second, hsecond ⟩
    have hfirst' : first = a := by simpa [hshape] using hfirst
    have hsecond' : second = b := by simpa [hshape] using hsecond
    subst hfirst' hsecond'
    simp only [lift, bind_ok]
    step as ⟨ paired, hpaired ⟩
    step as ⟨ parity, hparity ⟩
    have hodd : parity = 1#usize := by scalar_tac
    simp only [hodd, ite_true]
    step as ⟨ lastIndex, hlastIndex ⟩
    step as ⟨ last, hlast ⟩
    have hlast' : last = c := by simpa [hshape, hlastIndex, hlenv] using hlast
    subst hlast'
    step as ⟨ shifted, hshifted, _ ⟩
    step as ⟨ result, hresult ⟩
    have hf : first.val < 256 := by scalar_tac
    have hs : second.val < 256 := by scalar_tac
    have hl : last.val < 256 := by scalar_tac
    have h := equivalent_add hacc (first.val * 256 + second.val + last.val * 256)
    rw [hresult, hshifted, hpaired, UScalar.cast_val_eq, UScalar.cast_val_eq, be16_val, hsize]
    simpa [Ip.Checksum.pairs, Ip.Checksum.odd, Nat.shiftLeft_eq, Nat.add_assoc,
      Nat.mod_eq_of_lt (show last.val < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show last.val * 256 < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show first.val * 256 + second.val < 18446744073709551616 by omega)] using h
  · have := congrArg List.length hshape
    simp only [List.length_cons] at this
    omega


@[step]
theorem fold_loop_spec (acc : U64) :
    checksum.checksum.fold_loop acc ⦃ result =>
      result.val = Ip.Checksum.rep acc.val ⦄ := by
  unfold checksum.checksum.fold_loop
  apply loop.spec_decr_nat (fun x => x.val)
    (fun x => Ip.Checksum.rep x.val = Ip.Checksum.rep acc.val)
  · intro x hx
    unfold checksum.checksum.fold_loop.body
    step as ⟨ shifted, hshifted, _ ⟩
    have hshift : shifted.val = x.val / 65536 := by
      simpa [Nat.shiftRight_eq_div_pow] using hshifted
    split
    · step as ⟨ masked, hmasked, _ ⟩
      have hmask : masked.val = x.val % 65536 := by
        simp only [UScalar.val_and] at hmasked
        change masked.val = x.val &&& (2 ^ 16 - 1) at hmasked
        simpa only [Nat.and_two_pow_sub_one_eq_mod] using hmasked
      step as ⟨ next, hnext ⟩
      constructor
      · rw [hnext, hmask, hshift, rep_step]
        exact hx
      · scalar_tac
    · simp only [WP.spec_ok]
      have hsmall : x.val < 65536 := by scalar_tac
      have hrep : Ip.Checksum.rep x.val = x.val := by
        unfold Ip.Checksum.rep
        split <;> omega
      omega
  · rfl

@[step]
theorem fold_spec (acc : U64) :
    checksum.checksum.fold acc ⦃ result =>
      result.val = Ip.Checksum.fold acc.val ⦄ := by
  unfold checksum.checksum.fold
  step as ⟨ folded, hfolded ⟩
  step as ⟨ casted, hcasted ⟩
  subst casted
  have hsmall := Ip.Checksum.rep_lt acc.val
  change (~~~ (folded.bv.setWidth 16)).toNat = Ip.Checksum.fold acc.val
  rw [BitVec.toNat_not, BitVec.toNat_setWidth]
  change 65535 - folded.val % 65536 = Ip.Checksum.fold acc.val
  rw [hfolded, Nat.mod_eq_of_lt hsmall]
  simp only [Ip.Checksum.fold, Ip.Checksum.foldNat_eq_rep]

@[step]
theorem update_spec (hc old new : U16) :
    checksum.checksum.update hc old new ⦃ result =>
      result.val = Ip.Checksum.fold (65535 - hc.val + (65535 - old.val) + new.val) ⦄ := by
  unfold checksum.checksum.update
  simp only [lift]
  have hhc : (~~~hc).val = 65535 - hc.val := by
    change (~~~hc.bv).toNat = 65535 - hc.bv.toNat
    rw [BitVec.toNat_not]
  have hold : (~~~old).val = 65535 - old.val := by
    change (~~~old.bv).toNat = 65535 - old.bv.toNat
    rw [BitVec.toNat_not]
  step as ⟨ subtotal, hsubtotal ⟩
  step as ⟨ total, htotal ⟩
  step as ⟨ result, hresult ⟩
  rw [hresult]
  congr 1
  simp only [htotal, hsubtotal, core.convert.num.FromU64U16.from_val_eq, hhc, hold]

@[step]
theorem checksum_spec (data : Slice U8) :
    checksum.checksum.checksum data ⦃ result =>
      result.val = Ip.Checksum.checksum (data.val.map UScalar.val) ⦄ := by
  unfold checksum.checksum.checksum
  step as ⟨ accumulated, hsum ⟩
  step as ⟨ result, hfold ⟩
  have hoctets : Ip.Checksum.Octets (data.val.map UScalar.val) := by
    intro b hb
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hb
    exact byte.hmax
  change Equivalent accumulated.val (Ip.Checksum.sum 0 (data.val.map UScalar.val)) at hsum
  rw [hfold, Ip.Checksum.fold, Ip.Checksum.foldNat_eq_rep, equivalent_rep hsum]
  have h := Ip.Checksum.rust_checksum (data.val.map UScalar.val) hoctets
  simpa only [Ip.Checksum.fold, Ip.Checksum.foldNat_eq_rep] using h

/-- The translated update supplies the checksum bytes in the existing
recomputation theorem. The byte reads and packet mutation remain outside
this theorem's translated boundary. -/
theorem update_is_recompute (hc old new : U16)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Nat) (rest : List Nat)
    (hb : Ip.Checksum.Octets [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11])
    (hr : Ip.Checksum.Octets rest) (hv : b0 / 16 = 4) (ht : 1 < b8)
    (hverify : Ip.Checksum.checksum
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] ++ rest) = 0)
    (hhc : hc.val = b10 * 256 + b11)
    (hold : old.val = b8 * 256 + b9)
    (hnew : new.val = (b8 - 1) * 256 + b9) :
    checksum.checksum.update hc old new ⦃ result =>
      [b0, b1, b2, b3, b4, b5, b6, b7, b8 - 1, b9,
        result.val / 256, result.val % 256] ++ rest =
      Ip.Header.setHeaderChecksum
        ([b0, b1, b2, b3, b4, b5, b6, b7, b8 - 1, b9, b10, b11] ++ rest) ⦄ := by
  step with update_spec as ⟨ result, hresult ⟩
  have heq : result.val = Ip.Header.hopChecksum b8 b9 b10 b11 := by
    simpa only [hhc, hold, hnew, Ip.Header.hopChecksum, Ip.Header.be16] using hresult
  rw [heq]
  exact Ip.Header.hop_is_recompute b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    rest hb hr hv ht hverify

end ChecksumProofs

#print axioms ChecksumProofs.fold_spec
#print axioms ChecksumProofs.words_spec
#print axioms ChecksumProofs.sum_spec
#print axioms ChecksumProofs.checksum_spec
#print axioms ChecksumProofs.update_spec
#print axioms ChecksumProofs.update_is_recompute
