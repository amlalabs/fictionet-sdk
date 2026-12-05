import DnsRData
import DnsEncWalkDefs

/-! # `Walk::octets` over a clean run

`Walk::octets` takes the octets up to the next name field or the end in
runs: `DataRule::run_length` octets at a time (fewer at the end), passing
all but the last with `DataRule::skip` and checking the last with
`DataRule::plain_byte`. Over octets `plain_byte` takes one at a time
(`Clean`), stopping at a name field or the end, it returns what the
octet-by-octet pass ends with. -/


open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

/-! ## Scalars -/

theorem exists_usize (n : Nat) (h : n ≤ Usize.max) : ∃ u : Usize, u.val = n :=
  ⟨DnsRData.mkUsize n, DnsRData.mkUsize_val n h⟩

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.sub_bv_spec (x := x) (y := y) h)
  exact ⟨z, hz, by simpa using hv.1⟩

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, by simpa using hv⟩

/-! ## Clean -/

theorem clean_nil_eq {r : dns_message.DataRule} {a : Usize} {r' : dns_message.DataRule}
    (h : Clean r a [] r') : r' = r := by
  cases h; rfl

theorem clean_head {r : dns_message.DataRule} {a : Usize} {b : U8} {xs : List U8}
    {r' : dns_message.DataRule} (h : Clean r a (b :: xs) r') :
    dns_message.DataRule.at_name r = ok false ∧ (∀ e, r ≠ .Failed e) ∧
      ∃ (r1 : dns_message.DataRule) (a1 : Usize),
        dns_message.DataRule.plain_byte r b a = ok (.Ok (), r1) ∧ a1.val = a.val + 1 ∧
        Clean r1 a1 xs r' := by
  cases h with
  | cons _ _ a1 _ _ r1 _ hnf hn hp ha h => exact ⟨hn, hnf, r1, a1, hp, ha, h⟩

theorem clean_one (r : dns_message.DataRule) (a : Usize) (b : U8) (r1 : dns_message.DataRule)
    (hnf : ∀ e, r ≠ .Failed e) (hn : dns_message.DataRule.at_name r = ok false)
    (hp : dns_message.DataRule.plain_byte r b a = ok (.Ok (), r1)) (hb : a.val + 1 ≤ Usize.max) :
    Clean r a [b] r1 := by
  obtain ⟨a1, ha1⟩ := exists_usize (a.val + 1) hb
  exact Clean.cons r a a1 b [] r1 r1 hnf hn hp ha1 (Clean.nil r1 a1)

theorem clean_det {r : dns_message.DataRule} {a : Usize} {xs : List U8}
    {r1 r2 : dns_message.DataRule} (h1 : Clean r a xs r1) (h2 : Clean r a xs r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | nil r a => exact (clean_nil_eq h2).symm
  | cons r a a1 b xs r1 r' hnf hn hp ha h ih =>
    cases h2 with
    | cons _ _ a1' _ _ r1' _ _ _ hp' ha' h' =>
      have e1 : r1 = r1' := by
        have := hp.symm.trans hp'
        simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at this
        exact this
      subst e1
      have ea : a1 = a1' := UScalar.eq_of_val_eq (by omega)
      subst ea
      exact ih h'

theorem clean_append (xs ys : List U8) :
    ∀ {r : dns_message.DataRule} {a : Usize} {r2 : dns_message.DataRule} (a' : Usize),
      a'.val = a.val + xs.length →
      (Clean r a (xs ++ ys) r2 ↔ ∃ r1, Clean r a xs r1 ∧ Clean r1 a' ys r2) := by
  induction xs with
  | nil =>
    intro r a r2 a' ha'
    have e : a = a' := UScalar.eq_of_val_eq (by simp at ha'; omega)
    subst e
    constructor
    · intro h; exact ⟨r, Clean.nil r a, h⟩
    · rintro ⟨r1, h1, h2⟩
      have := clean_nil_eq h1
      subst this; exact h2
  | cons b xs ih =>
    intro r a r2 a' ha'
    constructor
    · intro h
      cases h with
      | cons _ _ a1 _ _ r1 _ hnf hn hp ha h =>
        obtain ⟨r3, h3, h4⟩ := (ih (r := r1) (a := a1) (r2 := r2) a' (by simp at ha' ⊢; omega)).mp h
        exact ⟨r3, Clean.cons r a a1 b xs r1 r3 hnf hn hp ha h3, h4⟩
    · rintro ⟨r3, h3, h4⟩
      cases h3 with
      | cons _ _ a1 _ _ r1 _ hnf hn hp ha h =>
        refine Clean.cons r a a1 b (xs ++ ys) r1 r2 hnf hn hp ha ?_
        exact (ih (r := r1) (a := a1) (r2 := r2) a' (by simp at ha' ⊢; omega)).mpr ⟨r3, h, h4⟩

/-! ## Octets -/

theorem octs_nil (bytes : Slice U8) (a : Nat) : octs bytes a 0 = [] := by
  simp [octs]

theorem octs_cons (bytes : Slice U8) (a n : Nat) (h : a < bytes.val.length) :
    octs bytes a (n + 1) = bytes.val[a] :: octs bytes (a + 1) n := by
  unfold octs
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

theorem octs_add (bytes : Slice U8) (a p q : Nat) :
    octs bytes a (p + q) = octs bytes a p ++ octs bytes (a + p) q := by
  unfold octs
  rw [List.take_add, List.drop_drop]

theorem octs_length (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := by
  simp [octs]; omega


/-! ## Run length -/

theorem rl_pos (r : dns_message.DataRule) (hnf : ∀ e, r ≠ .Failed e)
    (hn : dns_message.DataRule.at_name r = ok false) :
    ∃ rl : Usize, dns_message.DataRule.run_length r = ok rl ∧ 0 < rl.val := by
  cases r with
  | Failed e => exact absurd rfl (hnf e)
  | Opaque => exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
  | Characters left _ _ =>
    simp only [dns_message.DataRule.run_length, lift, bind_ok]
    by_cases h : UScalar.cast .Usize left = 0#usize
    · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide⟩
    · rw [ite_eq_right h]
      refine ⟨UScalar.cast .Usize left, rfl, ?_⟩
      have : (UScalar.cast .Usize left).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
      omega
  | Naptr sk lf _ =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [DnsRData.u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_⟩
      rw [DnsRData.u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
      have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz)
      omega
    · rw [ite_eq_right hs, bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        omega
  | A6 => exact ⟨1#usize, by simp [dns_message.DataRule.run_length], by decide⟩
  | Options i _ lf =>
    simp only [dns_message.DataRule.run_length]
    split
    · rw [bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        omega
    · rw [bind_ok]; exact ⟨1#usize, by simp, by decide⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [DnsRData.u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_⟩
      rw [DnsRData.u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
      have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz)
      omega
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [DnsRData.at_name_names] at hn
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hn
        exact hn
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨rl, hrl, hpos⟩ := DnsRData.tailRule_run_length_pos tr
      exact ⟨rl, hrl, by omega⟩

/-! ## Saturating subtraction and skip at zero -/

theorem sat_sub_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat] at hx ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem u8_sat_val (x y : U8) : (core.num.U8.saturating_sub x y).val = x.val - y.val :=
  sat_sub_val x y

theorem u16_sat_val (x y : U16) : (core.num.U16.saturating_sub x y).val = x.val - y.val :=
  sat_sub_val x y

theorem usize_sat_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val :=
  sat_sub_val x y

theorem u16_cast_val (x : Usize) (h : x.val < 2 ^ 16) : (UScalar.cast .U16 x).val = x.val := by
  have e16 : UScalarTy.U16.numBits = 16 := rfl
  rw [UScalar.cast_val_eq, e16, Nat.mod_eq_of_lt h]

theorem u8_cast_zero : (UScalar.cast .U8 0#usize).val = 0 := by
  rw [UScalar.cast_val_eq]; simp

theorem u16_cast_zero : (UScalar.cast .U16 0#usize).val = 0 := by
  rw [UScalar.cast_val_eq]; simp

theorem u8_sat_zero (l : U8) : core.num.U8.saturating_sub l (UScalar.cast .U8 0#usize) = l :=
  UScalar.eq_of_val_eq (by rw [u8_sat_val, u8_cast_zero]; simp)

theorem u16_sat_zero (l : U16) : core.num.U16.saturating_sub l (UScalar.cast .U16 0#usize) = l :=
  UScalar.eq_of_val_eq (by rw [u16_sat_val, u16_cast_zero]; simp)

theorem skip_zero_tail (tr : dns_message.TailRule) :
    dns_message.TailRule.skip tr 0#usize = ok tr := by
  cases tr with
  | Fixed l => simp [dns_message.TailRule.skip, lift, u8_sat_zero]
  | Rest => rfl
  | Bitmaps b => simp [dns_message.TailRule.skip, lift, u8_sat_zero]
  | SvcParams sp => simp [dns_message.TailRule.skip, lift, u16_sat_zero]
  | Tsig t => simp [dns_message.TailRule.skip, lift, u16_sat_zero]
  | Nxt _ => rfl
  | Caa _ => rfl

theorem tail_skip_ok (tr : dns_message.TailRule) (k : Usize) :
    ∃ tr' : dns_message.TailRule, dns_message.TailRule.skip tr k = ok tr' := by
  cases tr <;> simp [dns_message.TailRule.skip, lift]

theorem names_rl_skip (sk lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan)
    (rl : Usize) (hs : sk ≠ 0#u8)
    (h : dns_message.DataRule.run_length (.Names sk lf tr sc) = ok rl) : rl.val = sk.val := by
  have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h0 => hs (UScalar.eq_of_val_eq (by
    have := congrArg UScalar.val h0; rw [DnsRData.u8_to_usize_val] at this; simpa using this))
  simp only [dns_message.DataRule.run_length, bne_iff_ne, ne_eq, hs, not_false_eq_true,
    ite_true, lift, bind_ok, ite_eq_right hne] at h
  simp only [ok.injEq] at h
  subst h
  exact DnsRData.u8_to_usize_val sk

theorem skip_zero (r : dns_message.DataRule) (hnf : ∀ e, r ≠ .Failed e) :
    dns_message.DataRule.skip r 0#usize = ok r := by
  cases r with
  | Failed e => exact absurd rfl (hnf e)
  | Opaque => simp [dns_message.DataRule.skip]
  | Characters l c p => simp [dns_message.DataRule.skip, lift, u8_sat_zero]
  | Naptr sk lf st =>
    by_cases hs : sk != 0#u8
    · simp [dns_message.DataRule.skip, hs, lift, u8_sat_zero]
    · simp [dns_message.DataRule.skip, hs, lift, u8_sat_zero]
  | A6 => simp [dns_message.DataRule.skip]
  | Options i l left => simp [dns_message.DataRule.skip, lift, u16_sat_zero]
  | Names sk lf tr sc =>
    by_cases hs : sk != 0#u8
    · simp [dns_message.DataRule.skip, hs, lift, u8_sat_zero]
    · by_cases hl : lf != 0#u8
      · simp [dns_message.DataRule.skip, hs, hl, lift, bind_ok, u8_sat_zero]
      · simp [dns_message.DataRule.skip, hs, hl, skip_zero_tail]

/-! ## One octet at a time inside a run -/

theorem inside_state (r : dns_message.DataRule) (hnf : ∀ e, r ≠ .Failed e)
    (hn : dns_message.DataRule.at_name r = ok false) (rl : Usize)
    (hrl : dns_message.DataRule.run_length r = ok rl) (j : Usize) (hj : j.val < rl.val) :
    ∃ s, dns_message.DataRule.skip r j = ok s ∧ dns_message.DataRule.at_name s = ok false ∧
      ∀ e, s ≠ .Failed e := by
  cases r with
  | Failed e => exact absurd rfl (hnf e)
  | Opaque =>
    exact ⟨.Opaque, by simp [dns_message.DataRule.skip], by simp [dns_message.DataRule.at_name],
      fun e h => by cases h⟩
  | Characters l c p =>
    exact ⟨.Characters (core.num.U8.saturating_sub l (UScalar.cast .U8 j)) c p,
      by simp [dns_message.DataRule.skip, lift], by simp [dns_message.DataRule.at_name],
      fun e h => by cases h⟩
  | Naptr sk lf st =>
    by_cases hs : sk != 0#u8
    · exact ⟨.Naptr (core.num.U8.saturating_sub sk (UScalar.cast .U8 j)) lf st,
        by simp [dns_message.DataRule.skip, hs, lift], by simp [dns_message.DataRule.at_name],
        fun e h => by cases h⟩
    · exact ⟨.Naptr sk (core.num.U8.saturating_sub lf (UScalar.cast .U8 j)) st,
        by simp [dns_message.DataRule.skip, hs, lift], by simp [dns_message.DataRule.at_name],
        fun e h => by cases h⟩
  | A6 =>
    exact ⟨.A6, by simp [dns_message.DataRule.skip], by simp [dns_message.DataRule.at_name],
      fun e h => by cases h⟩
  | Options i l left =>
    exact ⟨.Options i l (core.num.U16.saturating_sub left (UScalar.cast .U16 j)),
      by simp [dns_message.DataRule.skip, lift], by simp [dns_message.DataRule.at_name],
      fun e h => by cases h⟩
  | Names sk lf tr sc =>
    by_cases hs : sk != 0#u8
    · have hs' : sk ≠ 0#u8 := by simpa [bne_iff_ne] using hs
      have hsk := names_rl_skip sk lf tr sc rl hs' hrl
      have hsk256 : sk.val < 256 := by scalar_tac
      have hjs : (UScalar.cast .U8 j).val = j.val := DnsRData.u8_cast_val j (by omega)
      refine ⟨.Names (core.num.U8.saturating_sub sk (UScalar.cast .U8 j)) lf tr sc,
        by simp [dns_message.DataRule.skip, hs, lift], ?_, fun e h => by cases h⟩
      rw [DnsRData.at_name_names]
      have hne : core.num.U8.saturating_sub sk (UScalar.cast .U8 j) ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0; rw [u8_sat_val, hjs] at this; simp at this; omega
      simp [hne]
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      subst hsk0
      by_cases hl : lf != 0#u8
      · exfalso
        rw [DnsRData.at_name_names] at hn
        simp [hl] at hn
      · have hlf0 : lf = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hl; exact hl
        subst hlf0
        obtain ⟨tr', htr'⟩ := tail_skip_ok tr j
        refine ⟨.Names 0#u8 0#u8 tr' sc, by simp [dns_message.DataRule.skip, htr'], ?_,
          fun e h => by cases h⟩
        rw [DnsRData.at_name_names]; simp

theorem tail_step (tr : dns_message.TailRule) (rl : Usize)
    (hrl : dns_message.TailRule.run_length tr = ok rl) (j j1 : Usize) (hj1 : j1.val = j.val + 1)
    (hlt : j1.val < rl.val) (tj : dns_message.TailRule)
    (htj : dns_message.TailRule.skip tr j = ok tj) (x : U8) :
    ∃ tj1 : dns_message.TailRule, dns_message.TailRule.byte tj x = ok (.Ok (), tj1) ∧
      dns_message.TailRule.skip tr j1 = ok tj1 := by
  have hrl0 : 0 < rl.val := by omega
  obtain ⟨t0, ht0, hf0⟩ := DnsRData.tail_skip_matches tr rl hrl hrl0
    (List.replicate j.val x) j (by simp) (by omega)
  obtain ⟨t1, ht1, hf1⟩ := DnsRData.tail_skip_matches tr rl hrl hrl0
    (List.replicate j.val x ++ [x]) j1 (by simp; omega) hlt
  rw [htj] at ht0
  simp only [ok.injEq] at ht0
  subst ht0
  rw [List.foldlM_append, hf0] at hf1
  simp [List.foldlM_cons, List.foldlM_nil] at hf1
  unfold DnsTail.tstep at hf1
  obtain ⟨⟨rb, tr2⟩, htb, hst2⟩ := DnsNameRun.bind_ok_inv hf1
  cases rb with
  | Ok u =>
    simp at hst2
    exact ⟨tr2, htb, by simpa [hst2] using ht1⟩
  | Err e => simp at hst2

theorem nz_cast_u8 (l : U8) (h : l.val ≠ 0) : UScalar.cast .Usize l ≠ 0#usize := fun h0 => by
  have := congrArg UScalar.val h0
  rw [DnsRData.u8_to_usize_val] at this
  simp at this; omega

theorem naptr_rl_skip (sk lf : U8) (st : U8) (rl : Usize) (hs : sk ≠ 0#u8)
    (h : dns_message.DataRule.run_length (.Naptr sk lf st) = ok rl) : rl.val = sk.val := by
  have hne : UScalar.cast .Usize sk ≠ 0#usize := nz_cast_u8 sk (by
    intro h0; exact hs (UScalar.eq_of_val_eq (by simpa using h0)))
  simp only [dns_message.DataRule.run_length, bne_iff_ne, ne_eq, hs, not_false_eq_true,
    ite_true, bind_ok, ite_eq_right hne] at h
  simp only [ok.injEq] at h
  subst h
  exact DnsRData.u8_to_usize_val sk

theorem run_length_option_data (c left : U16) : dns_message.DataRule.run_length (.Options 4#u8 c left) =
    (do let count ← ok (UScalar.cast .Usize left)
        if count = 0#usize then ok 1#usize else ok count) := by
  simp only [dns_message.DataRule.run_length]
  rfl

theorem step_inside (r : dns_message.DataRule) (hnf : ∀ e, r ≠ .Failed e)
    (hn : dns_message.DataRule.at_name r = ok false) (rl : Usize)
    (hrl : dns_message.DataRule.run_length r = ok rl) (j j1 : Usize) (hj1 : j1.val = j.val + 1)
    (hlt : j1.val < rl.val) (s : dns_message.DataRule)
    (hs : dns_message.DataRule.skip r j = ok s) (x : U8) (a : Usize) :
    ∃ s' : dns_message.DataRule,
      dns_message.DataRule.plain_byte s x a = ok (.Ok (), s') ∧
      dns_message.DataRule.skip r j1 = ok s' := by
  cases r with
  | Failed e => exact absurd rfl (hnf e)
  | Opaque =>
    have hs' : s = .Opaque := by simp [dns_message.DataRule.skip] at hs; exact hs.symm
    subst hs'
    exact ⟨.Opaque, by simp [dns_message.DataRule.plain_byte], by simp [dns_message.DataRule.skip]⟩
  | A6 =>
    simp [dns_message.DataRule.run_length] at hrl
    subst hrl
    simp at hlt
    omega
  | Characters l c p =>
    have hl256 : l.val < 256 := by scalar_tac
    rcases Nat.eq_zero_or_pos l.val with h0 | hpos
    · have hl : l = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
      subst hl
      have hc0 : UScalar.cast .Usize (0#u8) = 0#usize := UScalar.eq_of_val_eq (by
        rw [DnsRData.u8_to_usize_val]; simp)
      simp [dns_message.DataRule.run_length, lift, hc0] at hrl
      subst hrl
      simp at hlt
      omega
    · have hne := nz_cast_u8 l (by omega)
      simp [dns_message.DataRule.run_length, lift, hne] at hrl
      subst hrl
      simp only [DnsRData.u8_to_usize_val] at hlt
      have hjs : (UScalar.cast .U8 j).val = j.val := DnsRData.u8_cast_val j (by omega)
      have hjs1 : (UScalar.cast .U8 j1).val = j1.val := DnsRData.u8_cast_val j1 (by omega)
      simp only [dns_message.DataRule.skip, lift, bind_ok, ok.injEq] at hs
      subst hs
      have hL0 : core.num.U8.saturating_sub l (UScalar.cast .U8 j) ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0
        rw [u8_sat_val, hjs] at this; simp at this; omega
      have e : core.num.U8.saturating_sub (core.num.U8.saturating_sub l (UScalar.cast .U8 j)) 1#u8
          = core.num.U8.saturating_sub l (UScalar.cast .U8 j1) :=
        UScalar.eq_of_val_eq (by simp only [u8_sat_val, hjs, hjs1]; simp; omega)
      refine ⟨.Characters (core.num.U8.saturating_sub l (UScalar.cast .U8 j1)) c p, ?_, ?_⟩
      · simp [dns_message.DataRule.plain_byte, lift, hL0, e]
      · simp [dns_message.DataRule.skip, lift]
  | Naptr sk lf st =>
    by_cases hs' : sk != 0#u8
    · have hsk : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs'; exact hs'
      have hrl' := naptr_rl_skip sk lf st rl hsk hrl
      have hsk256 : sk.val < 256 := by scalar_tac
      have hjs : (UScalar.cast .U8 j).val = j.val := DnsRData.u8_cast_val j (by omega)
      have hjs1 : (UScalar.cast .U8 j1).val = j1.val := DnsRData.u8_cast_val j1 (by omega)
      simp only [dns_message.DataRule.skip, hs', lift, bind_ok, ite_true, ok.injEq] at hs
      subst hs
      have hS0 : core.num.U8.saturating_sub sk (UScalar.cast .U8 j) ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0
        rw [u8_sat_val, hjs] at this; simp at this; omega
      have hS1 : core.num.U8.saturating_sub (core.num.U8.saturating_sub sk (UScalar.cast .U8 j)) 1#u8
          ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0
        rw [u8_sat_val, u8_sat_val, hjs] at this; simp at this; omega
      have e : core.num.U8.saturating_sub (core.num.U8.saturating_sub sk (UScalar.cast .U8 j)) 1#u8
          = core.num.U8.saturating_sub sk (UScalar.cast .U8 j1) :=
        UScalar.eq_of_val_eq (by simp only [u8_sat_val, hjs, hjs1]; simp; omega)
      have hS2 : core.num.U8.saturating_sub sk (UScalar.cast .U8 j1) ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0
        rw [u8_sat_val, hjs1] at this; simp at this; omega
      refine ⟨.Naptr (core.num.U8.saturating_sub sk (UScalar.cast .U8 j1)) lf st, ?_, ?_⟩
      · simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hS0, e,
          hS2, bne_iff_ne, ne_eq]
      · simp [dns_message.DataRule.skip, hs', lift]
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs'; exact hs'
      subst hsk0
      by_cases hlf : lf != 0#u8
      · have hlf0 : lf.val ≠ 0 := by
          intro h0; have : lf = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
          subst this; simp at hlf
        have hne := nz_cast_u8 lf hlf0
        simp [dns_message.DataRule.run_length, hne, bind_ok] at hrl
        subst hrl
        simp only [DnsRData.u8_to_usize_val] at hlt
        have hlf256 : lf.val < 256 := by scalar_tac
        have hjs : (UScalar.cast .U8 j).val = j.val := DnsRData.u8_cast_val j (by omega)
        have hjs1 : (UScalar.cast .U8 j1).val = j1.val := DnsRData.u8_cast_val j1 (by omega)
        have hs2 : dns_message.DataRule.Naptr 0#u8
            (core.num.U8.saturating_sub lf (UScalar.cast .U8 j)) st = s := by
          simpa [dns_message.DataRule.skip, lift] using hs
        subst hs2
        have hS0 : core.num.U8.saturating_sub lf (UScalar.cast .U8 j) ≠ 0#u8 := fun h0 => by
          have := congrArg UScalar.val h0
          rw [u8_sat_val, hjs] at this; simp at this; omega
        have hS2 : core.num.U8.saturating_sub lf (UScalar.cast .U8 j1) ≠ 0#u8 := fun h0 => by
          have := congrArg UScalar.val h0
          rw [u8_sat_val, hjs1] at this; simp at this; omega
        have hS1 : core.num.U8.saturating_sub (core.num.U8.saturating_sub lf (UScalar.cast .U8 j))
            1#u8 ≠ 0#u8 := fun h0 => by
          have := congrArg UScalar.val h0
          rw [u8_sat_val, u8_sat_val, hjs] at this; simp at this; omega
        have e : core.num.U8.saturating_sub (core.num.U8.saturating_sub lf (UScalar.cast .U8 j))
            1#u8 = core.num.U8.saturating_sub lf (UScalar.cast .U8 j1) :=
          UScalar.eq_of_val_eq (by simp only [u8_sat_val, hjs, hjs1]; simp; omega)
        refine ⟨.Naptr 0#u8 (core.num.U8.saturating_sub lf (UScalar.cast .U8 j1)) st, ?_, ?_⟩
        · simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hS0, e,
            hS2, bne_iff_ne, ne_eq]
        · simp [dns_message.DataRule.skip, lift]
      · have hlf0 : lf = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hlf; exact hlf
        subst hlf0
        have hc0 : UScalar.cast .Usize (0#u8) = 0#usize := UScalar.eq_of_val_eq (by
          rw [DnsRData.u8_to_usize_val]; simp)
        simp [dns_message.DataRule.run_length, hc0, bind_ok] at hrl
        subst hrl
        simp at hlt
        omega
  | Options i l left =>
    by_cases hh : i = 4#u8
    · by_cases hl : left = 0#u16
      · have hc : UScalar.cast .Usize (0#u16) = 0#usize := UScalar.eq_of_val_eq (by
          rw [DnsRData.u16_to_usize_val]; simp)
        subst hl
        subst hh
        rw [run_length_option_data] at hrl
        simp [hc] at hrl
        subst hrl
        simp at hlt
        omega
      · have hlv : left.val ≠ 0 := by
          intro h0; exact hl (UScalar.eq_of_val_eq (by simpa using h0))
        have hne : UScalar.cast .Usize left ≠ 0#usize := fun h0 => hlv (by
          have := congrArg UScalar.val h0; rw [DnsRData.u16_to_usize_val] at this
          simpa using this)
        subst hh
        rw [run_length_option_data] at hrl
        simp [hne] at hrl
        subst hrl
        have hlv' : left.val < 2 ^ 16 := by scalar_tac
        simp only [DnsRData.u16_to_usize_val] at hlt
        have hjs : (UScalar.cast .U16 j).val = j.val := u16_cast_val j (by scalar_tac)
        have hjs1 : (UScalar.cast .U16 j1).val = j1.val := u16_cast_val j1 (by scalar_tac)
        simp only [dns_message.DataRule.skip, lift, bind_ok, ok.injEq] at hs
        subst hs
        have hL0 : core.num.U16.saturating_sub left (UScalar.cast .U16 j) ≠ 0#u16 := fun h0 => by
          have := congrArg UScalar.val h0
          rw [u16_sat_val, hjs] at this; simp at this; omega
        have e : core.num.U16.saturating_sub (core.num.U16.saturating_sub left (UScalar.cast .U16 j))
            1#u16 = core.num.U16.saturating_sub left (UScalar.cast .U16 j1) :=
          UScalar.eq_of_val_eq (by simp only [u16_sat_val, hjs, hjs1]; simp; omega)
        have hL2 : core.num.U16.saturating_sub left (UScalar.cast .U16 j1) ≠ 0#u16 := fun h0 => by
          have := congrArg UScalar.val h0
          rw [u16_sat_val, hjs1] at this; simp at this; omega
        refine ⟨.Options 4#u8 l (core.num.U16.saturating_sub left (UScalar.cast .U16 j1)), ?_, ?_⟩
        · simp [dns_message.DataRule.plain_byte, lift, hL2, e]
        · simp [dns_message.DataRule.skip, lift]
    · simp only [dns_message.DataRule.run_length] at hrl
      split at hrl
      · exact absurd rfl hh
      · simp only [bind_ok] at hrl
        simp at hrl
        subst hrl
        simp at hlt
        omega
  | Names sk lf tr sc =>
    by_cases hs' : sk != 0#u8
    · have hsk : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs'; exact hs'
      have hrl' := names_rl_skip sk lf tr sc rl hsk hrl
      have hsk256 : sk.val < 256 := by scalar_tac
      have hjs : (UScalar.cast .U8 j).val = j.val := DnsRData.u8_cast_val j (by omega)
      have hjs1 : (UScalar.cast .U8 j1).val = j1.val := DnsRData.u8_cast_val j1 (by omega)
      simp only [dns_message.DataRule.skip, hs', lift, bind_ok, ite_true, ok.injEq] at hs
      subst hs
      have hS0 : core.num.U8.saturating_sub sk (UScalar.cast .U8 j) ≠ 0#u8 := fun h0 => by
        have := congrArg UScalar.val h0
        rw [u8_sat_val, hjs] at this; simp at this; omega
      have e : core.num.U8.saturating_sub (core.num.U8.saturating_sub sk (UScalar.cast .U8 j)) 1#u8
          = core.num.U8.saturating_sub sk (UScalar.cast .U8 j1) :=
        UScalar.eq_of_val_eq (by simp only [u8_sat_val, hjs, hjs1]; simp; omega)
      refine ⟨.Names (core.num.U8.saturating_sub sk (UScalar.cast .U8 j1)) lf tr sc, ?_, ?_⟩
      · simp [dns_message.DataRule.plain_byte, lift, hS0, e, bne_iff_ne, ne_eq]
      · simp [dns_message.DataRule.skip, hs', lift]
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs'; exact hs'
      subst hsk0
      by_cases hl : lf != 0#u8
      · exfalso
        rw [DnsRData.at_name_names] at hn
        simp [hl] at hn
      · have hlf0 : lf = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hl; exact hl
        subst hlf0
        obtain ⟨tj, htj⟩ := tail_skip_ok tr j
        have hs2 : dns_message.DataRule.Names 0#u8 0#u8 tj sc = s := by
          simpa [dns_message.DataRule.skip, htj] using hs
        subst hs2
        have hrl2 : dns_message.TailRule.run_length tr = ok rl := by
          simpa [dns_message.DataRule.run_length] using hrl
        obtain ⟨tj1, hb, hsk1⟩ := tail_step tr rl hrl2 j j1 hj1 hlt tj htj x
        refine ⟨.Names 0#u8 0#u8 tj1 sc, ?_, ?_⟩
        · simp [dns_message.DataRule.plain_byte, hb, Library.result_branch_ok]
        · simp [dns_message.DataRule.skip, hsk1]

/-! ## A run of octets inside one run -/

theorem clean_chain (r : dns_message.DataRule) (hnf : ∀ e, r ≠ .Failed e)
    (hn : dns_message.DataRule.at_name r = ok false) (rl : Usize)
    (hrl : dns_message.DataRule.run_length r = ok rl) :
    ∀ (k : Nat) (a : Usize) (xs : List U8) (sk : Usize) (s : dns_message.DataRule),
      xs.length = k → sk.val = k → k < rl.val → a.val + k ≤ Usize.max →
      dns_message.DataRule.skip r sk = ok s → Clean r a xs s := by
  intro k
  induction k with
  | zero =>
    intro a xs sk s hxs hsk hk hab hs
    have hxs' : xs = [] := List.eq_nil_of_length_eq_zero hxs
    have hsk0 : sk = 0#usize := UScalar.eq_of_val_eq (by simpa using hsk)
    subst hsk0
    subst hxs'
    rw [skip_zero r hnf] at hs
    simp only [ok.injEq] at hs
    subst hs
    exact Clean.nil _ _
  | succ k ih =>
    intro a xs sk s hxs hsk hk hab hs
    have hne : xs ≠ [] := by
      intro h; subst h; simp at hxs
    obtain ⟨ys, x, rfl⟩ : ∃ ys x, xs = ys ++ [x] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hys : ys.length = k := by simp at hxs; omega
    have hkmax : k ≤ Usize.max := by scalar_tac
    obtain ⟨uk, huk⟩ := exists_usize k hkmax
    obtain ⟨sk_k, hskk, hnk, hfk⟩ := inside_state r hnf hn rl hrl uk (by omega)
    have IH := ih a ys uk sk_k hys huk (by omega) (by omega) hskk
    obtain ⟨a', ha'⟩ := exists_usize (a.val + ys.length) (by omega)
    obtain ⟨s', hp, hs'⟩ := step_inside r hnf hn rl hrl uk sk (by omega) (by omega) sk_k hskk x a'
    have hss : s' = s := by
      have := hs'.symm.trans hs
      simp only [ok.injEq] at this
      exact this
    subst hss
    exact (clean_append ys [x] a' ha').mpr
      ⟨sk_k, IH, clean_one sk_k a' x s' hfk hnk hp (by omega)⟩

/-! ## Walk::run on one run -/

theorem octs_one (bytes : Slice U8) (a : Nat) (h : a < bytes.val.length) :
    octs bytes a 1 = [bytes.val[a]] := by
  rw [octs_cons bytes a 0 h, octs_nil]

theorem walk_run_ok (w : dns_message.Walk) (bytes : Slice U8) (e rl : Usize)
    (hrl : dns_message.DataRule.run_length w.rule = ok rl)
    (hat : w.at.val ≤ e.val) (m : Nat) (hm : m = min rl.val (e.val - w.at.val)) (hm1 : 1 ≤ m)
    (s : dns_message.DataRule)
    (hs : ∀ i2 : Usize, i2.val = m - 1 → dns_message.DataRule.skip w.rule i2 = ok s)
    (x : U8) (hx : bytes.val[w.at.val + (m - 1)]? = some x)
    (r3 : dns_message.DataRule)
    (hp : ∀ l : Usize, l.val = w.at.val + (m - 1) →
      dns_message.DataRule.plain_byte s x l = ok (.Ok (), r3))
    (hsz : w.size.val + m ≤ Usize.max) (hlen : w.at.val + m ≤ bytes.val.length)
    (hmax : bytes.val.length + 65600 ≤ Usize.max) :
    ∃ (at1 size1 : Usize), at1.val = w.at.val + m ∧ size1.val = w.size.val + m ∧
      dns_message.Walk.run w bytes e =
        ok (.Ok (), { w with size := size1, rule := r3, «at» := at1 }) := by
  have h1u : (1#usize : Usize).val = 1 := rfl
  obtain ⟨z, hz, hzv⟩ := usize_sub_ok e w.at hat
  have hrunv : (core.cmp.impls.OrdUsize.min rl z).val = m := by
    rw [DnsRData.ord_usize_min_val, hzv, hm]
  have hne0 : core.cmp.impls.OrdUsize.min rl z ≠ 0#usize := fun h0 => by
    have := congrArg UScalar.val h0; rw [hrunv] at this; simp at this; omega
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (core.cmp.impls.OrdUsize.min rl z) 1#usize (by
    rw [hrunv]; show 1 ≤ m; omega)
  have hi2m : i2.val = m - 1 := by rw [hi2v, hrunv, h1u]
  obtain ⟨last, hlast', hlastv⟩ := usize_add_ok w.at i2 (by omega)
  have hlastm : last.val = w.at.val + (m - 1) := by rw [hlastv, hi2m]
  have hltb : last.val < bytes.val.length := by rw [hlastm]; omega
  have hbyte : bytes.val[last.val]'hltb = x := by
    have h1 : bytes.val[last.val]? = some x := by
      rw [← hx, hlastm]
    rw [List.getElem?_eq_getElem hltb] at h1
    exact Option.some.inj h1
  obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok last 1#usize (by omega)
  refine ⟨i4, core.num.Usize.saturating_add w.size (core.cmp.impls.OrdUsize.min rl z), ?_, ?_, ?_⟩
  · rw [hi4v, hlastm]; omega
  · rw [core.num.Usize.saturating_add_val_eq, hrunv]
    exact Nat.min_eq_right (by scalar_tac)
  · rw [dns_message.Walk.run, hrl]
    simp only [bind_ok]
    rw [hz]
    simp only [bind_ok, lift]
    rw [ite_eq_right hne0, hi2, bind_ok, hs i2 hi2m, bind_ok, hlast', bind_ok,
      DnsData.get_at bytes last hltb]
    simp only [bind_ok]
    rw [hbyte, hp last hlastm]
    simp [Library.result_branch_ok, hi4]

/-! ## Loops -/

theorem loop_stop (w : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (h : w.at.val = e.val ∨ dns_message.DataRule.at_name w.rule = ok true) :
    dns_message.Walk.octets_loop w bytes e none = ok (w.names, w.count, w.size, w.rule, w.at, none) := by
  rw [dns_message.Walk.octets_loop]
  rcases h with h | h
  · have hn : ¬ w.at < e := by
      intro hl; have := (UScalar.lt_equiv w.at e).mp hl; omega
    simp [hn]
  · by_cases hl : w.at < e
    · simp [hl, h]
    · simp [hl]

theorem loop_run (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (w1 : dns_message.Walk)
    (hlt : w.at.val < e.val) (hn : dns_message.DataRule.at_name w.rule = ok false)
    (hrun : dns_message.Walk.run w bytes e = ok (.Ok (), w1)) :
    dns_message.Walk.octets_loop w bytes e none = dns_message.Walk.octets_loop w1 bytes e none := by
  rw [dns_message.Walk.octets_loop]
  have hl' : w.at < e := (UScalar.lt_equiv w.at e).mpr hlt
  simp [hl', hn, hrun]

/-! ## The loop over a clean run -/

theorem loop_clean (n : Nat) : ∀ (w : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (r' : dns_message.DataRule),
    Clean w.rule w.at (octs bytes w.at.val n) r' →
    w.at.val + n ≤ e.val → e.val ≤ bytes.length → bytes.length + 65600 ≤ Usize.max →
    w.size.val + n ≤ Usize.max →
    (w.at.val + n = e.val ∨ dns_message.DataRule.at_name r' = ok true) →
    ∃ (at' size' : Usize), at'.val = w.at.val + n ∧ size'.val = w.size.val + n ∧
      dns_message.Walk.octets_loop w bytes e none =
        ok (w.names, w.count, size', r', at', none) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w bytes e r' hc hle he hmax hsz hstop
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [octs_nil] at hc
    have hr := clean_nil_eq hc
    subst hr
    refine ⟨w.at, w.size, by simp, by simp, ?_⟩
    rcases hstop with h | h
    · exact loop_stop w bytes e (Or.inl (by simpa using h))
    · exact loop_stop w bytes e (Or.inr h)
  · have hL : bytes.length = bytes.val.length := rfl
    have hat_lt : w.at.val < bytes.val.length := by omega
    have hcons : octs bytes w.at.val n = bytes.val[w.at.val] :: octs bytes (w.at.val + 1) (n - 1) := by
      have := octs_cons bytes w.at.val (n - 1) hat_lt
      rwa [show n - 1 + 1 = n by omega] at this
    have hc1 := hc
    rw [hcons] at hc1
    obtain ⟨hn, hnf, -⟩ := clean_head hc1
    obtain ⟨rl, hrl, hrlpos⟩ := rl_pos w.rule hnf hn
    obtain ⟨m, hm⟩ : ∃ m, m = min rl.val (e.val - w.at.val) := ⟨_, rfl⟩
    by_cases hmn : m ≤ n
    · have hm1 : 1 ≤ m := by rw [hm]; omega
      have hmrl : m ≤ rl.val := by rw [hm]; exact Nat.min_le_left _ _
      have hdec : octs bytes w.at.val n = octs bytes w.at.val (m - 1) ++
          (octs bytes (w.at.val + (m - 1)) 1 ++ octs bytes (w.at.val + m) (n - m)) := by
        have e1 : n = (m - 1) + (1 + (n - m)) := by omega
        have e2 : w.at.val + (m - 1) + 1 = w.at.val + m := by omega
        conv_lhs => rw [e1]
        rw [octs_add bytes w.at.val (m - 1) (1 + (n - m)),
          octs_add bytes (w.at.val + (m - 1)) 1 (n - m), e2]
      rw [hdec] at hc
      obtain ⟨a2, ha2⟩ := exists_usize (w.at.val + (m - 1)) (by omega)
      obtain ⟨r2, hA, hBC⟩ := (clean_append (octs bytes w.at.val (m - 1)) _ a2 (by
        rw [octs_length bytes w.at.val (m - 1) (by omega)]; exact ha2)).mp hc
      obtain ⟨a3, ha3⟩ := exists_usize (w.at.val + m) (by omega)
      obtain ⟨r3, hB, hC⟩ := (clean_append (octs bytes (w.at.val + (m - 1)) 1)
        (octs bytes (w.at.val + m) (n - m)) a3 (by
          rw [octs_length bytes (w.at.val + (m - 1)) 1 (by omega)]; omega)).mp hBC
      obtain ⟨up, hup⟩ := exists_usize (m - 1) (by omega)
      obtain ⟨sp, hsp, hnsp, hfsp⟩ := inside_state w.rule hnf hn rl hrl up (by omega)
      have hAsp := clean_chain w.rule hnf hn rl hrl (m - 1) w.at (octs bytes w.at.val (m - 1)) up sp
        (octs_length bytes w.at.val (m - 1) (by omega)) hup (by omega) (by omega) hsp
      have hr2 : r2 = sp := clean_det hA hAsp
      subst hr2
      have hBone : octs bytes (w.at.val + (m - 1)) 1 = [bytes.val[w.at.val + (m - 1)]] :=
        octs_one bytes _ (by omega)
      rw [hBone] at hB
      obtain ⟨-, -, r1', a2', hp, -, h1'⟩ := clean_head hB
      have hr1 : r3 = r1' := clean_nil_eq h1'
      have hx : bytes.val[w.at.val + (m - 1)]? = some bytes.val[w.at.val + (m - 1)] :=
        List.getElem?_eq_getElem (by omega)
      obtain ⟨at1, size1, hat1, hsz1, hrun⟩ := walk_run_ok w bytes e rl hrl (by omega) m hm hm1 r2
        (fun i2 hi2 => by
          rw [show i2 = up from UScalar.eq_of_val_eq (by rw [hi2, hup])]; exact hsp)
        _ hx r3
        (fun l hl => by
          rw [show l = a2 from UScalar.eq_of_val_eq (by rw [hl, ha2])]
          rw [hp, hr1])
        (by omega) (by omega) (by omega)
      have hlt : w.at.val < e.val := by omega
      have hloop := loop_run w bytes e { w with size := size1, rule := r3, «at» := at1 } hlt hn hrun
      have hat3 : at1 = a3 := UScalar.eq_of_val_eq (by omega)
      subst hat3
      have hcC : Clean r3 at1 (octs bytes at1.val (n - m)) r' := by
        have hoct : octs bytes at1.val (n - m) = octs bytes (w.at.val + m) (n - m) := by rw [hat1]
        rw [hoct]; exact hC
      obtain ⟨at', size', h1, h2, hl⟩ := ih (n - m) (by omega)
        { w with size := size1, rule := r3, «at» := at1 } bytes e r' hcC
        (by show at1.val + (n - m) ≤ e.val; omega) he hmax
        (by show size1.val + (n - m) ≤ Usize.max; omega)
        (by
          rcases hstop with h | h
          · left; show at1.val + (n - m) = e.val; omega
          · right; exact h)
      have h1' : at'.val = at1.val + (n - m) := h1
      have h2' : size'.val = size1.val + (n - m) := h2
      exact ⟨at', size', by omega, by omega, by rw [hloop]; exact hl⟩
    · exfalso
      have hmn2 : n < m := by omega
      have hnrl : n < rl.val := by rw [hm] at hmn2; omega
      have hnE : w.at.val + n < e.val := by rw [hm] at hmn2; omega
      obtain ⟨un, hun⟩ := exists_usize n (by scalar_tac)
      obtain ⟨sn, hsn, hnn, hfn⟩ := inside_state w.rule hnf hn rl hrl un (by omega)
      have hcn := clean_chain w.rule hnf hn rl hrl n w.at (octs bytes w.at.val n) un sn
        (octs_length bytes w.at.val n (by omega)) hun hnrl (by omega) hsn
      have hrn := clean_det hc hcn
      subst hrn
      rcases hstop with h | h
      · omega
      · rw [hnn] at h; simp at h

theorem octets_clean (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (n : Nat)
    (r' : dns_message.DataRule)
    (hc : Clean w.rule w.at (octs bytes w.at.val n) r')
    (hle : w.at.val + n ≤ e.val) (he : e.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hsz : w.size.val + n ≤ Usize.max)
    (hstop : w.at.val + n = e.val ∨ dns_message.DataRule.at_name r' = ok true) :
    ∃ at' size' : Usize, at'.val = w.at.val + n ∧ size'.val = w.size.val + n ∧
      dns_message.Walk.octets w bytes e =
        ok (.Ok (), { w with rule := r', «at» := at', size := size' }) := by
  obtain ⟨at', size', h1, h2, hl⟩ := loop_clean n w bytes e r' hc hle he hmax hsz hstop
  refine ⟨at', size', h1, h2, ?_⟩
  rw [dns_message.Walk.octets, hl]
  simp only [bind_ok]
  rfl

end DnsEncWalk
