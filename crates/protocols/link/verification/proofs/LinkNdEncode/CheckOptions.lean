import LinkNdEncode.SendOpts

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkNdEncode

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same core.option.Option.ok_or_some core.option.Option.ok_or_none

private def Valid (H : ndp.Header) (src : U128) (xs : List U8) : Prop :=
  ∃ os, sendOpts H src xs = some os

private theorem valid_cons (H : ndp.Header) (src : U128) (k u : U8) (rest : List U8) :
    Valid H src (k :: u :: rest) ↔
      ¬ (k.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true) ∧
      u.val ≠ 0 ∧ 8 * u.val - 2 ≤ rest.length ∧ LinkNdFacts.LengthForm k.val u.val ∧
      Link.Nd.optionSenderOk ⟨k.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ ∧
      Valid H src (rest.drop (8 * u.val - 2)) := by
  unfold Valid
  rw [sendOpts.eq_def]
  dsimp only
  split
  · simp_all
  split
  · simp_all
  split
  · rename_i h
    simp_all [Nat.not_le.mpr h]
  split
  · rename_i hok
    have ho := (optionSenderOkB_iff _).mp hok
    have hf : LinkNdFacts.LengthForm k.val u.val := by
      refine ⟨?_, fun h => (ho.2.2.2.2.2.1 h).1⟩
      rintro (h | h | h)
      · exact (ho.2.2.2.2.1 (Or.inl h)).1
      · exact (ho.2.2.2.2.1 (Or.inr h)).1
      · exact (ho.2.2.2.2.2.2.2 h).1
    cases ht : sendOpts H src (rest.drop (8 * u.val - 2)) <;> simp_all
  · rename_i h
    simp only [← optionSenderOkB_iff, h]
    simp

private theorem fields_fit {k u : U8} {start : Usize} {sized : ndp.NdOption}
    (hu : u.val ≠ 0) (hf : LinkNdFacts.LengthForm k.val u.val)
    (hs : LinkNdOptionRead.Spanned start (8 * u.val) (LinkNdOptionRead.startedOf k) sized) :
    optFixedLen sized ≤ 8 * u.val - 2 := by
  cases sized <;> simp [optFixedLen] <;> try omega
  have h3 : k.val = 3 := by
    unfold LinkNdOptionRead.startedOf at hs
    split_ifs at hs <;> simp_all [LinkNdOptionRead.Spanned]
  have : u.val = 4 := hf.2 h3
  omega

/-- Reading a fixed field uses only its prefix, even when the slice includes
the rest of the option list. -/
private theorem whole_prefix (opt : ndp.NdOption) (body fields : Slice U8)
    (h : fields.val = body.val.take (optFixedLen opt)) :
    ndp.option_fixed.whole opt body true = ndp.option_fixed.whole opt fields true := by
  cases opt <;>
    simp only [ndp.option_fixed.whole, ndp.option_fixed.LinkBody.read_from_prefix_eq,
      ndp.option_fixed.PrefixBody.read_from_prefix_eq, ndp.option_fixed.RedirectBody.read_from_prefix_eq,
      ndp.option_fixed.MtuBody.read_from_prefix_eq, LinkNdFixed.read_pad, bind_ok, h,
      optFixedLen, List.length_take] <;>
    simp [LinkNdFixed.pad_take] <;>
    split_ifs <;> rfl

private def Checks (run : Result (core.result.Result Unit ndp.Error)) (P : Prop) : Prop :=
  ∃ r, run = ok r ∧ (r = .Ok () ↔ P)

@[simp] private theorem refused (e : ndp.Error) :
    Checks (ok (.Err e)) False := ⟨_, rfl, by simp⟩

private theorem check_loop (src : U128) (H : ndp.Header) (total : Usize)
    (xs : Slice U8) (hle : xs.val.length ≤ total.val) :
    Checks (ndp.check_options_loop src H total xs) (Valid H src xs.val) := by
  generalize hn : xs.val.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rw [ndp.check_options_loop]
    cases hx : xs.val with
    | nil =>
      have h : xs.length = 0 := by simp [Slice.length, hx]
      simp only [core.slice.Slice.is_empty, h, decide_true, bind_ok, ↓reduceIte]
      exact ⟨_, rfl, by simp [Valid, sendOpts]⟩
    | cons k tail =>
      have hlen : xs.length = tail.length + 1 := by simp [Slice.length, hx]
      have hk : Slice.index_usize xs 0#usize = ok k := by
        obtain ⟨x, he, hv⟩ := Library.ok_of_spec (Slice.index_usize_spec xs 0#usize (by simp [hlen]))
        rw [he, hv]
        simp [hx]
      simp only [core.slice.Slice.is_empty, hlen, Nat.succ_ne_zero, decide_false, bind_ok,
        Bool.false_eq_true, ↓reduceIte, hk, LinkNdOptionRead.option_started_spec]
      by_cases hc : k.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true
      · have hv : ¬ Valid H src (k :: tail) := by
          cases tail with
          | nil => simp [Valid, sendOpts]
          | cons => rw [valid_cons]; simp [hc]
        rw [iff_false_intro hv]; simp [hc]
      simp only [hc, ↓reduceIte, Library.result_branch_ok, bind_ok]
      have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
          xs 1#usize = ok tail.head? := by
        simp [core.slice.Slice.get, core.slice.index.Usize.get, hx, List.head?_eq_getElem?]
      cases tail with
      | nil =>
        have hv : ¬ Valid H src [k] := by simp [Valid, sendOpts]
        simp [hget, hv]
      | cons u rest =>
        obtain ⟨start, hsub, hsv, -⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := total) (y := Slice.len xs) (by simpa using hle))
        simp only [hget, List.head?_cons, core.option.Option.ok_or_some, bind_ok,
          Library.result_branch_ok, hsub, valid_cons, hc, not_false_eq_true, true_and]
        have hstart : start.val + (rest.length + 2) = total.val := by
          simp [hx] at hle hsv
          omega
        by_cases hfit : start.val + 8 * u.val ≤ Usize.max
        case neg =>
          obtain ⟨e, he⟩ := option_sized_overflow H (LinkNdOptionRead.startedOf k) start k u hfit
          have hshort : ¬ 8 * u.val - 2 ≤ rest.length := by
            have : total.val ≤ Usize.max := by scalar_tac
            omega
          simp [he, hshort]
        obtain ⟨r, hr, bad, good⟩ := option_sized_sending_spec H
          (LinkNdOptionRead.startedOf k) start k u hfit
        by_cases hbad : u.val = 0 ∨ ¬ LinkNdFacts.LengthForm k.val u.val
        · rw [bad hbad] at hr
          rcases hbad with h | h <;> simp [hr, h]
        push Not at hbad
        obtain ⟨hu, hf⟩ := hbad
        obtain ⟨sized, size, he, hsz, hs⟩ := good hu hf
        rw [he] at hr
        rw [hsz] at hs
        simp only [hr, Library.result_branch_ok, bind_ok, Ne, hu, hf, not_false_eq_true, true_and]
        obtain ⟨body, hb, hbv, -⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            { start := 2#usize } xs (by simp [hlen]))
        have hbrest : body.val = rest := by simp [hbv, hx]
        simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hb, bind_ok, uncurry_apply_pair]
        obtain ⟨o, ho⟩ := LinkNdRun.option_whole_returns sized body true
        by_cases hfull : 8 * u.val - 2 ≤ rest.length
        case neg =>
          have hshort : ¬ size.val ≤ xs.length := by simp [hlen, hsz]; omega
          rcases o with _ | ⟨_ | _⟩ <;>
            simp [ho, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
              hshort, hfull]
        have hbound := fields_fit hu hf hs
        let fields := Slice.from (body.val.take (optFixedLen sized)) (by simp)
        have hp := whole_prefix sized body fields (Slice.from_val _ _)
        have hwhole := whole_sending_iff k u sized start (rest.take (8 * u.val - 2)) hu hf hs
          (by simp [Nat.min_eq_left hfull]) fields (by
            simp [fields, hbrest, List.take_take, Nat.min_eq_left hbound])
        rw [← hp] at hwhole
        rw [← hwhole]
        have hsize : size.val ≤ xs.length := by simp [hlen, hsz]; omega
        have htail : (xs.drop size).val = rest.drop (8 * u.val - 2) := by
          have h : size.val = (8 * u.val - 2) + 2 := by omega
          simp [Slice.drop, hx, h]
        have hlt : (xs.drop size).val.length < n := by
          simp [htail, ← hn, hx]; omega
        have hrec := ih _ hlt (xs.drop size) (by omega) rfl
        rw [htail] at hrec
        rcases o with _ | ⟨_ | _⟩ <;>
          simp [ho, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
            hsize, hfull, hrec]

theorem check_options_spec (env : ndp.Envelope) (H : ndp.Header) (total : Usize)
    (xs : Slice U8) (hle : xs.val.length ≤ total.val) :
    ∃ r, ndp.check_options env H total xs = ok r ∧
      (r = .Ok () ↔ env.hop_limit = 255#u8 ∧ ∃ os, sendOpts H env.source xs.val = some os) := by
  unfold ndp.check_options
  rw [LinkWire.hop_limit_eq]
  by_cases h : env.hop_limit = 255#u8
  · simpa [h, Checks, Valid] using check_loop env.source H total xs hle
  · exact ⟨.Err .HopLimit, by simp [h], by simp [h]⟩

end LinkNdEncode
