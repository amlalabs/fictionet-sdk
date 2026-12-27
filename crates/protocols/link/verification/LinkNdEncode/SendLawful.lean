import LinkNdEncode.SendOpts

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkPz LinkNdRun

namespace LinkNdEncode

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

/-! ## `view.read` on `ndp.Message` with `sending = true` -/

abbrev rawInst := ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView
abbrev parseInst := ndp.Message.Insts.Fictionet_codecParseParseEventError rawInst
abbrev ignoreInst := ndp.Ignore.Insts.Fictionet_codecViewView

theorem place_span_ok (place : view.Place) (sp : parse.Span) :
    ∃ sp', view.Place.span place sp = ok sp' := by
  unfold view.Place.span
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem place_bytes_ok (place : view.Place) (sp : parse.Span) :
    ∃ v, view.Place.bytes place sp = ok v := by
  unfold view.Place.bytes parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

/-- `Message.show` into `ndp.Ignore` always returns `ok ()` for option and end events. -/
theorem show_ignore_ok (s : ndp.Message ndp.RawReceiver) (ev : ndp.Event) (place : view.Place)
    (hnotH : ∀ h, ev ≠ .Header h) :
    parseInst.«show» ignoreInst s ev place () = ok () := by
  cases ev with
  | Header h => exact absurd rfl (hnotH h)
  | End => rfl
  | Option o =>
    cases o with
    | SourceLinkLayer _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | TargetLinkLayer _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | PrefixInformation _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_open, LinkNdOptions.ignore_field, LinkNdOptions.ignore_close, lift]
    | Mtu _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | RedirectedHeader sp =>
      obtain ⟨sp1, h1⟩ := place_span_ok place sp
      obtain ⟨v, h2⟩ := place_bytes_ok place sp1
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [h1, h2, LinkNdOptions.ignore_field]
    | Unknown k sp =>
      obtain ⟨sp1, h1⟩ := place_span_ok place sp
      obtain ⟨v, h2⟩ := place_bytes_ok place sp1
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [h1, h2, LinkNdOptions.ignore_open, LinkNdOptions.ignore_field, LinkNdOptions.ignore_close, lift]

/-- Invariant for `LawfulOn` of `ndp.Message ndp.RawReceiver` after the header. -/
def SendState (s : ndp.Message ndp.RawReceiver) : Prop :=
  s.receiver = none ∧ s.header_done = true ∧ s.ended = false

private theorem raw_answers_none : LinkNdRun.Answers rawInst none := fun _ h => by simp at h

/-- `Fields.byte` always terminates on any state. -/
private theorem fields_byte_total (f : ndp.option_fixed.Fields) (o : ndp.NdOption) (b : U8)
    (snd : Bool) : ∃ r f', ndp.option_fixed.Fields.byte f o b snd = ok (r, f') := by
  cases f with
  | Ignore => exact ⟨.Ok none, .Ignore, rfl⟩
  | Kind k => exact ⟨.Err .Cut, .Kind k, rfl⟩
  | Body a arr =>
    unfold ndp.option_fixed.Fields.byte
    dsimp only
    rw [LinkNdRun.fixed_max]
    by_cases hge : a ≥ 30#usize
    · exact ⟨.Err .Cut, .Body a arr, by simp [hge]⟩
    · simp only [hge, ↓reduceIte]
      have ha30 : a.val < 30 := by scalar_tac
      obtain ⟨x, back, hset, hback_eq⟩ : ∃ x back,
          Array.index_mut_usize arr a = ok (x, back) ∧ ∀ v, back v = arr.set a v := by
        refine ⟨arr.val[a.val]'(by simp; omega), arr.set a, ?_, fun _ => rfl⟩
        simp [Array.index_mut_usize, Array.index_usize,
          List.getElem?_eq_getElem (show a.val < arr.val.length by simp; omega)]
      obtain ⟨count, hcount, hcv⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      obtain ⟨fl, hfl_eq, -, -⟩ := LinkNdRun.fixed_len_spec o
      simp only [hset, bind_ok, uncurry_apply_pair, hcount, hfl_eq]
      by_cases hlt : count < fl
      · exact ⟨.Ok none, .Body count (back b), by simp [hlt]⟩
      · simp only [hlt, ↓reduceIte]
        set arr1 := back b
        obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
            core.array.Array.index
              (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              arr1 { «end» := count } = ok sl := by
          have h1v : (1#usize : Usize).val = 1 := rfl
          have hc30 : count.val ≤ (30#usize : Usize).val := by
            show count.val ≤ 30; omega
          simp only [core.array.Array.index, core.ops.index.IndexSlice,
            core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
            Array.length_to_slice, hc30, ↓reduceIte]
          exact ⟨_, rfl⟩
        rw [hsl, bind_ok]
        obtain ⟨r, hr⟩ := LinkNdRun.option_whole_returns o sl snd
        rw [hr, bind_ok]
        cases r with
        | none => exact ⟨_, _, rfl⟩
        | some res => cases res <;> exact ⟨_, _, rfl⟩

private theorem finish_option_none (s : ndp.Message ndp.RawReceiver) (hrec : s.receiver = none)
    (o : ndp.NdOption) :
    ndp.Message.finish_option rawInst s o =
      ok (.Ok (), { s with
        option := o, option_have := 0#usize, option_fields := .Ignore,
        out := some (.Ok (.More (.Option o))) }) := by
  unfold ndp.Message.finish_option ndp.Message.delivered ndp.delivered
  simp [hrec]

/-- `mbyte` is total and preserves `SendState`. -/
theorem mbyte_send_total (s : ndp.Message ndp.RawReceiver) (hs : SendState s) (b : U8) :
    ∃ t, LinkNdRun.mbyte rawInst s b = ok t ∧ SendState t := by
  by_cases hdone : s.done = true
  · exact ⟨s, LinkNdRun.byte_full rawInst s b (Or.inl hdone), hs⟩
  by_cases hout : s.out.isSome = true
  · exact ⟨s, LinkNdRun.byte_full rawInst s b (Or.inr hout), hs⟩
  have hdone' : s.done = false := by cases h : s.done <;> simp_all
  have hout' : s.out = none := by cases h : s.out <;> simp_all
  by_cases hroom : s.total.val < MAX
  · obtain ⟨t1, ht1, hspec⟩ := LinkNdRun.byte_spec rawInst s b hdone' hout' hroom
    rw [hspec]
    simp only [hs.2.1, ↓reduceIte]
    set s1 := counted s b t1
    have hs1 : SendState s1 := ⟨hs.1, hs.2.1, hs.2.2⟩
    have hafter : ∀ s2 : ndp.Message ndp.RawReceiver, SendState s2 →
        ∃ (r : core.result.Result Unit ndp.Error) (s3 : ndp.Message ndp.RawReceiver), (do
          let o ← lift (Usize.checked_add s2.option_have 1#usize)
          let r1 ← core.option.Option.ok_or o ndp.Error.Length
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val =>
            if (val >= 2#usize) && (val = s2.option_size) then do
              let (r2, self2) ← ndp.Message.finish_option rawInst { s2 with option_have := val } s2.option
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | .Continue _ => ok (core.result.Result.Ok (), self2)
              | .Break residual => do
                let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame ndp.Error) residual
                ok (r3, self2)
            else ok (core.result.Result.Ok (), { s2 with option_have := val })
          | .Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame ndp.Error) residual
            ok (r2, s2)) = ok (r, s3) ∧ SendState s3 := by
      intro s2 hs2
      cases hc : Usize.checked_add s2.option_have 1#usize with
      | none =>
        exact ⟨.Err .Length, s2, by
          simp [lift, core.option.Option.ok_or, Library.result_branch_err,
            Library.result_residual_same], hs2⟩
      | some val =>
        simp only [lift, core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        split_ifs
        · rw [finish_option_none { s2 with option_have := val } hs2.1 s2.option, bind_ok]
          simp only [uncurry_apply_pair, Library.result_branch_ok, bind_ok]
          exact ⟨.Ok (), _, rfl, ⟨hs2.1, hs2.2.1, hs2.2.2⟩⟩
        · exact ⟨.Ok (), { s2 with option_have := val }, rfl, ⟨hs2.1, hs2.2.1, hs2.2.2⟩⟩
    have hkind : ∃ r s2, ndp.Message.option_kind rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_kind
      simp only [ndp.option_fixed.Fields.start, lift, bind_ok]
      cases hsub : Usize.checked_sub s1.total 1#usize with
      | none =>
        exact ⟨.Err .Length, { s1 with option_fields := .Kind b }, by
          simp [core.option.Option.ok_or, Library.result_branch_err, Library.result_residual_same], hs1⟩
      | some st =>
        simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        obtain ⟨rs, hrs⟩ := LinkNdRun.option_started_total s1.envelope.source s1.header b
        simp only [ndp.Message.option_started, hrs, bind_ok]
        cases rs with
        | Err e =>
          exact ⟨.Err e, { s1 with option_start := st, option_fields := .Kind b },
            by simp [Library.result_branch_err, Library.result_residual_same], hs1⟩
        | Ok started =>
          exact ⟨.Ok (), { s1 with option := started, option_start := st, option_fields := .Kind b },
            by simp [Library.result_branch_ok], hs1⟩
    have hlength : ∃ r s2, ndp.Message.option_length rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_length
      cases hf : s1.option_fields with
      | Kind k =>
        simp only [ndp.option_fixed.Fields.header, Library.result_branch_ok, bind_ok]
        obtain ⟨rz, hrz⟩ := LinkNdRun.option_sized_total s1.sending s1.header s1.option
          s1.option_start k b
        cases rz with
        | Err e =>
          refine ⟨.Err e, s1, ?_, hs1⟩
          simp [ndp.Message.option_sized, hrz, Library.result_branch_err, Library.result_residual_same]
        | Ok p =>
          obtain ⟨sized, size⟩ := p
          obtain ⟨f0, hf0⟩ := LinkNdRun.body_spec sized
          refine ⟨.Ok (), { s1 with option := sized, option_size := size, option_fields := f0 }, ?_, hs1⟩
          simp [ndp.Message.option_sized, hrz, Library.result_branch_ok, hf0]
      | Ignore =>
        exact ⟨.Err .Cut, s1, by
          simp [ndp.option_fixed.Fields.header, Library.result_branch_err, Library.result_residual_same], hs1⟩
      | Body a arr =>
        exact ⟨.Err .Cut, s1, by
          simp [ndp.option_fixed.Fields.header, Library.result_branch_err, Library.result_residual_same], hs1⟩
    have hbody : ∃ r s2, ndp.Message.option_body rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_body
      obtain ⟨r, f', hfb⟩ := fields_byte_total s1.option_fields s1.option b s1.sending
      simp only [hfb, bind_ok, uncurry_apply_pair]
      cases r with
      | Err e =>
        exact ⟨.Err e, { s1 with option_fields := f' }, by
          simp [Library.result_branch_err, Library.result_residual_same], ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
      | Ok opt =>
        simp only [Library.result_branch_ok, bind_ok]
        cases opt with
        | none => exact ⟨.Ok (), { s1 with option_fields := f' }, rfl, ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
        | some o' => exact ⟨.Ok (), { s1 with option := o', option_fields := f' }, rfl, ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
    have hob : ∃ r s3, ndp.Message.option_byte rawInst s1 b = ok (r, s3) ∧ SendState s3 := by
      unfold ndp.Message.option_byte
      match hhv : s1.option_have.val with
      | 0 =>
        obtain ⟨r, s2, hk, hs2⟩ := hkind
        rw [hk, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
      | 1 =>
        obtain ⟨r, s2, hl, hs2⟩ := hlength
        rw [hl, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
      | _ + 2 =>
        obtain ⟨r, s2, hb, hs2⟩ := hbody
        rw [hb, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
    obtain ⟨r, s3, hobs, hs3⟩ := hob
    rw [hobs, bind_ok]
    simp only [uncurry_apply_pair]
    cases r with
    | Ok _ => exact ⟨s3, rfl, hs3⟩
    | Err e => exact ⟨{ s3 with out := some (.Err e), done := true }, rfl, ⟨hs3.1, hs3.2.1, hs3.2.2⟩⟩
  · have hge : U32.rMax ≤ s.total.val := by
      unfold MAX at hroom
      show 4294967295 ≤ s.total.val
      omega
    refine ⟨{ s with out := some (.Err .Length), done := true }, ?_, ⟨hs.1, hs.2.1, hs.2.2⟩⟩
    unfold LinkNdRun.mbyte ndp.Message.Insts.Fictionet_codecParseBytewise.byte
    rw [LinkNdRun.full_spec]
    simp [hdone', hout', ndp.Message.advance_byte, LinkNdRun.max_message, hge]

/-- Pure byte transition on `SendState` via `mbyte_send_total`. -/
noncomputable def sendByte (s : ndp.Message ndp.RawReceiver) (b : U8) : ndp.Message ndp.RawReceiver :=
  open Classical in
  if hs : SendState s then Classical.choose (mbyte_send_total s hs b) else s

theorem sendByte_spec (s : ndp.Message ndp.RawReceiver) (hs : SendState s) (b : U8) :
    LinkNdRun.mbyte rawInst s b = ok (sendByte s b) ∧ SendState (sendByte s b) := by
  have heq : sendByte s b = Classical.choose (mbyte_send_total s hs b) := by
    unfold sendByte; exact dite_eq_left hs
  rw [heq]
  exact Classical.choose_spec (mbyte_send_total s hs b)

private theorem mbyte_send_monotone_full (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (b : U8) (hf : (s.done || s.out.isSome) = true) :
    sendByte s b = s := by
  have ⟨hb, _⟩ := sendByte_spec s hs b
  have hfull : LinkNdRun.Full s := by simp only [Bool.or_eq_true] at hf; exact hf
  rw [LinkNdRun.byte_full rawInst s b hfull, ok.injEq] at hb
  exact hb.symm

/-- If `LinkNdRun.feed` leaves a non-full state, then `CodecInputProofs.feed` consumes the whole list
and reaches the same state. -/
theorem feed_open_eq (l : List U8) (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (u : ndp.Message ndp.RawReceiver) (hfeed : LinkNdRun.feed rawInst s l = ok u)
    (hu : (u.done || u.out.isSome) = false) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s l = (u, []) := by
  induction l generalizing s with
  | nil =>
    simp only [LinkNdRun.feed_nil, ok.injEq] at hfeed; subst hfeed
    simp [CodecInputProofs.feed]
  | cons b bs ih =>
    have hsf : (s.done || s.out.isSome) = false := by
      cases h : (s.done || s.out.isSome) with
      | false => rfl
      | true =>
        have hfull : LinkNdRun.Full s := by simp only [Bool.or_eq_true] at h; exact h
        rw [LinkNdRun.feed_full rawInst s (b :: bs) hfull, ok.injEq] at hfeed
        subst hfeed; rw [h] at hu; exact Bool.noConfusion hu
    rw [LinkNdRun.feed_cons] at hfeed
    obtain ⟨hb, hsb⟩ := sendByte_spec s hs b
    rw [hb, bind_ok] at hfeed
    simp only [CodecInputProofs.feed, hsf, Bool.false_eq_true, ↓reduceIte]
    exact ih (sendByte s b) hsb hfeed

/-- If `LinkNdRun.feed` stays non-full through `front` and then steps on `last`,
`CodecInputProofs.feed` consumes all of `front ++ [last]`. -/
theorem feed_snoc_eq (front : List U8) (last : U8) (s v u : ndp.Message ndp.RawReceiver)
    (hs : SendState s) (hfront : LinkNdRun.feed rawInst s front = ok v)
    (hv : (v.done || v.out.isSome) = false)
    (hlast : LinkNdRun.mbyte rawInst v last = ok u) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (front ++ [last]) = (u, []) := by
  have hsf := feed_open_eq front s hs v hfront hv
  have hvs : SendState v := by
    clear hsf
    induction front generalizing s with
    | nil => simp only [LinkNdRun.feed_nil, ok.injEq] at hfront; subst hfront; exact hs
    | cons b bs ih =>
      rw [LinkNdRun.feed_cons] at hfront
      obtain ⟨hb, hsb⟩ := sendByte_spec s hs b
      rw [hb, bind_ok] at hfront
      exact ih (sendByte s b) hsb hfront
  rw [CodecInputProofs.feed_cut, hsf]
  simp only [↓reduceIte, CodecInputProofs.feed, hv, Bool.false_eq_true]
  obtain ⟨hbl, _⟩ := sendByte_spec v hvs last
  rw [hlast, ok.injEq] at hbl
  rw [← hbl]

/-- One step of `run_option` when `receiver = none` either returns `(none, s)` or consumes one
complete option and leaves `out = some (.Ok (.More (.Option _)))` (`full = true`). -/
private theorem run_option_send (s : ndp.Message ndp.RawReceiver) (bytes : Slice U8)
    (hs : SendState s) (hnf : s.done = false) (hout : s.out = none) (hhave : s.option_have = 0#usize) :
    ∃ o u, ndp.Message.run_option rawInst s bytes = ok (o, u) ∧
      (o = none → u = s) ∧
      (∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (bytes.val.take n.val) = (u, []) ∧
        (u.done || u.out.isSome) = true) := by
  have none_case : ndp.Message.run_option rawInst s bytes = ok (none, s) →
      ∃ o u, ndp.Message.run_option rawInst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
        ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
          CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (bytes.val.take n.val) = (u, []) ∧
          (u.done || u.out.isSome) = true :=
    fun h => ⟨none, s, h, fun _ => rfl, by simp⟩
  by_cases hshort : bytes.val.length < 2
  · exact none_case (by simp [ndp.Message.run_option, show Slice.len bytes < 2#usize by scalar_tac])
  have hlong : ¬ (Slice.len bytes < 2#usize) := by scalar_tac
  obtain ⟨k, u, rest, hb⟩ : ∃ k u rest, bytes.val = k :: u :: rest := by
    match h : bytes.val with
    | [] => simp [h] at hshort
    | [_] => simp [h] at hshort
    | k :: u :: rest => exact ⟨k, u, rest, rfl⟩
  have hk : Slice.index_usize bytes 0#usize = ok k := by simp [Slice.index_usize, hb]
  have hu : Slice.index_usize bytes 1#usize = ok u := by simp [Slice.index_usize, hb]
  obtain ⟨rs, hst⟩ := option_started_total s.envelope.source s.header k
  rcases rs with started | e
  swap
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst])
  obtain ⟨rz, hsz⟩ := option_sized_total s.sending s.header started s.total k u
  rcases rz with ⟨sized, size⟩ | e
  swap
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz])
  by_cases hsmall : size.val < 8
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall])
  have hbig : 8 ≤ size.val := by omega
  have hbigv : ¬ (size.val < 8) := by omega
  cases hadd : Usize.checked_add s.total size with
  | none =>
    exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd])
  | some total =>
    have htotal := checked_add_some _ _ _ hadd
    have hr : U32.rMax = MAX := rfl
    by_cases hmax : MAX < total.val
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hmax])
    have hfits : total.val ≤ MAX := by omega
    by_cases hlen : bytes.val.length < size.val
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show ¬ (size ≤ bytes.length) by scalar_tac])
    have hlen' : size.val ≤ bytes.val.length := by omega
    obtain ⟨whole, hwv⟩ : ∃ w : Slice U8, w.val = bytes.val.take size.val :=
      ⟨Slice.from (bytes.val.take size.val) (by have := bytes.property; simp), Slice.from_val _ _⟩
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
        { «end» := size } = ok (some whole) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show size ≤ bytes.length by scalar_tac, ↓reduceIte]
      congr 2; apply Slice.ext; simp [hwv, List.slice]
    have hb2 : bytes.val.take size.val = k :: u :: (rest.take (size.val - 2)) := by
      rw [hb]
      obtain ⟨m, hm⟩ : ∃ m, size.val = m + 2 := ⟨size.val - 2, by omega⟩
      rw [hm]; rfl
    have hwhole_len : whole.val.length = size.val := by rw [hwv, List.length_take]; omega
    obtain ⟨body, hbv⟩ : ∃ b : Slice U8, b.val = rest.take (size.val - 2) :=
      ⟨Slice.from (rest.take (size.val - 2)) (by have := bytes.property; simp [hb] at *; omega),
        Slice.from_val _ _⟩
    have hget2 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) whole
        { start := 2#usize } = ok (some body) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        show 2#usize ≤ whole.length by (show 2 ≤ whole.val.length; omega), ↓reduceIte]
      congr 2; apply Slice.ext; simp [hbv, hwv, hb2, Slice.drop]
    have hbody_len : body.val.length = size.val - 2 := by
      rw [hbv, List.length_take]; simp [hb] at hlen'; omega
    obtain ⟨fl, hfl, h30, -⟩ := fixed_len_spec sized
    by_cases hfit : size.val - 2 < fl.val
    · exact none_case (by
        have hnone : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
            { «end» := fl } = ok none := by
          simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
            show ¬ (fl ≤ body.length) by (show ¬ (fl.val ≤ body.val.length); omega)]
        simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
          ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
          hfl, hnone])
    have hfit' : fl.val ≤ size.val - 2 := by omega
    obtain ⟨fields, hfv⟩ : ∃ f : Slice U8, f.val = body.val.take fl.val :=
      ⟨Slice.from (body.val.take fl.val) (by have := body.property; simp), Slice.from_val _ _⟩
    have hget3 : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
        { «end» := fl } = ok (some fields) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show fl ≤ body.length by (show fl.val ≤ body.val.length; omega), ↓reduceIte]
      congr 2; apply Slice.ext; simp [hfv, List.slice]
    obtain ⟨ow, how⟩ := option_whole_returns sized fields s.sending
    rcases ow with _ | (found | e)
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
        hfl, hget3, how])
    swap
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
        hfl, hget3, how])
    have hrd : ndp.Message.delivered rawInst s found = ok (.Ok (found, true)) := by
      simp [ndp.Message.delivered, ndp.delivered, hs.1]
    obtain ⟨cnt, hrun⟩ := LinkNdChecksum.run_ok s.sum whole
    rw [hwv] at hrun
    let final : ndp.Message ndp.RawReceiver := { s with
      sum := (bytes.val.take size.val).foldl ibyte s.sum
      total := total
      option := found
      option_have := 0#usize
      option_size := size
      option_start := s.total
      option_fields := .Ignore
      out := some (.Ok (.More (.Option found))) }
    refine ⟨some size, final, ?_, by simp, ?_⟩
    · simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
        hfl, hget3, how, hrd, hrun, final, hout]
    rintro n ⟨⟩
    refine ⟨by omega, hlen', ?_, by simp [final]⟩
    have h1 := take_snoc body.val (size.val - 3) (by omega)
    rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
    set init := body.val.take (size.val - 3)
    set last := body.val.getD (size.val - 3) 0#u8
    have hsplit : bytes.val.take size.val = (k :: u :: init) ++ [last] := by
      rw [hb2, ← hbv, h1]; simp
    have hinit : init.length + 3 = size.val := by simp [init]; omega
    have hfields : fields.val = (init ++ [last]).take fl.val := by rw [← h1, hfv]
    obtain ⟨v, r, f2, hfv_feed, hvd, hvo, hvhd, hvh2, hvsz, hvtot, hvrec, hvhdr, hvsnd, hvenv, hvsum, hfb, hrg⟩ :=
      LinkNdDriveBytes.feed_upto_last rawInst s k u last init started sized found size fl fields
        hnf hout hs.2.1 hhave (by omega) hst hsz hbig hinit hfl (by omega) hfields how
    have hlast_byte : LinkNdRun.mbyte rawInst v last = ok final := by
      obtain ⟨t, ht, hlast_ok⟩ := LinkNdRun.byte_body_last rawInst v last r f2 found true
        hvd hvo hvhd hvh2 hvsz (by omega) hfb
        (by rw [hrg]; simp [ndp.delivered, hvrec, hs.1])
      obtain ⟨t', ht', hfo⟩ := LinkNdRun.feed_option rawInst s k u last init started sized found
        found size fl true fields hnf hout hs.2.1 hhave (by omega) hst hsz hbig hinit hfl
        (by omega) hfields how (by simp [ndp.delivered, hs.1])
      have htot_eq : t' = total := UScalar.eq_of_val_eq (by omega)
      have hcat : k :: u :: (init ++ [last]) = (k :: u :: init) ++ [last] := by simp
      have hfo_split : LinkNdRun.feed rawInst s (k :: u :: (init ++ [last])) = LinkNdRun.mbyte rawInst v last := by
        rw [hcat, LinkNdRun.feed_append, hfv_feed, bind_ok, LinkNdRun.feed_cons]
        cases LinkNdRun.mbyte rawInst v last <;> simp [LinkNdRun.feed_nil]
      rw [← hfo_split, hfo]
      congr 1
      simp only [final, htot_eq, hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]
    rw [hsplit]
    exact feed_snoc_eq (k :: u :: init) last s v final hs hfv_feed (by simp [hvd, hvo]) hlast_byte

/-- `ndp.Message` is `CodecInputProofs.LawfulOn` `SendState`. -/
theorem send_lawful :
    CodecInputProofs.LawfulOn (ndp.Message.Insts.Fictionet_codecParseBytewise rawInst)
      (fun s => s.done || s.out.isSome) sendByte SendState where
  full_eq s _ := LinkNdRun.full_spec rawInst s
  byte_eq s hs b := (sendByte_spec s hs b).1
  run_eq s hs r hnf := by
    have hdone : s.done = false := by simp at hnf; exact hnf.1
    have hout : s.out = none := by
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnf
      exact hnf.2
    unfold ndp.Message.Insts.Fictionet_codecParseBytewise
    dsimp only
    unfold ndp.Message.Insts.Fictionet_codecParseBytewise.run
    rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop]
    rw [LinkNdRun.full_spec]
    simp only [hnf, bind_ok]
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) r
        { start := 0#usize } = ok (some r) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        show 0#usize ≤ r.length from by scalar_tac, ↓reduceIte]
      congr 2; apply Slice.ext; simp [Slice.drop]
    rw [hget0, bind_ok]
    simp only [hs.2.1, Bool.false_eq_true, ↓reduceIte]
    by_cases hhave : s.option_have = 0#usize
    · simp only [hhave, ↓reduceIte]
      obtain ⟨o, u, hro, hnone, hsome⟩ := run_option_send s r hs hdone hout hhave
      rw [hro, bind_ok]
      simp only [uncurry_apply_pair]
      cases o with
      | none =>
        rw [hnone rfl]
        exact ⟨0#usize, s, by simp, Nat.zero_le _, by simp [CodecInputProofs.feed]⟩
      | some size =>
        obtain ⟨hpos, hle, hfeed, hfull⟩ := hsome size rfl
        have hadd0 : 0#usize + size = ok size := by
          obtain ⟨t, ht, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := size) (by scalar_tac))
          have : t = size := UScalar.eq_of_val_eq (by simpa using hv)
          rwa [this] at ht
        refine ⟨size, u, ?_, hle, hfeed⟩
        simp only [bind_ok, uncurry_apply_pair, hadd0]
        rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop, LinkNdRun.full_spec]
        simp only [hfull, ↓reduceIte, bind_ok]
    · simp only [hhave, ↓reduceIte]
      exact ⟨0#usize, s, by simp, Nat.zero_le _, by simp [CodecInputProofs.feed]⟩
  byte_inv s hs b := (sendByte_spec s hs b).2

/-- Invariant between options during `PutMessage.new`'s `view.read` call. -/
structure BetweenSend (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (pos : Nat) (s : ndp.Message ndp.RawReceiver) : Prop where
  envelope : s.envelope = env
  receiver : s.receiver = none
  sending : s.sending = true
  done : s.done = false
  ended : s.ended = false
  out : s.out = none
  header_done : s.header_done = true
  have0 : s.option_have = 0#usize
  header : s.header = H
  total : s.total.val = hdrBytes.length + pos
  sum : Holds s.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val.take pos)

namespace LinkNdEncodeInternal

/-- `CodecInputProofs.feed` from a non-full state consumes up to the first full state. -/
theorem codec_feed_err_at (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (pre : List U8) (b : U8) (post : List U8) (v t : ndp.Message ndp.RawReceiver) (e : ndp.Error)
    (hpre : LinkNdRun.feed rawInst s pre = ok v) (hvd : v.done = false) (hvo : v.out = none)
    (hb : LinkNdRun.mbyte rawInst v b = ok t) (ht : t.out = some (.Err e)) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (pre ++ b :: post) =
      (t, post) := by
  have h1 := feed_snoc_eq pre b s v t hs hpre (by simp [hvd, hvo]) hb
  have hcat : pre ++ b :: post = (pre ++ [b]) ++ post := by simp
  rw [hcat, CodecInputProofs.feed_cut, h1]
  simp only [↓reduceIte]
  exact CodecInputProofs.feed_full _ _ t post (by simp [ht])

/-- Feeding body octets when `option_fixed.whole` returns `Err e` reaches `out = some (.Err e)`. -/
theorem feed_body_whole_err (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (k u : U8) (body tail : List U8) (started sized : ndp.NdOption) (size fl : Usize)
    (fields : Slice U8) (e : ndp.Error)
    (hnf : s.done = false) (hout : s.out = none) (hhave : s.option_have = 0#usize)
    (hroom : s.total.val + size.val ≤ MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started))
    (hsized : ndp.option_sized s.sending s.header started s.total k u = ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hblen : body.length + 2 = size.val)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (h30 : fl.val ≤ 30)
    (hle : fl.val ≤ body.length) (hflpos : 0 < fl.val)
    (hfields : fields.val = body.take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields s.sending = ok (some (.Err e))) :
    ∃ t rem', CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (k :: u :: (body ++ tail)) =
      (t, rem') ∧ t.out = some (.Err e) := by
  obtain ⟨t1, ht1, hk⟩ := LinkNdRun.byte_kind rawInst s k started hnf hout hs.2.1 hhave (by omega) hstart
  obtain ⟨f0, hbody⟩ := LinkNdRun.body_spec sized
  obtain ⟨t2, ht2, hu⟩ := LinkNdRun.byte_length rawInst (afterKind s k t1 started) u k sized size f0
    hnf hout hs.2.1 rfl rfl (by show t1.val < MAX; omega)
    (by simpa [afterKind, counted] using hsized) hbig hbody
  have hf0_body : f0 = .Body 0#usize (Array.repeat 30#usize 0#u8) := by
    unfold ndp.option_fixed.Fields.body at hbody
    rw [hfl, bind_ok] at hbody
    have hne : fl ≠ 0#usize := fun h => by rw [h] at hflpos; simp at hflpos
    simpa [hne] using hbody.symm
  let pref := body.take (fl.val - 1)
  let b := body[fl.val - 1]'(by omega)
  let restBody := body.drop fl.val
  have hbody_split : body = pref ++ b :: restBody := by
    have h1 : body = body.take (fl.val - 1) ++ body.drop (fl.val - 1) := (List.take_append_drop _ _).symm
    rw [h1, List.drop_eq_getElem_cons (by omega), show fl.val - 1 + 1 = fl.val by omega]
  have hpref_len : pref.length = fl.val - 1 := by simp [pref]; omega
  obtain ⟨a1, arr, ha1v, harr, hrun⟩ := LinkNdRun.gather_run sized s.sending fl hfl h30
    pref 0#usize (Array.repeat 30#usize 0#u8) (by show 0 + pref.length < fl.val; omega)
  have ha1_val : a1.val = fl.val - 1 := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    omega
  have hfrun : LinkNdRun.frun s.sending f0 sized pref = ok (.Ok (.Body a1 arr, sized)) := by
    rw [hf0_body]; exact hrun
  have h2val : (2#usize : Usize).val = 2 := rfl
  have ht2' : t2.val = s.total.val + 2 := by
    simp only [afterKind, counted] at ht2; omega
  obtain ⟨t3, c3, ht3, hc3, hmid⟩ := LinkNdRun.feed_mid rawInst pref
    (afterLength (afterKind s k t1 started) u t2 sized size f0)
    (.Body a1 arr) sized hnf hout hs.2.1
    (by show 2 ≤ (2#usize : Usize).val; omega)
    (by show (2#usize : Usize).val + pref.length < size.val; omega)
    (by show t2.val + pref.length ≤ MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hfrun)
  set v := { (afterLength (afterKind s k t1 started) u t2 sized size f0) with
    sum := pref.foldl ibyte (afterLength (afterKind s k t1 started) u t2 sized size f0).sum
    total := t3
    option_have := c3
    option := sized
    option_fields := .Body a1 arr }
  have hpre_feed : LinkNdRun.feed rawInst s (k :: u :: pref) = ok v := by
    rw [LinkNdRun.feed_cons, hk, bind_ok, LinkNdRun.feed_cons, hu, bind_ok, hmid]
  have hlast_fields : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Err e, .Ignore) := by
    obtain ⟨sl_ga, hsl_ga, hga⟩ := LinkNdRun.gather_last sized b s.sending a1 fl arr hfl (by omega) h30
    have harr_take : sl_ga.val = fields.val := by
      rw [hsl_ga, hfields, show a1.val + 1 = fl.val by omega, show fl.val = (fl.val - 1) + 1 by omega]
      rw [LinkNdRun.take_snoc body (fl.val - 1) (by omega),
        show body.getD (fl.val - 1) 0#u8 = b from by simp [List.getD_eq_getElem?_getD, show fl.val - 1 < body.length by omega, b]]
      have harr30 : arr.val.length = 30 := by simp
      rw [ha1_val, LinkNdRun.take_set_succ arr.val (fl.val - 1) b (by omega)]
      rw [← ha1_val, harr]
      simp [pref, ha1_val]
    have hfl_eq : sl_ga = fields := Slice.ext _ _ harr_take
    rw [show v.option_fields = .Body a1 arr from rfl,
      show v.option = sized from rfl, show v.sending = s.sending from rfl, hga, hfl_eq, hwhole, bind_ok]
  obtain ⟨t, hb_err, hto⟩ := LinkNdDriveBytes.byte_body_err rawInst v b e .Ignore hnf hout hs.2.1
    (by simp only [v, afterLength, afterKind, counted] at hc3 ⊢; omega)
    (by simp only [v, afterLength, afterKind, counted] at ht3 ⊢; omega) hlast_fields
  refine ⟨t, restBody ++ tail, ?_, hto⟩
  have hcat : k :: u :: (body ++ tail) = (k :: u :: pref) ++ b :: (restBody ++ tail) := by
    rw [hbody_split]; simp [List.append_assoc]
  rw [hcat]
  exact codec_feed_err_at s hs (k :: u :: pref) b (restBody ++ tail) v t e hpre_feed hnf hout hb_err hto

/-- Feeding truncated body octets reaches either `out = some (.Err _)` or empties the input with
`option_have ≠ 0`. -/
theorem feed_body_trunc (l : List U8) : ∀ (v : ndp.Message ndp.RawReceiver),
    SendState v → v.done = false → v.out = none → 2 ≤ v.option_have.val →
    v.option_have.val + l.length < v.option_size.val → v.total.val + l.length ≤ MAX →
    LinkNdDriveBytes.FieldsOk v.option v.option_fields →
    let (w, rem') := CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte v l
    (∃ e, w.out = some (.Err e)) ∨ (rem' = [] ∧ w.done = false ∧ w.out = none ∧ w.option_have ≠ 0#usize) := by
  induction l with
  | nil =>
    intro v _ hnf hout hh2 _ _ _
    simp only [CodecInputProofs.feed]
    right; refine ⟨trivial, hnf, hout, fun h => by rw [h] at hh2; simp at hh2⟩
  | cons b bs ih =>
    intro v hv hnf hout hh2 hlt hroom hok
    obtain ⟨r, f, hF, hok2⟩ := LinkNdDriveBytes.fields_byte_ok v.option_fields v.option b v.sending hok
    have hvf : (v.done || v.out.isSome) = false := by simp [hnf, hout]
    simp only [CodecInputProofs.feed, hvf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hbs, hvs⟩ := sendByte_spec v hv b
    rcases r with r1 | e
    · obtain ⟨t, c, ht, hc, hbyte⟩ := LinkNdRun.byte_body_mid rawInst v b r1 f hnf hout hv.2.1 hh2
        (by simp at hlt; omega) (by simp at hroom; omega) hF
      rw [hbyte, ok.injEq] at hbs
      rw [← hbs]
      exact ih _ (by rw [hbs]; exact hvs) hnf hout (by simp [afterBody, counted]; omega)
        (by simp [afterBody, counted] at *; omega) (by simp [afterBody, counted] at *; omega)
        (hok2 r1 rfl)
    · obtain ⟨t, hbe, hto⟩ := LinkNdDriveBytes.byte_body_err rawInst v b e f hnf hout hv.2.1
        hh2 (by simp at hroom; omega) hF
      rw [hbe, ok.injEq] at hbs
      rw [← hbs, CodecInputProofs.feed_full _ _ t bs (by simp [hto])]
      exact Or.inl ⟨e, hto⟩

/-- `Piece` validity strengthened to preserve `bytes` and `end`. -/
def pieceValidOn (options : Slice U8) (p : fictionet_core.piece.Piece (Slice U8)) : Prop :=
  CodecMeaning.pieceValid id p ∧ p.bytes = options ∧ p.end = Slice.len options

theorem piece_fifo_on (options : Slice U8) :
    CodecInputProofs.Fifo parse.Borrowed.Insts.CoreConvertAsRefSliceU8
      (CodecMeaning.pieceHeld id) (pieceValidOn options) where
  next_eq := by
    intro p ⟨⟨h1, h2⟩, hb, he⟩
    by_cases hlt : p.start.val < p.end.val
    · have hl := p.bytes.property
      have hc := Usize.checked_add_bv_spec p.start 1#usize
      rcases hca : Usize.checked_add p.start 1#usize with _ | st
      · rw [hca] at hc; simp at hc; scalar_tac
      · rw [hca] at hc
        obtain ⟨-, hst, -⟩ := hc
        rw [CodecMeaning.pieceHeld, CodecMeaning.slice_cons _ _ _ hlt h2]
        refine ⟨{ p with start := st }, ?_, ⟨⟨by simp at hst ⊢; omega, h2⟩, hb, he⟩, ?_⟩
        · have hne : ¬ (p.start ≥ p.end) := by
            intro hge; have := (UScalar.le_equiv _ _).mp hge; omega
          have hlt_len : p.start.val < p.bytes.val.length := by
            have h2' : p.end.val ≤ p.bytes.val.length := h2
            omega
          simp only [
            fictionet_core.piece.Piece.take_byte,
            fictionet_core.piece.Piece.is_empty, hne, decide_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok, CodecMeaning.borrowed_as_ref, core.slice.Slice.get,
            core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
            List.getElem?_eq_getElem hlt_len, lift, hca]
          rfl
        · simp only [CodecMeaning.pieceHeld]; simp at hst; rw [hst]
    · have heq : p.start.val = p.end.val := by omega
      have hh : CodecMeaning.pieceHeld id p = [] := by simp [CodecMeaning.pieceHeld, List.slice, heq]
      rw [hh]
      refine ⟨p, ?_, ⟨⟨h1, h2⟩, hb, he⟩, hh⟩
      have hge : p.start ≥ p.end := (UScalar.le_equiv _ _).mpr (by omega)
      simp [fictionet_core.piece.Piece.take_byte, fictionet_core.piece.Piece.is_empty, hge]
  ready_eq := by
    intro p ⟨hp, _, _⟩
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref p hp
    exact ⟨r, hr, hrv ▸ List.prefix_refl _⟩
  skip_eq := by
    intro p ⟨⟨h1, h2⟩, hb, he⟩ r hr n hn
    obtain ⟨r', hr', hrv⟩ := CodecMeaning.piece_ready id
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref p ⟨h1, h2⟩
    have hr2 : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p = ok r := hr
    rw [hr2] at hr'
    have hrr : r = r' := by simpa using hr'
    rw [← hrr] at hrv
    have hlen : r.val.length = p.end.val - p.start.val := by
      rw [hrv, CodecMeaning.pieceHeld]; simp only [List.slice, List.length_take, List.length_drop]; omega
    have hmax : p.end.val ≤ Usize.max := by scalar_tac
    obtain ⟨st, hst⟩ : ∃ st : Usize, core.num.Usize.saturating_add p.start
        (core.cmp.impls.OrdUsize.min n (core.num.Usize.saturating_sub p.end p.start)) = st := ⟨_, rfl⟩
    have hsum : st.val = p.start.val + n.val := by
      rw [← hst, Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, CodecMeaning.usize_sat_sub_val]
      omega
    refine ⟨{ p with start := st }, ?_, ⟨⟨by simp only; omega, h2⟩, hb, he⟩, ?_⟩
    · simp [fictionet_core.piece.Piece.skip, fictionet_core.piece.Piece.len, lift, hst]
    · simp only [CodecMeaning.pieceHeld]; rw [hsum, CodecMeaning.slice_drop]


end LinkNdEncodeInternal

end LinkNdEncode
