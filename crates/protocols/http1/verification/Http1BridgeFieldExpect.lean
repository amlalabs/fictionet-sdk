import Http1BridgeFieldKnown
import Http1Reference.Expect

/-! # Bridge: `field.rs`, the Expect field

`Expect = #expectation`, `expectation = token [ "=" ( token / quoted-string )
parameters ]` (RFC 9110 10.1.1, 5.6.6). The member `Expectations` reads one
expectation as `scanExpectation` does, its parameter loop as `scanParamsGo`;
`field::expect` is then `listOf` with `scanExpectation` over the combined
value, and for a recipient its `continue_100` is the reference's
`hasExpect100B`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

theorem expect_loop_stop (sec : Slice U8) (rows : Slice http1.lines.Row)
    (c : http1.field.Cursor) (valid : Bool) :
    http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop sec rows c
      valid false = ok (c, valid) := by
  rw [http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop]
  simp

theorem token_empty {c : http1.field.Cursor} {i : Usize} {s : Bytes}
    (hiv : i.val = c.at.val + (s.takeWhile isTchar).length) (h : s.takeWhile isTchar = []) :
    i = c.at := UScalar.eq_of_val_eq (by rw [hiv, h]; rfl)

theorem token_nonempty {c : http1.field.Cursor} {i : Usize} {s : Bytes}
    (hiv : i.val = c.at.val + (s.takeWhile isTchar).length) (h : s.takeWhile isTchar ≠ []) :
    ¬ i = c.at := fun e => h (by
  have := congrArg UScalar.val e
  rw [hiv] at this
  exact List.eq_nil_of_length_eq_zero (by omega))

theorem takeWhile_nil_of_head {p : Http1Spec.Byte → Bool} {y : Http1Spec.Byte} {r : Bytes}
    (hy : p y = false) : (y :: r).takeWhile p = [] := by
  simp [hy]

theorem dropWhile_self_of_head {p : Http1Spec.Byte → Bool} {y : Http1Spec.Byte} {r : Bytes}
    (hy : p y = false) : (y :: r).dropWhile p = y :: r := by
  simp [hy]

theorem takeWhile_ne_nil_of_head {p : Http1Spec.Byte → Bool} {y : Http1Spec.Byte} {r : Bytes}
    (hy : p y = true) : (y :: r).takeWhile p ≠ [] := by
  simp [hy]

/-- The parameter loop of `Expectations::member`: `*( OWS ";" OWS [ parameter ] )`
read as `scanParamsGo` reads it (RFC 9110 5.6.6). -/
theorem expect_loop_spec (sec : Slice U8) (rows : Slice http1.lines.Row) :
    ∀ (fuel : Nat) (c : http1.field.Cursor) (s : Bytes), s.length < fuel → Reads sec rows c s →
      ∃ b c', http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
          sec rows c true true = ok (c', b) ∧
        b = (scanParamsGo fuel s).isSome ∧
        ∀ rest, scanParamsGo fuel s = some rest → Reads sec rows c' rest := by
  intro fuel
  induction fuel with
  | zero => intro c s hl; omega
  | succ f ih =>
    intro c s hl h
    rw [http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop]
    simp only [↓reduceIte]
    obtain ⟨b, c1, hsc, hyes, hno⟩ := semicolon_spec h
    rw [hsc, bind_ok]
    show ∃ b' c', (if b = true then _ else _) = ok (c', b') ∧ _
    have hds := dropWhile_length_le isWsp s
    by_cases hx : (s.dropWhile isWsp).head? = some bSemi
    · obtain ⟨rfl, h1⟩ := hyes hx
      rw [if_t rfl]
      obtain ⟨q, hd⟩ : ∃ q, s.dropWhile isWsp = bSemi :: q := by
        cases hd : s.dropWhile isWsp with
        | nil => rw [hd] at hx; cases hx
        | cons x q =>
          rw [hd] at hx
          simp only [List.head?_cons, Option.some.injEq] at hx
          exact ⟨q, by rw [hx]⟩
      rw [hd] at h1 hds
      simp only [List.drop_succ_cons, List.drop_zero] at h1
      simp only [List.length_cons] at hds
      rw [Fields.scanParamsGo_semi f s q hd]
      obtain ⟨i, hi, hiv, _, hr⟩ := token_spec h1
      rw [hi, bind_ok]
      show ∃ b' c', (if (i != c1.at) = true then _ else _) = ok (c', b') ∧ _
      have hq0 := dropWhile_length_le isWsp q
      cases hq : q.dropWhile isWsp with
      | nil =>
        rw [hq] at hr hiv
        have hic := token_empty hiv rfl
        rw [if_f (by simp [hic])]
        rw [http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop]
        simp only [↓reduceIte]
        obtain ⟨b2, c2, hsc2, _, hno2⟩ := semicolon_spec hr
        obtain ⟨rfl, rfl⟩ := hno2 (by simp)
        rw [hsc2, bind_ok]
        show ∃ b' c', (if false = true then _ else _) = ok (c', b') ∧ _
        rw [if_f (by simp), expect_loop_stop, Fields.paramsAfterSemi_end f q hq]
        refine ⟨true, _, rfl, rfl, fun rest e => ?_⟩
        cases e
        simpa using hr
      | cons y r =>
        rw [hq] at hr hiv hq0
        simp only [List.length_cons] at hq0
        by_cases hy : isTchar y = true
        · have hne : ¬ i.val = c1.at.val := fun e =>
            token_nonempty hiv (takeWhile_ne_nil_of_head hy) (UScalar.eq_of_val_eq e)
          rw [if_t (by simp [bne_usize, hne])]
          have hdr : (y :: r).dropWhile isTchar = r.dropWhile isTchar := by
            simp [hy]
          rw [hdr] at hr
          rw [peek_spec hr, bind_ok]
          simp only [lift, bind_ok]
          have hrl := dropWhile_length_le isTchar r
          cases hz : r.dropWhile isTchar with
          | nil =>
            rw [hz] at hr
            rw [if_f (code_ne_lit _ _ (by simp)), expect_loop_stop]
            refine ⟨false, _, rfl, ?_, fun rest e => ?_⟩
            · simp [Fields.paramsAfterSemi, hq, hy, hz]
            · simp [Fields.paramsAfterSemi, hq, hy, hz] at e
          | cons z v =>
            rw [hz] at hr hrl
            simp only [List.length_cons] at hrl
            by_cases hze : z = bEq
            · subst hze
              rw [if_t ((code_eq_lit _ _).mpr (by simp [sb_eq]))]
              obtain ⟨c3, hc3, h3⟩ := bump_spec hr
              rw [hc3, bind_ok]
              simp only [List.tail_cons] at h3
              obtain ⟨vb, c4, htq, hvb, hrest⟩ := token_or_quoted_spec h3
              rw [htq, bind_ok]
              show ∃ b' c', http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
                sec rows c4 vb vb = ok (c', b') ∧ _
              cases hs : scanTokenOrQuoted v with
              | none =>
                rw [hs] at hvb
                simp only [Option.isSome_none] at hvb
                subst hvb
                rw [expect_loop_stop]
                refine ⟨false, _, rfl, ?_, fun rest e => ?_⟩
                · simp [Fields.paramsAfterSemi, hq, hy, hz, hs]
                · simp [Fields.paramsAfterSemi, hq, hy, hz, hs] at e
              | some p =>
                obtain ⟨w, rest⟩ := p
                rw [hs] at hvb
                simp only [Option.isSome_some] at hvb
                subst hvb
                rw [Fields.paramsAfterSemi_param f q y r v w rest hq hy hz hs]
                have hlen : rest.length < f := by
                  obtain ⟨raw, hraw, _⟩ := (scanTokenOrQuoted_iff v w rest).mp hs
                  have : rest.length ≤ v.length := by rw [hraw]; simp
                  omega
                exact ih c4 rest hlen (hrest w rest hs)
            · rw [if_f (code_ne_lit _ _ (by simp [sb_eq, hze])), expect_loop_stop]
              have hzb : (z == bEq) = false := by simpa using hze
              refine ⟨false, _, rfl, ?_, fun rest e => ?_⟩
              · simp [Fields.paramsAfterSemi, hq, hy, hz, hzb]
              · simp [Fields.paramsAfterSemi, hq, hy, hz, hzb] at e
        · have hy' : isTchar y = false := by simpa using hy
          have hic := token_empty hiv (takeWhile_nil_of_head hy')
          rw [if_f (by simp [hic])]
          rw [dropWhile_self_of_head hy'] at hr
          rw [Fields.paramsAfterSemi_empty f q y r hq hy']
          exact ih _ (y :: r) (by simp; omega) hr
    · obtain ⟨rfl, rfl⟩ := hno hx
      rw [if_f (by simp), expect_loop_stop]
      have href : scanParamsGo (f + 1) s = some s := by
        apply Fields.scanParamsGo_stop
        intro x q hd hxs
        rw [hd, hxs] at hx
        exact hx rfl
      rw [href]
      exact ⟨true, _, rfl, rfl, fun rest e => by cases e; exact h⟩

/-! ## The member -/

/-- What the Expect member keeps of an expectation: whether it is
"100-continue" (`scanExpectation`'s flag) or some other one. -/
def expectAbsorb (m : http1.field.Expectations) (b : Bool) : http1.field.Expectations :=
  if b then { m with continue_100 := true } else { m with other := true }

theorem lower_continue : lowerBytes (str "100-continue") = str "100-continue" := by
  decide +kernel

/-- The Expect member reads as `scanExpectation`. -/
theorem expectations_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReads http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanExpectation expectAbsorb where
  read := by
    intro m c x r h _ _
    obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
    show ∃ b m' c', http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member
      m sec rows c = ok (b, m', c') ∧ _
    unfold http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member
    rw [hi, bind_ok]
    show ∃ b m' c', (if i = c.at then _ else _) = ok (b, m', c') ∧ _
    by_cases h0 : (x :: r).takeWhile isTchar = []
    · rw [if_t (token_empty hiv h0)]
      refine ⟨false, m, _, rfl, by unfold scanExpectation; simp [h0], fun a rest e => ?_⟩
      unfold scanExpectation at e
      simp [h0] at e
    have hne : ((x :: r).takeWhile isTchar).isEmpty = false := by
      cases hq : (x :: r).takeWhile isTchar with
      | nil => exact absurd hq h0
      | cons _ _ => rfl
    rw [if_f (token_nonempty hiv h0), peek_spec hr, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨o, ho, hov⟩ := part_spec sec c.at i
    have hso : sb o = (x :: r).takeWhile isTchar := by rw [sb, hov, ← hseg]
    have h100 : sb (Array.to_slice (Array.make 12#usize [49#u8, 48#u8, 48#u8, 45#u8, 99#u8,
        111#u8, 110#u8, 116#u8, 105#u8, 110#u8, 117#u8, 101#u8])) = str "100-continue" := by
      decide +kernel
    cases hd : (x :: r).dropWhile isTchar with
    | nil =>
      rw [hd] at hr
      have hb : (code ([] : Bytes).head? != UScalar.cast .U16 61#u8) = true := by
        rw [bne_iff_ne]
        exact code_ne_lit none 61#u8 (by simp)
      rw [hb]
      simp only [↓reduceIte]
      rw [ho, bind_ok]
      simp only [same_spec, bind_ok, hso, h100, ← ciEq_lower _ _ lower_continue]
      have hsc : scanExpectation (x :: r) =
          some (ciEq ((x :: r).takeWhile isTchar) (str "100-continue"), []) := by
        unfold scanExpectation
        simp [hne, hd]
      rw [hsc]
      cases hc : ciEq ((x :: r).takeWhile isTchar) (str "100-continue")
      · refine ⟨true, _, _, rfl, rfl, fun a rest e => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
      · refine ⟨true, _, _, rfl, rfl, fun a rest e => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
    | cons z v =>
      rw [hd] at hr
      by_cases hz : z = bEq
      · subst hz
        have hb : (code (bEq :: v).head? != UScalar.cast .U16 61#u8) = false := by
          rw [(code_eq_lit (bEq :: v).head? 61#u8).mpr (by simp [sb_eq])]
          simp
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c2, hc2, h2⟩ := bump_spec hr
        rw [hc2, bind_ok]
        simp only [List.tail_cons] at h2
        obtain ⟨vb, c3, htq, hvb, hrest⟩ := token_or_quoted_spec h2
        rw [htq, bind_ok]
        show ∃ b m' c', (Aeneas.Std.bind (http1.field.Expectations.Insts.Fictionet_proto_http1Http1FieldMember.member_loop sec rows c3 vb vb) _) = ok (b, m', c') ∧ _
        have hsc : scanExpectation (x :: r) =
            match scanTokenOrQuoted v with
            | none => none
            | some (_, rest) => (scanParameters rest).map (fun rest' => (false, rest')) := by
          unfold scanExpectation
          simp [hne, hd]
          rfl
        rw [hsc]
        cases hs : scanTokenOrQuoted v with
        | none =>
          rw [hs] at hvb
          simp only [Option.isSome_none] at hvb
          subst hvb
          rw [expect_loop_stop, bind_ok]
          exact ⟨false, _, _, rfl, rfl, fun a rest e => by cases e⟩
        | some p =>
          obtain ⟨w, rest⟩ := p
          rw [hs] at hvb
          simp only [Option.isSome_some] at hvb
          subst hvb
          obtain ⟨b, c4, hl, hb4, hr4⟩ := expect_loop_spec sec rows (rest.length + 1) c3 rest
            (by omega) (hrest w rest hs)
          rw [hl, bind_ok]
          refine ⟨b, _, _, rfl, ?_, fun a rest' e => ?_⟩
          · rw [hb4]
            unfold scanParameters
            cases hp : scanParamsGo (rest.length + 1) rest <;> simp [hp]
          · unfold scanParameters at e
            cases hp : scanParamsGo (rest.length + 1) rest with
            | none => simp [hp] at e
            | some rest'' =>
              simp [hp] at e
              obtain ⟨h1, h2⟩ := e
              subst h1 h2
              exact ⟨rfl, hr4 _ hp⟩
      · have hb : (code (z :: v).head? != UScalar.cast .U16 61#u8) = true := by
          rw [bne_iff_ne]
          exact code_ne_lit _ 61#u8 (by simp [hz, sb_eq])
        rw [hb]
        simp only [↓reduceIte]
        rw [ho, bind_ok]
        simp only [same_spec, bind_ok, hso, h100, ← ciEq_lower _ _ lower_continue]
        have hzb : (z == bEq) = false := by simpa using hz
        have hsc : scanExpectation (x :: r) =
            some (ciEq ((x :: r).takeWhile isTchar) (str "100-continue"), z :: v) := by
          unfold scanExpectation
          simp [hne, hd, hzb]
        rw [hsc]
        cases hc : ciEq ((x :: r).takeWhile isTchar) (str "100-continue")
        · refine ⟨true, _, _, rfl, rfl, fun a rest e => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨rfl, hr⟩
        · refine ⟨true, _, _, rfl, rfl, fun a rest e => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨rfl, hr⟩
  shrink := by
    intro s a rest e
    obtain ⟨raw, hs, _, hne⟩ := Fields.scanExpectation_ok.sound s a rest e
    rw [hs, List.length_append]
    cases raw with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

theorem expectAbsorb_fold (bs : List Bool) (m : http1.field.Expectations) :
    bs.foldl expectAbsorb m =
      { continue_100 := m.continue_100 || bs.contains true,
        other := m.other || bs.contains false } := by
  induction bs generalizing m with
  | nil => cases m; simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨c, o⟩ := m
    cases b <;> simp [expectAbsorb]

/-! ## The field -/

/-- `field::expect`: whether the Expect value is a list of expectations
(`listOf` with `scanExpectation`, RFC 9110 10.1.1), whether one is
"100-continue" and whether one is something else. A section with no Expect
line has a valid, empty one. -/
theorem expect_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (ov : Option Bytes) (hj : JoinedOpt sec rows first.val ov) (sender : Bool) :
    http1.field.expect sec rows first sender =
      ok (match ov.map (listOf sender scanExpectation) with
      | none => { valid := true, continue_100 := false, other := false }
      | some none => { valid := false, continue_100 := false, other := false }
      | some (some bs) =>
          { valid := true, continue_100 := bs.contains true, other := bs.contains false }) := by
  unfold http1.field.expect
  cases ov with
  | none =>
    rw [if_t (usize_eq_zero hj)]
    rfl
  | some v =>
    rw [if_f (usize_ne_zero (Joined.ne_zero hj))]
    obtain ⟨m', hl, hes⟩ := list_spec _ sec rows scanExpectation expectAbsorb
      (expectations_reads sec rows)
      (fun x r a rest e => by
        obtain ⟨raw, hs, hR, hne⟩ := Fields.scanExpectation_ok.sound _ a rest e
        cases raw with
        | nil => exact absurd rfl hne
        | cons y t =>
          simp only [List.cons_append, List.cons.injEq] at hs
          rw [hs.1]
          exact Fields.scanExpectation_ok.head y t a hR)
      (by simp [scanExpectation]) first v hj ⟨false, false⟩ sender
    rw [hl, bind_ok]
    cases hlo : listOf sender scanExpectation v with
    | none => simp [hlo]
    | some bs =>
      rw [hes bs hlo, expectAbsorb_fold]
      simp only [Option.map_some, hlo]
      simp

/-- `field::expect` as a recipient reads it: `continue_100` is the
reference's `hasExpect100B` over the fields `fs` whose combined Expect value
the section holds. -/
theorem expect_recipient (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (fs : List Field) (hj : JoinedOpt sec rows first.val (combinedValue fs (str "Expect"))) :
    ∃ ex, http1.field.expect sec rows first false = ok ex ∧
      ex.continue_100 = hasExpect100B fs := by
  rw [expect_spec sec rows first _ hj false]
  refine ⟨_, rfl, ?_⟩
  unfold hasExpect100B
  clear hj
  generalize combinedValue fs (str "Expect") = ov
  cases ov with
  | none => rfl
  | some v =>
    simp only [Option.map_some, listOf, Bool.false_eq_true, ite_false]
    cases recipientList scanExpectation v <;> rfl

#print axioms expect_loop_spec
#print axioms expectations_reads
#print axioms expect_spec
#print axioms expect_recipient

end Http1Bridge.Field
