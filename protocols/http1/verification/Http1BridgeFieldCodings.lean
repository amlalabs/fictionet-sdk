import Http1BridgeFieldMember
import Http1Reference.Coding

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-- What the Transfer-Encoding member keeps of a coding it read (`field.rs`
`impl Member for Codings`): one more coding, one more chunked coding when it is
chunked, whether the last is chunked, and whether a chunked or a compression
coding had parameters. -/
def codingsAbsorb (m : http1.field.Codings) (tc : TransferCoding) : http1.field.Codings :=
  { m with
    count := core.num.Usize.wrapping_add m.count 1#usize
    chunked := if isChunked tc then core.num.Usize.wrapping_add m.chunked 1#usize else m.chunked
    last_chunked := isChunked tc
    chunked_params := m.chunked_params || (isChunked tc && !tc.params.isEmpty)
    compression_params := m.compression_params || (isCompressionCoding tc && !tc.params.isEmpty) }

/-- With no leading whitespace, skipping OWS leaves the octets unchanged. -/
theorem dropWhile_of_startsWs_false (s : Bytes) (h : startsWs s = false) :
    s.dropWhile isWsp = s := by
  apply dropWhile_of_head
  intro x r e
  subst s
  exact h

/-- A token or quoted-string cannot start with whitespace. -/
theorem scanTokenOrQuoted_wsp (s : Bytes) (h : startsWs s = true) :
    scanTokenOrQuoted s = none := by
  cases he : scanTokenOrQuoted s with
  | none => rfl
  | some p =>
    obtain ⟨raw, hs, hT, _⟩ := (scanTokenOrQuoted_iff s p.1 p.2).mp he
    cases s with
    | nil => cases h
    | cons x r =>
      have hn := tokenOrQuoted_head hT p.2 x r hs.symm
      simp [startsWs, hn] at h

/-- The parameter-value scanner accepts OWS around the equals sign precisely
when BWS is allowed; the sender rejects either nonempty run. -/
theorem scanParamValue_ows (sender : Bool) (s : Bytes) :
    scanParamValue (!sender) s =
      match s.dropWhile isWsp with
      | [] => none
      | e :: r => if e == bEq then
          if sender && (startsWs s || startsWs r) then none
          else scanTokenOrQuoted (r.dropWhile isWsp)
        else none := by
  cases sender with
  | false => simp [scanParamValue, skipBws]; rfl
  | true =>
    by_cases hs : startsWs s = true
    · have he : scanParamValue false s = none := by
        cases s with
        | nil => cases hs
        | cons x r =>
          have hx : x ≠ bEq := by
            intro e
            subst x
            cases hs
          simp [scanParamValue, skipBws, hx]
      simp only [Bool.not_true, he, hs, Bool.true_or, Bool.and_self, ↓reduceIte]
      cases s.dropWhile isWsp with
      | nil => rfl
      | cons e r => simp
    · have hs' : startsWs s = false := Bool.eq_false_iff.mpr hs
      rw [dropWhile_of_startsWs_false s hs']
      cases s with
      | nil => rfl
      | cons e r =>
        simp only [Bool.not_true, scanParamValue, skipBws, Bool.false_eq_true,
          ↓reduceIte, hs', Bool.false_or, Bool.true_and]
        by_cases hr : startsWs r = true
        · rw [scanTokenOrQuoted_wsp r hr, hr]
          cases e == bEq <;> rfl
        · have hr' : startsWs r = false := Bool.eq_false_iff.mpr hr
          rw [dropWhile_of_startsWs_false r hr', hr']
          rfl

/-- `field::transfer_parameter` reads a token name and the reference's
`scanParamValue`, accepting BWS only for a recipient. On success the cursor
stands before the reference's remaining octets. -/
theorem transfer_parameter_spec {sec : Slice U8} {rows : Slice http1.lines.Row}
    {c : http1.field.Cursor} {s : Bytes} (h : Reads sec rows c s) (sender : Bool) :
    ∃ b c', http1.field.transfer_parameter sec rows c sender = ok (b, c') ∧
      b = (if (scanToken s).1.isEmpty then none
        else scanParamValue (!sender) (scanToken s).2).isSome ∧
      ∀ v r, (scanToken s).1.isEmpty = false →
        scanParamValue (!sender) (scanToken s).2 = some (v, r) → Reads sec rows c' r := by
  obtain ⟨i, hi, hiv, _, hr⟩ := token_spec h
  have key : http1.field.transfer_parameter sec rows c sender =
      (if i = c.at then ok (false, { c with «at» := i }) else do
        let (before, c1) ← http1.field.Cursor.ows { c with «at» := i } sec
        let e ← http1.field.Cursor.peek c1 sec
        if (e != UScalar.cast .U16 61#u8) = true then ok (false, c1) else do
          let c2 ← http1.field.Cursor.bump c1 rows
          let (after, c3) ← http1.field.Cursor.ows c2 sec
          if sender && (before || after) then ok (false, c3)
          else http1.field.Cursor.token_or_quoted c3 sec rows) := by
    unfold http1.field.transfer_parameter
    rw [hi, bind_ok]
    simp only [lift, bind_ok]
    rfl
  rw [key]
  by_cases ht : (scanToken s).1.isEmpty = true
  · have hic : i = c.at := UScalar.eq_of_val_eq (by
      have hn : s.takeWhile isTchar = [] := List.isEmpty_iff.mp ht
      rw [hiv, hn]
      simp)
    rw [if_t hic]
    exact ⟨false, _, rfl, by simp [ht], fun _ _ hn _ => by rw [ht] at hn; cases hn⟩
  have ht' : (scanToken s).1.isEmpty = false := Bool.eq_false_iff.mpr ht
  have hic : i ≠ c.at := by
    intro e
    have hv := congrArg UScalar.val e
    rw [hiv] at hv
    have hn : s.takeWhile isTchar = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [scanToken, hn] at ht
  rw [if_f hic]
  simp only [scanToken] at ht' ⊢
  obtain ⟨c1, hc1, _, _, h1⟩ := ows_spec hr
  rw [hc1, bind_ok]
  change ∃ b c', (do
    let e ← http1.field.Cursor.peek c1 sec
    if (e != UScalar.cast .U16 61#u8) = true then ok (false, c1) else do
      let c2 ← http1.field.Cursor.bump c1 rows
      let (after, c3) ← http1.field.Cursor.ows c2 sec
      if sender && (startsWs (s.dropWhile isTchar) || after) then ok (false, c3)
      else http1.field.Cursor.token_or_quoted c3 sec rows) = ok (b, c') ∧ _
  rw [peek_spec h1, bind_ok]
  have hv := scanParamValue_ows sender (s.dropWhile isTchar)
  cases hd : (s.dropWhile isTchar).dropWhile isWsp with
  | nil =>
    rw [hd] at h1 hv
    rw [if_t (show (code ([] : Bytes).head? != UScalar.cast .U16 61#u8) = true from
      by rw [bne_iff_ne]; exact code_ne_lit none 61#u8 (by simp))]
    refine ⟨false, c1, rfl, by simp [ht', hv], fun v r _ e => ?_⟩
    rw [hv] at e
    cases e
  | cons x q =>
    rw [hd] at h1 hv
    by_cases hx : x = bEq
    · have hb : (code (x :: q).head? != UScalar.cast .U16 61#u8) = false := by
        rw [(code_eq_lit (x :: q).head? 61#u8).mpr (by simp [hx, sb_eq])]
        simp
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c2, hc2, h2⟩ := bump_spec h1
      rw [hc2, bind_ok]
      simp only [List.tail_cons] at h2
      obtain ⟨c3, hc3, _, _, h3⟩ := ows_spec h2
      rw [hc3, bind_ok]
      change ∃ b c', (if sender && (startsWs (s.dropWhile isTchar) || startsWs q)
        then ok (false, c3) else http1.field.Cursor.token_or_quoted c3 sec rows) =
          ok (b, c') ∧ _
      simp only [hx, beq_self_eq_true, ↓reduceIte] at hv
      cases hw : sender && (startsWs (s.dropWhile isTchar) || startsWs q) with
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        obtain ⟨b, c', he, hb', hr'⟩ := token_or_quoted_spec h3
        refine ⟨b, c', he, by simp only [ht', Bool.false_eq_true, ↓reduceIte]; rw [hv]; exact hb',
          fun v r _ e => hr' v r (hv ▸ e)⟩
      | true =>
        simp only [hw, ↓reduceIte] at hv ⊢
        refine ⟨false, c3, rfl, by simp [ht', hv], fun v r _ e => ?_⟩
        rw [hv] at e
        cases e
    · have hb : (code (x :: q).head? != UScalar.cast .U16 61#u8) = true := by
        rw [bne_iff_ne]
        exact code_ne_lit (x :: q).head? 61#u8 (by simp [sb_eq, hx])
      rw [hb]
      simp only [↓reduceIte]
      have hv' : scanParamValue (!sender) (s.dropWhile isTchar) = none := by
        simpa [hx] using hv
      refine ⟨false, c1, rfl, by simp [ht', hv'], fun v r _ e => ?_⟩
      rw [hv'] at e
      cases e

/-- A successful parameter value leaves at most the octets it was given. -/
theorem scanParamValue_rest_le (bws : Bool) (s v rest : Bytes)
    (h : scanParamValue bws s = some (v, rest)) : rest.length ≤ s.length := by
  obtain ⟨w1, w2, raw, hs, _, _, _⟩ := scanParamValue_sound bws s v rest h
  rw [hs]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- When the coding loop stops, it returns its state and cursor unchanged. -/
theorem codings_loop_stop (sec : Slice U8) (rows : Slice http1.lines.Row)
    (m : http1.field.Codings) (c : http1.field.Cursor) (params valid : Bool) :
    http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
      m sec rows c params valid false = ok (m, c, params, valid) := by
  rw [http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop]
  simp

/-- The coding loop reads the reference's run of transfer parameters. Each
round consumes a semicolon, so one more than the remaining octets is enough
fuel. The cursor stays before trailing whitespace when no semicolon follows. -/
theorem codings_loop_spec (sec : Slice U8) (rows : Slice http1.lines.Row)
    (m : http1.field.Codings) :
    ∀ (fuel : Nat) (c : http1.field.Cursor) (s : Bytes) (params : Bool),
      s.length < fuel → Reads sec rows c s →
      ∃ c' p valid,
        http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
          m sec rows c params true true = ok (m, c', p, valid) ∧
        valid = (scanParams (!m.sender) false fuel s).isSome ∧
        ∀ ps e, scanParams (!m.sender) false fuel s = some (ps, e) →
          ∃ rest, e = .rest rest ∧ p = (params || !ps.isEmpty) ∧ Reads sec rows c' rest := by
  intro fuel
  induction fuel with
  | zero => intro c s params hl _; omega
  | succ fuel ih =>
    intro c s params hl h
    obtain ⟨going, c1, hc1, hy, hn⟩ := semicolon_spec h
    have key : http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
        m sec rows c params true true =
        (if going then do
          let (valid, c2) ← http1.field.transfer_parameter sec rows c1 m.sender
          http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
            m sec rows c2 true valid valid
        else http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
          m sec rows c1 params true going) := by
      rw [http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop]
      simp only [↓reduceIte]
      rw [hc1, bind_ok]
      rfl
    rw [key]
    by_cases hs : (s.dropWhile isWsp).head? = some bSemi
    · obtain ⟨r, hd⟩ : ∃ r, s.dropWhile isWsp = bSemi :: r := by
        cases hd : s.dropWhile isWsp with
        | nil => simp [hd] at hs
        | cons x r =>
          have hx : x = bSemi := by simpa [hd] using hs
          exact ⟨r, by rw [hx]⟩
      obtain ⟨rfl, h1⟩ := hy hs
      simp only [↓reduceIte]
      simp only [hd, List.drop_succ_cons, List.drop_zero] at h1
      obtain ⟨valid, c2, hc2, hv, hr⟩ := transfer_parameter_spec h1 m.sender
      have hstep : (do
          let (valid, c2) ← http1.field.transfer_parameter sec rows c1 m.sender
          http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
            m sec rows c2 true valid valid) =
          http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member_loop
            m sec rows c2 true valid valid := by
        rw [hc2, bind_ok]
        rfl
      rw [hstep]
      have hscan : scanParams (!m.sender) false (fuel + 1) s =
          if (scanToken (r.dropWhile isWsp)).1.isEmpty then none
          else match scanParamValue (!m.sender) (scanToken (r.dropWhile isWsp)).2 with
            | none => none
            | some (v, rest) => (scanParams (!m.sender) false fuel rest).map
                (fun p => (((scanToken (r.dropWhile isWsp)).1, v) :: p.1, p.2)) := by
        rw [scanParams, hd]
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
        rfl
      cases ht : (scanToken (r.dropWhile isWsp)).1.isEmpty with
      | true =>
        have hb : valid = false := by simpa only [ht, ↓reduceIte, Option.isSome_none] using hv
        rw [hb, codings_loop_stop]
        refine ⟨c2, true, false, rfl, by simp [hscan, ht], fun ps e he => ?_⟩
        simp [hscan, ht] at he
      | false =>
        cases hp : scanParamValue (!m.sender) (scanToken (r.dropWhile isWsp)).2 with
        | none =>
          have hb : valid = false := by
            simpa only [ht, Bool.false_eq_true, ↓reduceIte, hp, Option.isSome_none] using hv
          rw [hb, codings_loop_stop]
          refine ⟨c2, true, false, rfl, by simp [hscan, ht, hp], fun ps e he => ?_⟩
          simp [hscan, ht, hp] at he
        | some pair =>
          obtain ⟨v, rest⟩ := pair
          have hb : valid = true := by
            simpa only [ht, Bool.false_eq_true, ↓reduceIte, hp, Option.isSome_some] using hv
          have hrest := hr v rest ht hp
          have hlen1 := dropWhile_length_le isWsp s
          have hlen2 := dropWhile_length_le isWsp r
          have hlen3 := dropWhile_length_le isTchar (r.dropWhile isWsp)
          have hlen4 := scanParamValue_rest_le (!m.sender) _ v rest hp
          have hlen : rest.length < fuel := by
            rw [hd, List.length_cons] at hlen1
            change rest.length ≤ ((r.dropWhile isWsp).dropWhile isTchar).length at hlen4
            omega
          obtain ⟨c', p, b, he, hb', hread⟩ := ih c2 rest true hlen hrest
          rw [hb, he]
          refine ⟨c', p, b, rfl, ?_, ?_⟩
          · rw [hscan]
            simp only [ht, Bool.false_eq_true, ↓reduceIte, hp]
            rw [hb']
            cases scanParams (!m.sender) false fuel rest <;> rfl
          · intro ps e he'
            rw [hscan] at he'
            simp only [ht, Bool.false_eq_true, ↓reduceIte, hp] at he'
            cases htail : scanParams (!m.sender) false fuel rest with
            | none => simp [htail] at he'
            | some tail =>
              obtain ⟨ps', e'⟩ := tail
              simp only [htail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
              obtain ⟨rfl, rfl⟩ := he'
              obtain ⟨rest', he', hp', hr'⟩ := hread ps' e' htail
              exact ⟨rest', he', by simpa using hp', hr'⟩
    · obtain ⟨rfl, heq⟩ := hn hs
      subst c1
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [codings_loop_stop]
      have hscan : scanParams (!m.sender) false (fuel + 1) s = some ([], .rest s) :=
        scanParams_stop _ _ fuel s (by
          intro x r he hx
          apply hs
          simp [he, hx])
      refine ⟨c, params, true, rfl, by rw [hscan]; rfl, ?_⟩
      intro ps e he
      rw [hscan] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨s, rfl, by simp, h⟩

/-- `Codings::member` reads one transfer-coding and keeps exactly the coding
counts and parameter flags described by `codingsAbsorb`. -/
theorem codings_member_spec (sec : Slice U8) (rows : Slice http1.lines.Row)
    (m : http1.field.Codings) (c : http1.field.Cursor) (s : Bytes) (h : Reads sec rows c s) :
    ∃ b m' c',
      http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c =
        ok (b, m', c') ∧ b = (scanTransferCoding (!m.sender) s).isSome ∧
      ∀ tc rest, scanTransferCoding (!m.sender) s = some (tc, rest) →
        m' = codingsAbsorb m tc ∧ Reads sec rows c' rest := by
  obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
  by_cases ht : (scanToken s).1.isEmpty = true
  · have hic : i = c.at := UScalar.eq_of_val_eq (by
      have hn : s.takeWhile isTchar = [] := List.isEmpty_iff.mp ht
      rw [hiv, hn]
      simp)
    have hm : http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member
        m sec rows c = ok (false, m, { c with «at» := i }) := by
      unfold http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member
      rw [hi, bind_ok]
      change (if i = c.at then _ else _) = _
      rw [if_t hic]
    refine ⟨false, m, _, hm, by simp [scanTransferCoding, ht], fun tc rest he => ?_⟩
    simp [scanTransferCoding, ht] at he
  have ht' : (scanToken s).1.isEmpty = false := Bool.eq_false_iff.mpr ht
  have hic : i ≠ c.at := by
    intro he
    have hv := congrArg UScalar.val he
    rw [hiv] at hv
    have hn : s.takeWhile isTchar = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [scanToken, hn] at ht
  obtain ⟨nm, hnm, hnmv⟩ := part_spec sec c.at i
  have hname : sb nm = (scanToken s).1 := by
    change sb nm = s.takeWhile isTchar
    rw [sb, hnmv, ← hseg]
  have hchunk : http1.class.same nm (Array.to_slice (Array.make 7#usize
      [99#u8, 104#u8, 117#u8, 110#u8, 107#u8, 101#u8, 100#u8])) =
      ok (isChunked ⟨(scanToken s).1, []⟩) := by
    rw [same_spec]
    have hbytes : sb (Array.to_slice (Array.make 7#usize
        [99#u8, 104#u8, 117#u8, 110#u8, 107#u8, 101#u8, 100#u8])) = str "chunked" := by
      decide +kernel
    have hlower : lowerBytes (str "chunked") = str "chunked" := by decide +kernel
    rw [hbytes, ← ciEq_lower _ _ hlower, hname]
    rfl
  obtain ⟨c2, p, valid, hloop, hvalid, hread⟩ := codings_loop_spec sec rows m
    ((scanToken s).2.length + 1) { c with «at» := i } (scanToken s).2 false (by omega) hr
  let m' : http1.field.Codings :=
    if isChunked ⟨(scanToken s).1, []⟩ then
      { m with
        count := core.num.Usize.wrapping_add m.count 1#usize
        chunked := core.num.Usize.wrapping_add m.chunked 1#usize
        last_chunked := true
        chunked_params := m.chunked_params || p
        compression_params := m.compression_params || (isCompressionCoding ⟨(scanToken s).1, []⟩ && p) }
    else
      { m with
        count := core.num.Usize.wrapping_add m.count 1#usize
        last_chunked := false
        compression_params := m.compression_params || (isCompressionCoding ⟨(scanToken s).1, []⟩ && p) }
  have hm : http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member
      m sec rows c = ok (valid, m', c2) := by
    unfold http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember.member
    rw [hi, bind_ok]
    change (if i = c.at then _ else _) = _
    rw [if_f hic, hnm, bind_ok]
    simp only [lift, bind_ok]
    rw [hchunk, bind_ok, compression_spec, bind_ok, hloop, bind_ok]
    change (if isChunked ⟨(scanToken s).1, []⟩ then _ else _) = _
    rw [hname]
    by_cases hc : isChunked ⟨(scanToken s).1, []⟩ = true
    · simp [m', hc]
    · have hf : isChunked ⟨(scanToken s).1, []⟩ = false := Bool.eq_false_iff.mpr hc
      simp [m', hf]
  refine ⟨valid, m', c2, hm, ?_, ?_⟩
  · unfold scanTransferCoding
    simp only [ht', Bool.false_eq_true, ↓reduceIte]
    cases hs : scanParams (!m.sender) false ((scanToken s).2.length + 1) (scanToken s).2 with
    | none => simpa only [hs, Option.isSome_none] using hvalid
    | some pair =>
      obtain ⟨ps, e⟩ := pair
      obtain ⟨rest, rfl, _, _⟩ := hread ps e hs
      simpa only [hs, Option.isSome_some] using hvalid
  · intro tc rest he
    unfold scanTransferCoding at he
    simp only [ht', Bool.false_eq_true, ↓reduceIte] at he
    cases hs : scanParams (!m.sender) false ((scanToken s).2.length + 1) (scanToken s).2 with
    | none => rw [hs] at he; cases he
    | some pair =>
      obtain ⟨ps, e⟩ := pair
      obtain ⟨rest', rfl, hp, hr'⟩ := hread ps e hs
      rw [hs] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, hr'⟩
      have hp' : p = !ps.isEmpty := by simpa only [Bool.false_or] using hp
      by_cases hc : ciEq (scanToken s).1 (str "chunked") = true
      · simp only [m', codingsAbsorb, hp', isChunked, isCompressionCoding, hc,
          ↓reduceIte, Bool.true_and]
      · have hf : ciEq (scanToken s).1 (str "chunked") = false := Bool.eq_false_iff.mpr hc
        simp only [m', codingsAbsorb, hp', isChunked, isCompressionCoding, hf,
          Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]

/-- The Transfer-Encoding member reads as `scanTransferCoding`, with BWS
accepted precisely for a recipient, and preserves its sender setting. -/
theorem codings_reads (sec : Slice U8) (rows : Slice http1.lines.Row) (sender : Bool) :
    MemberReadsOn (fun m : http1.field.Codings => m.sender = sender)
      http1.field.Codings.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      (scanTransferCoding (!sender)) codingsAbsorb where
  read := by
    intro m c x r hm h _ _
    obtain ⟨b, m', c', he, hb, hr⟩ := codings_member_spec sec rows m c (x :: r) h
    rw [hm] at hb hr
    exact ⟨b, m', c', he, hb, hr⟩
  absorb_inv m _ hm := hm
  shrink := elemScan_shrink (scanTransferCoding_ok _)

#print axioms dropWhile_of_startsWs_false
#print axioms scanTokenOrQuoted_wsp
#print axioms scanParamValue_ows
#print axioms transfer_parameter_spec
#print axioms scanParamValue_rest_le
#print axioms codings_loop_stop
#print axioms codings_loop_spec
#print axioms codings_member_spec
#print axioms codings_reads

end Http1Bridge.Field
