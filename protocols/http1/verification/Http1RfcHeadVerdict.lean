import Http1RfcFraming
import Http1RfcHeadFields
import Http1BridgeStartLineRef
import Http1BridgeStartWords

/-! # A whole request head: `request_head` in the reference's words

`head::request_head` on a head the lines scanner read to its end gives
`Http1Bridge.Head.headVerdict` of the start-line and field lines
(`request_head_verdict`), with nothing taken on trust: the hypotheses of
`request_head_whole` are discharged here from what the bridges of `start.rs`,
`field.rs` and `head.rs` prove of the octets, for the strict server
(`StrictServer`). What the scanner leaves is the hypothesis: the start-line
row and the field-line rows name the lines, each row's `clean` and `bare_cr`
flags say what its line holds, and no row links to another yet. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre plusOne wordAt isWsColon isCont isBad foldIn)

set_option autoImplicit false

namespace Http1Rfc

/-! ## The shape of a line, in the reference's words -/

theorem lineShape_cont (c b : Bool) (L : Bytes) :
    Http1Bridge.Field.lineShape c b L = .Continuation ↔ startsWs L = true := by
  unfold Http1Bridge.Field.lineShape
  cases hs : startsWs L with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · split
      · simp
      · split
        · split <;> simp
        · split <;> simp

theorem lineShape_ws (c : Bool) (L : Bytes) :
    Http1Bridge.Field.lineShape c (L.contains bCR) L = .WsBeforeColon ↔
      wsColonLine L = true := by
  unfold Http1Bridge.Field.lineShape wsColonLine
  cases hn : (L.takeWhile isTchar).isEmpty with
  | true => cases startsWs L <;> simp
  | false =>
    rw [startsWs_of_name hn]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    cases hd : L.dropWhile isTchar with
    | nil => simp
    | cons x r =>
      simp only
      cases hx : (x == bColon) with
      | true =>
        have hx' : x = bColon := by simpa using hx
        subst hx'
        cases c <;> simp [show isWsp bColon = false by decide]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hc : L.contains bCR <;> simp
        intro hw
        simp [hw]

/-! ## Lists read by index -/

theorem any_range_get {α : Type} (l : List α) (d : α) (f : α → Bool) :
    (List.range l.length).any (fun k => f (l[k]?.getD d)) = l.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hf⟩
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at hf
    exact ⟨_, List.getElem_mem hk, hf⟩
  · rintro ⟨x, hx, hf⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, by rw [List.getElem?_eq_getElem hk, Option.getD_some]; exact hf⟩

theorem adjacent_iff {α : Type} (l : List α) (d : α) (g h : α → Bool) :
    (List.range l.length).any (fun k => decide (k + 1 < l.length) && g (l[k]?.getD d) &&
      h (l[k + 1]?.getD d)) = true ↔
      ∃ pre a c post, l = pre ++ a :: c :: post ∧ g a = true ∧ h c = true := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, ⟨hk, hg⟩, hh⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hg
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at hh
    refine ⟨l.take k, l[k], l[k + 1], l.drop (k + 2), ?_, hg, hh⟩
    conv => lhs; rw [← List.take_append_drop k l]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk]
  · rintro ⟨pre, a, c, post, rfl, hg, hh⟩
    refine ⟨pre.length, by simp, ⟨by simp, ?_⟩, ?_⟩
    · simp [hg]
    · simp [hh]

theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ k, k < n → f k = g k) :
    (List.range n).any f = (List.range n).any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hf⟩
    exact ⟨k, hk, by rw [← h k hk]; exact hf⟩
  · rintro ⟨k, hk, hg⟩
    exact ⟨k, hk, by rw [h k hk]; exact hg⟩

theorem isWsColon_iff (x : http1.field.Shape) : isWsColon x = true ↔ x = .WsBeforeColon := by
  cases x <;> simp [isWsColon]

theorem isCont_iff (x : http1.field.Shape) : isCont x = true ↔ x = .Continuation := by
  cases x <;> simp [isCont]

theorem hasFoldGo_false_iff (ls : List Bytes) :
    hasFoldGo false ls = true ↔
      ∃ pre a c post, ls = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true := by
  rw [HeadFacts.hasFoldGo_iff]
  simp

/-! ## The flags of a field section -/

/-- `field_section` over rows that name the lines `fls`, each row's `bare_cr`
saying whether its line holds a CR: some line has whitespace before its colon
exactly when `wsColonLine` says so of one, and a continuation line follows a
line that is none, with no line holding a CR, exactly when `hasFoldB` says so. -/
theorem section_flags (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.bare_cr = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).contains bCR) :
    ∃ out rows', http1.head.field_section sec rows count = ok (out, rows') ∧
      out.ws_colon = fls.any wsColonLine ∧ (out.fold && !out.bare_cr) = hasFoldB fls := by
  -- each line's shape and row, from `field_line_spec`
  have hex : ∀ k, ∃ p : http1.field.Shape × http1.lines.Row, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok p ∧
      p.1 = Http1Bridge.Field.lineShape (rows.val[k]?.getD http1.lines.Row.EMPTY).clean
        ((fls[k]?.getD []).contains bCR) (fls[k]?.getD []) ∧
      p.2.bare_cr = (fls[k]?.getD []).contains bCR := by
    intro k
    by_cases hk : k < count.val
    · obtain ⟨row, hr, h1, h2, hl, hb⟩ := hrows k hk
      obtain ⟨row', hfl, hnf, hf⟩ := Http1Bridge.Field.field_line_spec sec row h1 h2
      have hL := seg_map sec.val h1 h2
      refine ⟨(_, row'), fun _ => ⟨by rw [hr]; exact hfl, ?_, ?_⟩⟩
      · rw [hr, hl, Option.getD_some, Option.getD_some, hb, ← hL]
      · rw [hl, Option.getD_some, ← hb]
        by_cases hs : Http1Bridge.Field.lineShape row.clean row.bare_cr
            (Http1Bridge.Field.seg sec.val row.start.val row.end.val) = .Field
        · obtain ⟨ne, vs, ve, rfl, -⟩ := hf hs
          rfl
        · rw [hnf hs]
    · exact ⟨(.Bad, http1.lines.Row.EMPTY), fun h => absurd h hk⟩
  obtain ⟨out, rows', hsec, hsi, -⟩ := Http1Bridge.Head.field_section_spec sec rows count
    (fun k => (Classical.choose (hex k)).1) (fun k => (Classical.choose (hex k)).2) hlen hsmall
    (fun k hk => (Classical.choose_spec (hex k) hk).1)
  refine ⟨out, rows', hsec, ?_, ?_⟩
  · rw [hsi.ws_colon, ← any_range_get fls [] wsColonLine, hn]
    apply any_range_congr
    intro k hk
    rw [(Classical.choose_spec (hex k) hk).2.1]
    apply Bool.eq_iff_iff.mpr
    rw [isWsColon_iff, lineShape_ws]
  · rw [hsi.fold, hsi.bare_cr]
    unfold hasFoldB foldIn
    have hb : (List.range count.val).any (fun k => (Classical.choose (hex k)).2.bare_cr) =
        fls.any (fun l => l.contains bCR) := by
      rw [← any_range_get fls [] (fun l => l.contains bCR), hn]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨k, hk, h⟩
        exact ⟨k, hk, by rw [← (Classical.choose_spec (hex k) hk).2.2]; exact h⟩
      · rintro ⟨k, hk, h⟩
        exact ⟨k, hk, by rw [(Classical.choose_spec (hex k) hk).2.2]; exact h⟩
    have hall : fls.all (fun l => !l.contains bCR) = !fls.any (fun l => l.contains bCR) := by
      simp [List.all_eq_not_any_not]
    have hc : ∀ k, k < count.val → isCont (Classical.choose (hex k)).1 = startsWs (fls[k]?.getD []) := by
      intro k hk
      rw [(Classical.choose_spec (hex k) hk).2.1]
      apply Bool.eq_iff_iff.mpr
      rw [isCont_iff, lineShape_cont]
    have hf : (List.range count.val).any (fun k => decide (k + 1 < count.val) &&
        !isCont (Classical.choose (hex k)).1 && isCont (Classical.choose (hex (k + 1))).1) =
        (List.range fls.length).any (fun k => decide (k + 1 < fls.length) &&
          (fun l => !startsWs l) (fls[k]?.getD []) && (fun l => startsWs l) (fls[k + 1]?.getD [])) := by
      rw [hn]
      apply any_range_congr
      intro k _
      by_cases hk : k + 1 < count.val
      · rw [hc k (by omega), hc (k + 1) hk]
      · simp [hk]
    rw [hf, hb, hall]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_comm, Bool.and_eq_true, Bool.and_eq_true,
      adjacent_iff fls [] (fun l => !startsWs l) (fun l => startsWs l), hasFoldGo_false_iff]
    simp only [Bool.not_eq_true']

/-! ## The framing a request head's fields give -/

/-- `framing` on the rows `field_section` leaves, for a request whose field
lines read as `fs`: it agrees with the reference's `framingF` (the part of
`framing_recv` that `request_head_whole` takes). -/
theorem framing_agrees (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (hrep : ch.repeatedCl = .reject)
    (hboth : ch.bothClTe = .reject) (hinv : ch.invalidTeUntilClose = false) (afterStart : Bool)
    (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) (most : U64) (request : Bool) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ framed, http1.head.framing sec rows' out request false most = ok framed ∧
          Http1Bridge.Head.FramedAgrees most.val (fun tc => isChunked tc && tc.params.isEmpty)
            framed fs (framingF ch ⟨request, [], 200, fs⟩) := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨out2, rows2, cl2, hsec2, hcl2, hcl⟩ := content_length_recv sec rows count ch hch hrep
    afterStart fls hlen hsmall hn hrows hfit most
  rw [hsec] at hsec2
  simp only [ok.injEq, Prod.mk.injEq] at hsec2
  obtain ⟨rfl, rfl⟩ := hsec2
  refine ⟨out, rows', hsec, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, he, -⟩ := hfs fs hrecv
  obtain ⟨te, hte, htev⟩ := first_cast out http1.field.TRANSFER_ENCODING
  obtain ⟨clv, hclv1, hclv⟩ := first_cast out http1.field.CONTENT_LENGTH
  rw [hcl2] at hclv1
  simp only [ok.injEq] at hclv1
  subst hclv1
  rw [← hlen'] at hsi hra
  obtain ⟨-, hzte, hjte, -, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 3
    (str "Transfer-Encoding") (by decide) (by decide) knownRef_te
  obtain ⟨-, hzcl, -, -, -⟩ := section_known sec rows rows' s r out fs hsi hra hl 2
    (str "Content-Length") (by decide) (by decide) knownRef_cl
  rw [TRANSFER_ENCODING_val] at htev
  rw [CONTENT_LENGTH_val] at hclv
  have hteP : te ≠ 0#usize ↔ (combinedValue fs (str "Transfer-Encoding")).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, ne_eq, ← hzte, ← htev]
    constructor
    · intro h h0; exact h (UScalar.eq_of_val_eq (by simpa using h0))
    · intro h h0; exact h (by rw [h0]; rfl)
  have hclP : cl2 ≠ 0#usize ↔ countOf fs (str "Content-Length") > 0 := by
    have hc : countOf fs (str "Content-Length") > 0 ↔
        combinedValue fs (str "Content-Length") ≠ none := by
      rw [ne_eq, combined_none, countOf]
      cases valuesOf fs (str "Content-Length") <;> simp
    rw [hc, ne_eq, ne_eq, ← hzcl, ← hclv]
    constructor
    · intro h h0; exact h (UScalar.eq_of_val_eq (by simpa using h0))
    · intro h h0; exact h (by rw [h0]; rfl)
  have hteA : (combinedValue fs (str "Transfer-Encoding")).isSome →
      ∃ found, http1.field.transfer_encoding sec rows' te false = ok found ∧
        Http1Bridge.Head.TeAgrees found fs := by
    intro hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    have hvl := combined_length fs fls _ v he hv
    exact Http1Bridge.Field.transfer_encoding_recipient sec rows' te fs v hv
      (by rw [htev]; exact hjte v hv) (by omega)
  have hclA : combinedValue fs (str "Transfer-Encoding") = none →
      ∃ r, http1.field.content_length sec rows' cl2 most = ok r ∧
        Http1Bridge.Head.ClAgrees ch most.val r fs := by
    intro _
    obtain ⟨res, hres, hm⟩ := hcl fs hrecv
    refine ⟨res, hres, ?_⟩
    cases res with
    | Absent => exact ((contentLengthF_iff ch fs _).mp hm).symm
    | Value n => exact ⟨((contentLengthF_iff ch fs _).mp hm.1).symm, hm.2⟩
    | Exceeds =>
      obtain ⟨n, h1, h2⟩ := hm
      exact ⟨n, ((contentLengthF_iff ch fs _).mp h1).symm, h2⟩
    | Repeated => exact ((contentLengthF_iff ch fs _).mp hm).symm
    | Invalid => exact ((contentLengthF_iff ch fs _).mp hm).symm
  obtain ⟨framed, hfr, hfa⟩ := Http1Bridge.Head.framing_spec ch hboth hinv
    (fun tc => isChunked tc && tc.params.isEmpty) (fun _ => rfl) sec rows' out request false most fs
    te cl2 hte hcl2 hteP hclP hteA hclA
  exact ⟨framed, hfr, hfa⟩

/-! ## `request_head` on a whole head -/

/-- `request_head` on a head the scanner read to its end gives the reference's
`headVerdict` of its start-line `start` and field lines `fls` (in the order
`head.rs` checks them), for a strict server. The hypotheses are what the
scanner leaves: the start-line row and the field-line rows name the lines of
`bytes`, each row's flags say what its line holds, and no row links to
another yet. `tooLarge` is whether the field section is over the header
limit (`Extent::WholeOver`). -/
theorem request_head_verdict (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (tooLarge : Bool)
    (start : Bytes) (fls : List Bytes)
    (hext : extent = if tooLarge then .WholeOver else .Whole)
    (hstarted : lines.started = true)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = start)
    (hbare : lines.start.bare_cr = start.contains bCR)
    (hlen : lines.count.val ≤ rows.val.length) (hsmall : lines.count.val < 2 ^ 32)
    (hn : fls.length = lines.count.val)
    (hrows : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) ∧
      row.bare_cr = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).contains bCR)
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max)
    (hmc : config.max_content.val = ch.maxContent) :
    ∃ v rows' read', http1.head.request_head bytes lines rows config extent read =
        ok (v, rows', read') ∧
      Http1Bridge.Head.VerdictAgrees v (Http1Bridge.Head.headVerdict ch
        config.limits.max_target.val config.limits.max_method.val
        (fun tc => isChunked tc && tc.params.isEmpty) tooLarge start fls) := by
  have hrows6 : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨row, h1, h2, h3, h4, h5, h6, -⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h4, h5, h6⟩
  have hrows5 : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨row, h1, h2, h3, -, h5, h6, -⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h5, h6⟩
  have hrowsB : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.bare_cr = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).contains bCR := by
    intro k hk
    obtain ⟨row, h1, h2, h3, -, h5, -, h7⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h5, h7⟩
  -- the start-line
  obtain ⟨first, hfirst, hfv⟩ := Http1Bridge.part_spec bytes
    (UScalar.cast .Usize lines.start.start) (UScalar.cast .Usize lines.start.end)
  rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32] at hfv
  have hfs : specBytes first.val = start := by
    rw [hfv, ← hstart]
    exact seg_map bytes.val hs1 hs2
  obtain ⟨line, hline, hvalid⟩ := Http1Bridge.request_line_valid first (!lines.start.bare_cr)
  rw [hfs] at hvalid
  have hagree : ∀ rl, parseRequestLine start = some rl → Http1Bridge.Head.LineAgrees line rl := by
    intro rl hp
    rw [← hfs] at hp
    obtain ⟨r, hr, -, ha⟩ := Http1Bridge.request_line_agrees first (!lines.start.bare_cr) rl hp
    rw [hline] at hr
    simp only [ok.injEq] at hr
    subst hr
    exact ha
  have hcr : (!lines.start.bare_cr) = true ↔ bCR ∉ specBytes first.val := by
    rw [hfs, hbare]
    simp
  have hlong := Http1Bridge.request_line_long first (!lines.start.bare_cr) hcr
    config.limits.max_target.val line hline
  rw [hfs] at hlong
  have hnamed : (lines.start.end != lines.start.start) = !start.isEmpty := by
    have hl : start.length = lines.start.end.val - lines.start.start.val := by
      rw [← hstart]; simp; omega
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · intro hne h0
      rw [h0] at hl
      exact hne (UScalar.eq_of_val_eq (by simp at hl; omega))
    · intro hne h0
      rw [h0] at hl
      exact hne (List.eq_nil_of_length_eq_zero (by rw [hl]; omega))
  -- the field section
  obtain ⟨sec1, rows1, hsec1, hws, hfold⟩ := section_flags bytes rows lines.count fls hlen hsmall hn
    hrowsB
  obtain ⟨sec2, rows2, hsec2, hflags, -⟩ := field_section_recv bytes rows lines.count ch
    hS.toStrictLines true fls hlen hsmall hn hrows5
  rw [hsec1] at hsec2
  simp only [ok.injEq, Prod.mk.injEq] at hsec2
  obtain ⟨rfl, rfl⟩ := hsec2
  have hfields : (!(sec1.bad || sec1.ws_colon || sec1.continuation)) =
      (parseFieldsStrict fls).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', hflags, Option.isSome_iff_exists]
    exact exists_congr fun fs => recvFieldSection_strict_iff ch hS.toStrictLines true fls fs
  have hrecv : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      RecvFieldSection ch true false fls fs := by
    intro rl fs hd
    exact (recvFieldSection_strict_iff ch hS.toStrictLines true fls fs).mpr
      ((decodeHead_some start fls rl fs).mp hd).2
  obtain ⟨sec3, rows3, hsec3, hfr⟩ := framing_agrees bytes rows lines.count ch hS.toStrictLines
    hS.repeated hS.clte hinv true fls hlen hsmall hn hrows6 hfit config.max_content true
  rw [hsec1] at hsec3
  simp only [ok.injEq, Prod.mk.injEq] at hsec3
  obtain ⟨rfl, rfl⟩ := hsec3
  obtain ⟨sec4, rows4, hsec4, hho⟩ := host_ok_recv bytes rows lines.count ch hS.toStrictLines true
    fls hlen hsmall hn hrows6 line.version
  rw [hsec1] at hsec4
  simp only [ok.injEq, Prod.mk.injEq] at hsec4
  obtain ⟨rfl, rfl⟩ := hsec4
  obtain ⟨sec5, rows5, fc, hsec5, hfc, hcn⟩ := connection_recv bytes rows lines.count ch
    hS.toStrictLines true fls hlen hsmall hn hrows6
  rw [hsec1] at hsec5
  simp only [ok.injEq, Prod.mk.injEq] at hsec5
  obtain ⟨rfl, rfl⟩ := hsec5
  obtain ⟨sec6, rows6, fu, hsec6, hfu, hup⟩ := upgrade_recv bytes rows lines.count ch
    hS.toStrictLines true fls hlen hsmall hn hrows6 hfit
  rw [hsec1] at hsec6
  simp only [ok.injEq, Prod.mk.injEq] at hsec6
  obtain ⟨rfl, rfl⟩ := hsec6
  obtain ⟨sec7, rows7, fe, hsec7, hfe, hex⟩ := expect_recv bytes rows lines.count ch
    hS.toStrictLines true fls hlen hsmall hn hrows6
  rw [hsec1] at hsec7
  simp only [ok.injEq, Prod.mk.injEq] at hsec7
  obtain ⟨rfl, rfl⟩ := hsec7
  refine Http1Bridge.Head.request_head_whole bytes lines rows config extent read ch
    config.limits.max_target.val config.limits.max_method.val
    (fun tc => isChunked tc && tc.params.isEmpty) tooLarge start fls first line sec1 rows1
    hext hstarted hnamed hfirst hline hvalid hagree hlong hsec1 hws hfold hfields ?_ ?_ ?_ ?_ ?_ rfl
  · intro rl fs hd
    obtain ⟨framed, h1, h2⟩ := hfr fs (hrecv rl fs hd)
    rw [hmc] at h2
    exact ⟨framed, h1, h2⟩
  · intro rl fs hd
    obtain ⟨b, hb, hiff⟩ := hho fs (hrecv rl fs hd)
    have hv := (hagree rl ((decodeHead_some start fls rl fs).mp hd).1).version
    rw [hb]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [hiff, hostOkB_iff, ← hv]
    rfl
  · intro rl fs hd i hi
    rw [hfc] at hi
    simp only [ok.injEq] at hi
    subst hi
    obtain ⟨cn, hcn1, -⟩ := hcn fs (hrecv rl fs hd)
    exact ⟨cn, hcn1⟩
  · intro rl fs hd i hi
    rw [hfu] at hi
    simp only [ok.injEq] at hi
    subst hi
    obtain ⟨b, hb1, -⟩ := hup fs (hrecv rl fs hd)
    exact ⟨b, hb1⟩
  · intro rl fs hd i hi
    rw [hfe] at hi
    simp only [ok.injEq] at hi
    subst hi
    obtain ⟨e, he1, -⟩ := hex fs (hrecv rl fs hd)
    exact ⟨e, he1⟩

/-! ## `headVerdict` of a complete head, in the spec's words -/

theorem split_unique {ch : Choices} (hS : StrictServer ch) {S start : Bytes} {fls : List Bytes}
    {rest : Bytes} (hsplit : HeadSplitAny ch true S start fls rest) {st : Bytes}
    {fl : List Bytes} {r : Bytes} (h : HeadSplitAny ch true S st fl r) :
    st = start ∧ fl = fls ∧ r = rest := by
  have h1 := (headOf_complete_iff ch hS.lf true S start fls rest).mpr hsplit
  have h2 := (headOf_complete_iff ch hS.lf true S st fl r).mpr h
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

/-- The request-target of the complete head is too long (RFC 9112 3), in the
spec's words: the start-line reads as request words with a longer target. -/
theorem targetLong_iff {ch : Choices} (hS : StrictServer ch) (maxT : Nat) {S start : Bytes}
    {fls : List Bytes} {rest : Bytes} (hsplit : HeadSplitAny ch true S start fls rest) :
    targetLongB maxT start = true ↔
      ∃ st fl r m t v, HeadSplit ch true S st fl r ∧ RecvRequestWords ch st m t v ∧
        t.length > maxT := by
  rw [targetLongB_iff]
  constructor
  · rintro ⟨m, t, v, hw, ht⟩
    exact ⟨start, fls, rest, m, t, v, ⟨hsplit, ServerFacts.words_ne_nil hw⟩, (recvWords_iff ch hS _ _ _ _).mpr hw,
      ht⟩
  · rintro ⟨st, fl, r, m, t, v, ⟨hsp, -⟩, hw, ht⟩
    obtain ⟨rfl, -, -⟩ := split_unique hS hsplit hsp
    exact ⟨m, t, v, (recvWords_iff ch hS _ _ _ _).mp hw, ht⟩

theorem badRequestLineIn_iff {ch : Choices} (hS : StrictServer ch) {S start : Bytes}
    {fls : List Bytes} {rest : Bytes} (hsplit : HeadSplitAny ch true S start fls rest) :
    badRequestLineIn ch S ↔ parseRequestLine start = none := by
  unfold badRequestLineIn
  constructor
  · rintro ⟨st, fl, r, hsp, hno⟩
    obtain ⟨rfl, -, -⟩ := split_unique hS hsplit hsp
    cases hp : parseRequestLine st with
    | none => rfl
    | some rl => exact absurd ⟨rl, (recvRequestLine_iff ch hS.cr hS.lenient _ _).mpr hp⟩ hno
  · intro hp
    refine ⟨start, fls, rest, hsplit, ?_⟩
    rintro ⟨rl, hrl⟩
    rw [(recvRequestLine_iff ch hS.cr hS.lenient _ _).mp hrl] at hp
    cases hp


end Http1Rfc

#print axioms Http1Rfc.request_head_verdict
#print axioms Http1Rfc.section_flags
#print axioms Http1Rfc.framing_agrees
#print axioms Http1Rfc.targetLong_iff
#print axioms Http1Rfc.badRequestLineIn_iff
