import Http1BridgeHeadResponse
import Http1RfcFieldFold
import Http1RfcHeadVerdict
import Http1DecoderHeadFacts
import Http1Decode

import Http1Decode.DecodeFacts
/-! # A response head delivered: what the decoder holds, in the RFC spec's words

`head::response_head` on the octets and rows the decoder hands it once the
lines scanner found the head's end (with each obs-fold replaced by `unfold`
when the head has one): its outcome is `Ok` exactly when the status-line
reads (`parseStatusLine`), the field lines read with each obs-fold replaced
by one SP (`parseFieldsFold`), the fields frame a body (`framingF`, for the
request method the decoder was given) and a Content-Length is one the
client can count; the head it then holds is the spec's
(`ResponseHeadReads`): version, status, reason-phrase, body kind and
codings, what follows the response (`responseAfter`), the Connection option
"close", an Upgrade naming a protocol, whether a Transfer-Encoding line is
there, and one row per field, in order, with its name and value
(`response_head_reads`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre wordAt)

set_option autoImplicit false

namespace Http1Rfc

/-- The response head `readResponse` reads for the status-line `sl`, the
fields `fs` and the body kind `kind`. -/
def respOf (sl : StatusLine) (fs : List Field) (kind : BodyKind) : Response :=
  ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩

/-- What the decoder holds of a response head it delivered, in the spec's
words, over the octets its spans name: the version, the status code, the
reason-phrase, the body kind and its codings (`framingF`), what follows the
response once its body is over (`responseAfter`, with the octets after it,
or none for a body that runs to the close), the Connection option "close",
an Upgrade naming a protocol, whether the head has a Transfer-Encoding line,
and one row per field, in order, with its name and value. -/
structure ResponseHeadReads (ch : Choices) (bytes : Slice U8) (read : http1.head.ResponseHead)
    (rows : Slice http1.lines.Row) (sl : StatusLine) (fs : List Field) (kind : BodyKind) :
    Prop where
  version : Http1Bridge.Head.specVersion read.version = sl.version
  status : read.status.val = sl.code
  reason : spanOctets bytes read.reason = sl.reason
  body : Http1Bridge.Head.KindAgrees read.kind kind
  codings : read.codings.val = (codingsOf kind).length
  after : ∀ x, read.after = Http1Bridge.Head.afterShape
    (responseAfter ch (respOf sl fs kind) kind (if toClose kind then none else some x))
  connection_close : read.connection_close = true ↔ hasConnectionOption fs (str "close")
  upgrade : read.upgrade = true ↔ ∃ v ps, combinedValue fs (str "Upgrade") = some v ∧
    UpgradeValue v ps ∧ ps ≠ []
  transfer_encoding : read.transfer_encoding = true ↔ countOf fs (str "Transfer-Encoding") > 0
  fields : ∀ k (hk : k < fs.length), ∃ row, rows.val[k]? = some row ∧
    Http1Bridge.Field.seg bytes.val row.start.val row.name_end.val = fs[k].name ∧
    Http1Bridge.Field.seg bytes.val row.value_start.val row.value_end.val = fs[k].value

/-- `afterOf` (what `head.rs` records) is `responseAfter` of the head
`readResponse` reads. -/
theorem afterOf_responseAfter (ch : Choices) (sl : StatusLine) (fs : List Field) (kind : BodyKind)
    (x : Bytes) :
    Http1Bridge.Head.afterShape (Http1Bridge.Head.afterOf ch sl fs kind) =
      Http1Bridge.Head.afterShape
        (responseAfter ch (respOf sl fs kind) kind (if toClose kind then none else some x)) := by
  unfold Http1Bridge.Head.afterOf responseAfter respOf afterMessage faultyFramingB
  cases h1 : (sl.version == http10 && decide (countOf fs (str "Transfer-Encoding") > 0)) <;>
    cases h2 : persistsB ch sl.version fs <;> cases kind <;>
    simp [toClose, Http1Bridge.Head.afterShape]

/-- A reason octet is a field-value octet: HTAB, SP, VCHAR or obs-text. -/
theorem reason_field (x : Http1Spec.Byte) :
    (isFieldVchar x || isWsp x) = isReasonOctet x := by
  revert x
  decide

/-- What a response head `response_head` delivered was read from: the
start-line and the status-line read from it, the field section, and the
facts of the head, as written. -/
theorem response_head_ok (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) {rows' : Slice http1.lines.Row}
    {read' : http1.head.ResponseHead}
    (h : http1.head.response_head bytes lines rows count asked read =
      ok (.Ok (), rows', read')) :
    ∃ first line sec, http1.class.part bytes (UScalar.cast .Usize lines.start.start)
        (UScalar.cast .Usize lines.start.end) = ok first ∧
      http1.start.status_line first lines.start.clean = ok (some line) ∧
      http1.head.field_section bytes rows count = ok (sec, rows') ∧
      read'.version = line.version ∧ read'.status = line.code ∧
      http1.head.span (core.num.Usize.wrapping_add (UScalar.cast .Usize lines.start.start)
        line.reason) (UScalar.cast .Usize lines.start.end) = ok read'.reason ∧
      (∀ ln, http1.head.lines_of sec http1.field.TRANSFER_ENCODING = ok ln →
        read'.transfer_encoding = (ln != 0#usize)) ∧
      (∀ fi o, http1.head.first_of sec http1.field.CONNECTION = ok fi →
        http1.field.connection bytes rows' fi false = ok o → read'.connection_close = o.close) ∧
      (∀ fi b, http1.head.first_of sec http1.field.UPGRADE = ok fi →
        http1.field.upgrade bytes rows' fi = ok b → read'.upgrade = b) := by
  unfold http1.head.response_head at h
  simp only [lift, bind_ok] at h
  rw [bind_ok_iff] at h
  obtain ⟨first, hfirst, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨o, hsl, h⟩ := h
  cases o with
  | none => simp at h
  | some line =>
    simp only at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨sec, rows1⟩, hsec, h⟩ := h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · simp at h
    · simp only [http1.head.span, bind_ok] at h
      obtain ⟨ln, hln⟩ := (⟨_, Http1Bridge.Head.lines_of_spec sec http1.field.TRANSFER_ENCODING⟩ :
        ∃ ln, http1.head.lines_of sec http1.field.TRANSFER_ENCODING = ok ln)
      obtain ⟨ci, hci⟩ := (⟨_, Http1Bridge.Head.first_of_spec sec http1.field.CONNECTION⟩ :
        ∃ ci, http1.head.first_of sec http1.field.CONNECTION = ok ci)
      obtain ⟨ui, hui⟩ := (⟨_, Http1Bridge.Head.first_of_spec sec http1.field.UPGRADE⟩ :
        ∃ ui, http1.head.first_of sec http1.field.UPGRADE = ok ui)
      rw [hln, hci, hui] at h
      simp only [bind_ok] at h
      rw [bind_ok_iff] at h
      obtain ⟨v10, hv10, h⟩ := h
      rw [bind_ok_iff] at h
      obtain ⟨opt, hopt, h⟩ := h
      rw [bind_ok_iff] at h
      obtain ⟨keeps, hkeeps, h⟩ := h
      rw [bind_ok_iff] at h
      obtain ⟨b1, hb1, h⟩ := h
      rw [bind_ok_iff] at h
      obtain ⟨o1, ho1, h⟩ := h
      have hfacts : ∀ (rd : http1.head.ResponseHead), rd.version = line.version →
          rd.status = line.code →
          rd.reason = ⟨core.num.Usize.wrapping_add (UScalar.cast .Usize lines.start.start)
            line.reason, UScalar.cast .Usize lines.start.end⟩ →
          rd.transfer_encoding = (ln != 0#usize) → rd.connection_close = opt.close →
          rd.upgrade = b1 → rows1 = rows' → rd = read' →
          ∃ first line sec, http1.class.part bytes (UScalar.cast .Usize lines.start.start)
              (UScalar.cast .Usize lines.start.end) = ok first ∧
            http1.start.status_line first lines.start.clean = ok (some line) ∧
            http1.head.field_section bytes rows count = ok (sec, rows') ∧
            read'.version = line.version ∧ read'.status = line.code ∧
            http1.head.span (core.num.Usize.wrapping_add (UScalar.cast .Usize lines.start.start)
              line.reason) (UScalar.cast .Usize lines.start.end) = ok read'.reason ∧
            (∀ ln, http1.head.lines_of sec http1.field.TRANSFER_ENCODING = ok ln →
              read'.transfer_encoding = (ln != 0#usize)) ∧
            (∀ fi o, http1.head.first_of sec http1.field.CONNECTION = ok fi →
              http1.field.connection bytes rows' fi false = ok o →
                read'.connection_close = o.close) ∧
            (∀ fi b, http1.head.first_of sec http1.field.UPGRADE = ok fi →
              http1.field.upgrade bytes rows' fi = ok b → read'.upgrade = b) := by
        intro rd h1 h2 h3 h4 h5 h6 h7 h8
        subst h7 h8
        refine ⟨first, line, sec, hfirst, hsl, hsec, h1, h2, by rw [h3]; rfl, ?_, ?_, ?_⟩
        · intro ln' hln'
          rw [hln] at hln'
          simp only [ok.injEq] at hln'
          subst hln'
          exact h4
        · intro fi o' hfi ho'
          rw [hci] at hfi
          simp only [ok.injEq] at hfi
          subst hfi
          rw [hopt] at ho'
          simp only [ok.injEq] at ho'
          subst ho'
          exact h5
        · intro fi b hfi hb
          rw [hui] at hfi
          simp only [ok.injEq] at hfi
          subst hfi
          rw [hb1] at hb
          simp only [ok.injEq] at hb
          subst hb
          exact h6
      cases o1 with
      | some k =>
        simp only at h
        rw [bind_ok_iff] at h
        obtain ⟨a, ha, h⟩ := h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h7, h8⟩ := h
        exact hfacts _ rfl rfl rfl rfl rfl rfl h7 h8
      | none =>
        simp only at h
        rw [bind_ok_iff] at h
        obtain ⟨framed, hfr, h⟩ := h
        split at h
        · simp at h
        · split at h
          · rw [bind_ok_iff] at h
            obtain ⟨a, ha, h⟩ := h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, h7, h8⟩ := h
            exact hfacts _ rfl rfl rfl rfl rfl rfl h7 h8
          · simp at h

/-- `status_line` reads the reason-phrase from octet 13 on: after the
HTTP-version, an SP, the status code and an SP. -/
theorem status_line_reason (line : Slice U8) (clean : Bool) (s : http1.start.StatusLine)
    (h : http1.start.status_line line clean = ok (some s)) : s.reason = 13#usize := by
  unfold http1.start.status_line at h
  split at h
  · rw [bind_ok_iff] at h
    obtain ⟨o, -, h⟩ := h
    cases o with
    | none => simp at h
    | some v =>
      simp only at h
      repeat' (first
        | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
        | (split at h))
      all_goals simp only [ok.injEq, Option.some.injEq, reduceCtorEq] at h
      all_goals (subst h; rfl)
  · simp at h

theorem u64_max_val : (core.num.U64.MAX : U64).val = Http1Bridge.Head.countLimit := by
  simp [core.num.U64.MAX, U64.rMax, Http1Bridge.Head.countLimit]

/-- `response_head` on the octets `bytes` and the rows the decoder hands it:
the start-line row names the start-line `st`, marked clean when its octets
are field-value octets; the first `count` rows name the field lines `fls`
with each obs-fold replaced by one SP (`unfoldLines`), each row marked clean
the same way, and no row links to another yet. For the request method `m`
(`head::asked`), its outcome is `Ok` exactly when the status-line, the
fields and the framing read and the Content-Length is one the client
counts, and the head it holds then reads as the spec's. -/
theorem response_head_reads (ch : Choices) (hC : StrictClient ch)
    (hka : ch.honorKeepAlive = true)
    (bytes : Slice U8) (lines : http1.lines.Scanner) (rows : Slice http1.lines.Row)
    (count : Usize) (m : Slice U8) (asked : http1.head.Asked) (read : http1.head.ResponseHead)
    (st : Bytes) (fls : List Bytes)
    (hask : http1.head.asked m = ok asked)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = st)
    (hclean : lines.start.clean = st.all (fun x => isFieldVchar x || isWsp x))
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : (unfoldLines fls).length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      (unfoldLines fls)[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : ((unfoldLines fls).map List.length).sum + (unfoldLines fls).length ≤ Usize.max) :
    ∃ res rows' read', http1.head.response_head bytes lines rows count asked read =
        ok (res, rows', read') ∧
      (res = .Ok () ↔ ∃ sl fs kind, parseStatusLine st = some sl ∧ parseFieldsFold fls = some fs ∧
        framingF ch ⟨false, Http1Bridge.sb m, sl.code, fs⟩ = .ok kind ∧
        Http1Bridge.Head.overCountB kind = false) ∧
      (res = .Ok () → ∀ sl fs kind, parseStatusLine st = some sl → parseFieldsFold fls = some fs →
        framingF ch ⟨false, Http1Bridge.sb m, sl.code, fs⟩ = .ok kind →
        ResponseHeadReads ch bytes read' rows' sl fs kind ∧ fs.length = count.val ∧
          rows'.val.length = rows.val.length) := by
  have hch := hC.toStrictLines
  have hrecv : ∀ fs, RecvFieldSection ch true false (unfoldLines fls) fs ↔
      parseFieldsFold fls = some fs := fun fs => by
    rw [recvFieldSection_strict_iff ch hch, Fold.strict_unfold_iff]
  have hrows5 : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧
      (unfoldLines fls)[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨row, h1, h2, h3, -, h5, h6⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h5, h6⟩
  -- the start-line
  obtain ⟨first, hfirst, hfv⟩ := Http1Bridge.part_spec bytes
    (UScalar.cast .Usize lines.start.start) (UScalar.cast .Usize lines.start.end)
  rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32] at hfv
  have hfs : specBytes first.val = st := by
    rw [hfv, ← hstart]
    exact Fold.seg_map bytes.val hs1 hs2
  obtain ⟨o, hsl, hov⟩ := Http1Bridge.status_line_spec first lines.start.clean (by
    rw [hclean, hfs]
    congr 1
    funext x
    exact reason_field x)
  rw [hfs] at hov
  -- the field section
  obtain ⟨sec, rows1, hsec, hflags, hrf⟩ := field_section_recv bytes rows count ch hch true
    (unfoldLines fls) hlen hsmall hn hrows5
  have hfields : (!(sec.bad || sec.ws_colon || sec.continuation)) =
      (parseFieldsFold fls).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', hflags, Option.isSome_iff_exists]
    exact exists_congr hrecv
  cases hp : parseStatusLine st with
  | none =>
    have ho : o = none := by cases o <;> simp_all
    subst ho
    refine ⟨.Err none, rows, http1.head.ResponseHead.EMPTY, by
      unfold http1.head.response_head; simp [lift, hfirst, hsl], ?_, ?_⟩
    · simp
    · intro h; cases h
  | some sl =>
    obtain ⟨line, rfl⟩ : ∃ line, o = some line := by cases o <;> simp_all
    rw [hp] at hov
    simp only [Option.map_some, Option.some.injEq] at hov
    cases hq : parseFieldsFold fls with
    | none =>
      have hb : (sec.bad || sec.ws_colon || sec.continuation) = true := by
        revert hfields; rw [hq]
        generalize (sec.bad || sec.ws_colon || sec.continuation) = x
        cases x <;> simp
      refine ⟨.Err none, rows1, http1.head.ResponseHead.EMPTY, by
        unfold http1.head.response_head
        simp only [lift, bind_ok, hfirst, hsl, hsec, Aeneas.Std.uncurry_apply_pair, hb,
          ↓reduceIte], ?_, ?_⟩
      · simp
      · intro h; cases h
    | some fs0 =>
      have hr0 := (hrecv fs0).mpr hq
      have huniq : ∀ fs, parseFieldsFold fls = some fs → fs = fs0 := by
        intro fs h; rw [hq] at h; simp only [Option.some.injEq] at h; exact h.symm
      -- the framing, the Connection options, Transfer-Encoding and Upgrade
      obtain ⟨sec3, rows3, hsec3, hfr⟩ := framing_agrees bytes rows count ch hch hC.repeated
        hC.clte hC.invalidTe true (unfoldLines fls) hlen hsmall hn hrows hfit core.num.U64.MAX false
      rw [hsec] at hsec3
      simp only [ok.injEq, Prod.mk.injEq] at hsec3
      obtain ⟨rfl, rfl⟩ := hsec3
      obtain ⟨sec5, rows5, fc, hsec5, hfc, hcn⟩ := connection_recv bytes rows count ch hch true
        (unfoldLines fls) hlen hsmall hn hrows
      rw [hsec] at hsec5
      simp only [ok.injEq, Prod.mk.injEq] at hsec5
      obtain ⟨rfl, rfl⟩ := hsec5
      obtain ⟨sec6, rows6, fu, hsec6, hfu, hup⟩ := upgrade_recv bytes rows count ch hch true
        (unfoldLines fls) hlen hsmall hn hrows hfit
      rw [hsec] at hsec6
      simp only [ok.injEq, Prod.mk.injEq] at hsec6
      obtain ⟨rfl, rfl⟩ := hsec6
      obtain ⟨sec7, rows7, s, r, hsec7, hsi, hra, hss⟩ := section_spec bytes rows count ch hch true
        (unfoldLines fls) hlen hsmall hn hrows
      rw [hsec] at hsec7
      simp only [ok.injEq, Prod.mk.injEq] at hsec7
      obtain ⟨rfl, rfl⟩ := hsec7
      obtain ⟨hlen0, hl0, -, hna⟩ := hss fs0 hr0
      rw [← hlen0] at hsi hra
      obtain ⟨hcount, -⟩ := section_known bytes rows rows1 s r sec fs0 hsi hra hl0 3
        (str "Transfer-Encoding") (by decide) (by decide) knownRef_te
      obtain ⟨ln, hln, hlnv⟩ := lines_cast sec http1.field.TRANSFER_ENCODING
      rw [TRANSFER_ENCODING_val, hcount] at hlnv
      obtain ⟨cn, hcn1, -, hcc, hck, -⟩ := hcn fs0 hr0
      obtain ⟨b1, hb1, hbu⟩ := hup fs0 hr0
      obtain ⟨res, rows', read', hres, hagree⟩ := Http1Bridge.Head.response_head_whole ch hka
        (fun tc => isChunked tc && tc.params.isEmpty) bytes lines rows count m asked read st fls
        first (some line) sec rows1 hask hfirst hsl (by rw [hp]; rfl)
        (fun line' sl' h1 h2 => by
          simp only [Option.some.injEq] at h1
          subst h1
          rw [hp] at h2
          simp only [Option.some.injEq] at h2
          subst h2
          rw [← hov]
          exact ⟨rfl, rfl⟩)
        hsec hfields
        (fun fs hfs => by
          obtain ⟨framed, h1, h2⟩ := hfr fs ((hrecv fs).mpr hfs)
          rw [u64_max_val] at h2
          exact ⟨framed, h1, h2⟩)
        ⟨fc, cn, hfc, hcn1, fun fs hfs => by
          rw [huniq fs hfs]
          refine ⟨?_, ?_⟩
          · apply Bool.eq_iff_iff.mpr; rw [hcc, hasConnOptB_iff]
          · apply Bool.eq_iff_iff.mpr; rw [hck, hasConnOptB_iff]⟩
        ⟨ln, hln, fun fs hfs => by
          rw [huniq fs hfs]
          apply Bool.eq_iff_iff.mpr
          simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
          constructor
          · intro h0; apply Nat.pos_of_ne_zero; intro hz; apply h0
            exact UScalar.eq_of_val_eq (by rw [hlnv, hz]; rfl)
          · intro h0 hz; rw [hz] at hlnv; simp at hlnv; omega⟩
        ⟨fu, b1, hfu, hb1⟩
      unfold Http1Bridge.Head.ResponseAgrees at hagree
      rw [hp, hq] at hagree
      simp only at hagree
      refine ⟨res, rows', read', hres, ?_, ?_⟩
      · constructor
        · intro hok
          cases hk : framingF ch ⟨false, Http1Bridge.sb m, sl.code, fs0⟩ with
          | error e =>
            rw [hk] at hagree
            obtain ⟨e', he, -⟩ := hagree
            rw [hok] at he; cases he
          | ok kind =>
            rw [hk] at hagree
            refine ⟨sl, fs0, kind, rfl, rfl, hk, ?_⟩
            cases hov : Http1Bridge.Head.overCountB kind with
            | false => rfl
            | true =>
              simp only [hov, ↓reduceIte] at hagree
              rw [hok] at hagree; cases hagree
        · rintro ⟨sl', fs', kind, h1, h2, h3, h4⟩
          simp only [Option.some.injEq] at h1 h2
          subst h1 h2
          rw [h3] at hagree
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hagree
          exact hagree.1
      · intro hok sl' fs' kind h1 h2 h3
        simp only [Option.some.injEq] at h1 h2
        subst h1 h2
        rw [h3] at hagree
        have hover : Http1Bridge.Head.overCountB kind = false := by
          cases hov : Http1Bridge.Head.overCountB kind with
          | false => rfl
          | true =>
            simp only [hov, ↓reduceIte] at hagree
            rw [hok] at hagree; cases hagree
        simp only [hover, Bool.false_eq_true, ↓reduceIte] at hagree
        obtain ⟨-, hkind, hcod, hver, hcode, haft⟩ := hagree
        rw [hok] at hres
        obtain ⟨first', line', sec', hfirst', hsl', hsec', hv', hc', hsp, hte', hconn', hupg'⟩ :=
          response_head_ok bytes lines rows count asked read hres
        rw [hfirst] at hfirst'
        simp only [ok.injEq] at hfirst'
        subst hfirst'
        rw [hsl] at hsl'
        simp only [ok.injEq, Option.some.injEq] at hsl'
        subst hsl'
        rw [hsec] at hsec'
        simp only [ok.injEq, Prod.mk.injEq] at hsec'
        obtain ⟨rfl, rfl⟩ := hsec'
        have hreason := status_line_reason first lines.start.clean line hsl
        simp only [http1.head.span, ok.injEq] at hsp
        have hb : (UScalar.cast .Usize lines.start.start : Usize).val = lines.start.start.val :=
          Http1Bridge.Field.cast_usize_u32 _
        have he : (UScalar.cast .Usize lines.start.end : Usize).val = lines.start.end.val :=
          Http1Bridge.Field.cast_usize_u32 _
        have hbl : bytes.val.length ≤ Usize.max := by
          have := bytes.property; scalar_tac
        have h13 : 13 ≤ st.length := Http1Bridge.parseStatusLine_length hp
        have hstl : st.length = lines.start.end.val - lines.start.start.val := by
          rw [← hstart]; simp; omega
        refine ⟨⟨hver, hcode, ?_, hkind, hcod, fun x => by
          rw [haft]; exact afterOf_responseAfter ch sl fs0 kind x, ?_, ?_, ?_, ?_⟩, hlen0,
          hra.length⟩
        · -- the reason-phrase: what follows the status code and its SP
          rw [← hov, ← hsp]
          unfold spanOctets Http1Bridge.viewStatus
          simp only
          rw [hreason, Http1Bridge.wadd_val _ _ (by rw [hb]; simp; omega), hb, he, hfv]
          simp only [Http1Bridge.range, hs1, hs2, and_self, ↓reduceIte, specBytes, List.map_drop,
            List.drop_drop]
          simp
          rfl
        · rw [hconn' fc cn hfc hcn1]; exact hcc
        · rw [hupg' fu b1 hfu hb1]; exact hbu
        · rw [hte' ln hln]
          simp only [bne_iff_ne, ne_eq]
          constructor
          · intro h0; apply Nat.pos_of_ne_zero; intro hz; apply h0
            exact UScalar.eq_of_val_eq (by rw [hlnv, hz]; rfl)
          · intro h0 hz; rw [hz] at hlnv; simp at hlnv; omega
        · intro k hk
          obtain ⟨row, hrow, hre, -⟩ := hra.read k (by omega)
          refine ⟨row, hrow, ?_, ?_⟩
          · rw [hre]; exact (hna.names k hk).2.2
          · rw [hre]; exact hl0.value k hk

end Http1Rfc

#print axioms Http1Rfc.afterOf_responseAfter
#print axioms Http1Rfc.response_head_ok
#print axioms Http1Rfc.status_line_reason
#print axioms Http1Rfc.response_head_reads
