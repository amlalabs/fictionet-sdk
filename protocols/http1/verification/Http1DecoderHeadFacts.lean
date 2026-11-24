import Http1DecoderHeadRead
import Http1RfcClose
import Http1BridgeLinesStep

/-! # What the decoder holds of a request head it delivered

The readings of `head::request_facts` and `head::request_words` that the
engine reads off `Decoder::request_head`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc

/-- `request_facts` leaves the request-line's words, the body kind and the
codings as they were, and writes what the Connection, Upgrade and Expect
readers give at the section's first line of each. -/
theorem request_facts_fields (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (sec : http1.head.Section) (line : http1.start.RequestLine) (base : Usize)
    (read read' : http1.head.RequestHead)
    (h : http1.head.request_facts bytes rows sec line base read = ok read') :
    read'.method = read.method ∧ read'.target = read.target ∧ read'.form = read.form ∧
      read'.version = read.version ∧ read'.kind = read.kind ∧ read'.codings = read.codings ∧
      (∀ fi cn, http1.head.first_of sec http1.field.CONNECTION = ok fi →
        http1.field.connection bytes rows fi false = ok cn →
          read'.connection_close = cn.close ∧ read'.connection_upgrade = cn.upgrade) ∧
      (∀ fi b, http1.head.first_of sec http1.field.UPGRADE = ok fi →
        http1.field.upgrade bytes rows fi = ok b → read'.upgrade = b) ∧
      (∀ fi ex, http1.head.first_of sec http1.field.EXPECT = ok fi →
        http1.field.expect bytes rows fi false = ok ex → read'.expect_continue = ex.continue_100) ∧
      (line.target.form = .Absolute → read'.host_info = some
        ⟨core.num.Usize.wrapping_add base line.target.host_start,
          core.num.Usize.wrapping_add base line.target.info_end⟩) ∧
      (line.target.form ≠ .Absolute → ∀ fi o, http1.head.first_of sec http1.field.HOST = ok fi →
        http1.head.host_field rows fi = ok o → read'.host_info = o) := by
  unfold http1.head.request_facts at h
  repeat' (first
    | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h))
  all_goals
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro fi x hfi hx; simp_all)
      | (intro hf; simp_all [http1.head.span, lift])

/-- The version, the body kind, the codings and the connection facts of a
request head `request_head` delivered, in the spec's words: for a complete
head that decodes as `rl` and `fs` and frames as `kind`, the version is the
request-line's, the kind is `framingF`'s with its codings, `close` is
`closeRequired`, `connection_close` the option "close", `connection_upgrade`
the option "upgrade", `upgrade` the Upgrade
field naming a protocol, `expect_continue` the expectation 100-continue. The
hypotheses are those of `request_head_verdict`. -/
theorem request_head_facts (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (start : Bytes) (fls : List Bytes)
    (hstarted : lines.started = true)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = start)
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
    (rl : RequestLine) (fs : List Field) (kind : BodyKind)
    (hd : decodeHead start fls = some (rl, fs))
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hlen' : ∀ n, kind = .length n → n ≤ config.max_content.val)
    {rows' : Slice http1.lines.Row} {read' : http1.head.RequestHead}
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    Http1Bridge.Head.specVersion read'.version = rl.version ∧
      Http1Bridge.Head.KindAgrees read'.kind kind ∧
      read'.codings.val = (codingsOf kind).length ∧
      (read'.close = true ↔ closeRequired ch rl.version fs) ∧
      (read'.connection_close = true ↔ hasConnectionOption fs (str "close")) ∧
      (read'.connection_upgrade = true ↔ hasConnectionOption fs (str "upgrade")) ∧
      (read'.upgrade = true ↔ ∃ v ps, combinedValue fs (str "Upgrade") = some v ∧
        UpgradeValue v ps ∧ ps ≠ []) ∧
      (read'.expect_continue = true ↔ hasExpect100 fs) := by
  have hrows6 : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨row, h1, h2, h3, h4, h5, h6, -⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨first, line, read1, sec, framed, kind', hfirst, hline, hread1, hsec, hfr, hk, hrf⟩ :=
    request_head_head bytes lines rows config extent read rows' read' h
  -- the start-line
  obtain ⟨first', hfirst', hfv⟩ := Http1Bridge.part_spec bytes
    (UScalar.cast .Usize lines.start.start) (UScalar.cast .Usize lines.start.end)
  rw [hfirst] at hfirst'
  simp only [Result.ok.injEq] at hfirst'
  subst hfirst'
  rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32] at hfv
  have hfs : Http1ChunkLine.specBytes first.val = start := by
    rw [hfv, ← hstart]
    exact seg_map bytes.val hs1 hs2
  have hdd := (decodeHead_some start fls rl fs).mp hd
  obtain ⟨r, hr, -, hla⟩ := Http1Bridge.request_line_agrees first (!lines.start.bare_cr) rl
    (by rw [hfs]; exact hdd.1)
  have hnb : (decide ¬ lines.start.bare_cr = true) = !lines.start.bare_cr := by
    cases lines.start.bare_cr <;> rfl
  rw [hnb, hr] at hline
  simp only [Result.ok.injEq] at hline
  subst hline
  -- the words, then the facts
  obtain ⟨read1', hr1, hv1, -, -, -⟩ := Http1Bridge.Head.request_words_spec
    http1.head.RequestHead.EMPTY r (UScalar.cast .Usize lines.start.start)
  simp only [hstarted, ↓reduceIte, hr1, Result.ok.injEq] at hread1
  subst hread1
  obtain ⟨-, -, -, hv, hkd, hcod, hconnF, hupgF, hexpF, -⟩ := request_facts_fields _ _ _ _ _ _ _ hrf
  have hrecv : RecvFieldSection ch true false fls fs :=
    (recvFieldSection_strict_iff ch hS.toStrictLines true fls fs).mpr hdd.2
  -- the framing
  obtain ⟨sec3, rows3, hsec3, hfrA⟩ := framing_agrees bytes rows lines.count ch hS.toStrictLines
    hS.repeated hS.clte hinv true fls hlen hsmall hn hrows6 hfit config.max_content true
  rw [hsec] at hsec3
  simp only [Result.ok.injEq, Prod.mk.injEq] at hsec3
  obtain ⟨rfl, rfl⟩ := hsec3
  obtain ⟨framed', hfr', hFA⟩ := hfrA fs hrecv
  rw [hfr] at hfr'
  simp only [Result.ok.injEq] at hfr'
  subst hfr'
  rw [Http1Bridge.Head.framingF_request ch [] 200 fs, ← Http1Bridge.Head.framingF_request ch [] 0 fs,
    hf] at hFA
  have hex : framed.exceeds = false := by
    rw [hFA.exceeds]
    cases kind with
    | length n =>
      simp only [Http1Bridge.Head.lengthOver, decide_eq_false_iff_not, Nat.not_lt]
      exact hlen' n rfl
    | _ => rfl
  have hkind := hFA.kind
  rw [hex, hk] at hkind
  refine ⟨by rw [hv, hv1]; exact hla.version, by rw [hkd]; exact hkind, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcod]; exact hFA.codings kind rfl
  · obtain ⟨sec4, rows4, hsec4, hclose⟩ := close_required_recv bytes rows lines.count ch
      hS.toStrictLines hka true fls hlen hsmall hn hrows6 hfit r (UScalar.cast .Usize lines.start.start)
      { read1' with kind := kind', codings := framed.codings }
    rw [hsec] at hsec4
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec4
    obtain ⟨rfl, rfl⟩ := hsec4
    obtain ⟨read'', hrf'', hiff⟩ := hclose fs hrecv
    rw [hrf] at hrf''
    simp only [Result.ok.injEq] at hrf''
    subst hrf''
    rw [hiff]
    have : (⟨r.version.major.val, r.version.minor.val⟩ : Version) = rl.version := hla.version
    rw [this]
  · obtain ⟨sec5, rows5, fi, hsec5, hfi, hcn⟩ := connection_recv bytes rows lines.count ch
      hS.toStrictLines true fls hlen hsmall hn hrows6
    rw [hsec] at hsec5
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec5
    obtain ⟨rfl, rfl⟩ := hsec5
    obtain ⟨cn, hcn1, -, hclose, -⟩ := hcn fs hrecv
    rw [(hconnF fi cn hfi hcn1).1]
    exact hclose
  · obtain ⟨sec5, rows5, fi, hsec5, hfi, hcn⟩ := connection_recv bytes rows lines.count ch
      hS.toStrictLines true fls hlen hsmall hn hrows6
    rw [hsec] at hsec5
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec5
    obtain ⟨rfl, rfl⟩ := hsec5
    obtain ⟨cn, hcn1, -, -, -, hupg⟩ := hcn fs hrecv
    rw [(hconnF fi cn hfi hcn1).2]
    exact hupg
  · obtain ⟨sec6, rows6, fi, hsec6, hfi, hup⟩ := upgrade_recv bytes rows lines.count ch
      hS.toStrictLines true fls hlen hsmall hn hrows6 hfit
    rw [hsec] at hsec6
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec6
    obtain ⟨rfl, rfl⟩ := hsec6
    obtain ⟨b, hb1, hb⟩ := hup fs hrecv
    rw [hupgF fi b hfi hb1]
    exact hb
  · obtain ⟨sec7, rows7, fi, hsec7, hfi, hex7⟩ := expect_recv bytes rows lines.count ch
      hS.toStrictLines true fls hlen hsmall hn hrows6
    rw [hsec] at hsec7
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec7
    obtain ⟨rfl, rfl⟩ := hsec7
    obtain ⟨ex, hex1, -, hc100, -⟩ := hex7 fs hrecv
    rw [hexpF fi ex hfi hex1]
    exact hc100

/-- The form of a request-target (RFC 9112 3.2), as `start::Form` names it. -/
def formOf : Target → http1.start.Form
  | .origin _ _ => .Origin
  | .absolute _ => .Absolute
  | .authority _ _ => .Authority
  | .asterisk => .Asterisk

/-- Where `start::request_line` puts the words of a request-line that reads:
the method from the start, the request-target after it and an SP. -/
theorem request_line_positions (line : Slice U8) (noCr : Bool) (rl : RequestLine)
    (hp : parseRequestLine (Http1ChunkLine.specBytes line.val) = some rl)
    {r : http1.start.RequestLine} (hr : http1.start.request_line line noCr = ok r) :
    r.words = true ∧ r.method_end.val = rl.method.length ∧
      r.target_start.val = rl.method.length + 1 ∧
      r.target_end.val = rl.method.length + 1 + rl.target.render.length ∧
      r.target.form = formOf rl.target := by
  obtain ⟨r', hr', he⟩ := Http1Bridge.request_line_spec line noCr
  rw [hr] at hr'
  simp only [Result.ok.injEq] at hr'
  subst hr'
  obtain ⟨T, hT, hagree, hm⟩ := Http1Bridge.requestLineM_of_parse hp noCr
  rw [hm] at he
  simp only [Http1Bridge.ofRequestLine, Http1Bridge.RLM.mk.injEq] at he
  obtain ⟨hw, -, hme, hts, hte, -, htg⟩ := he
  obtain ⟨t, hwd, hpt⟩ := Http1Bridge.words_of_parse hp
  have hrender : rl.target.render = t := ((parseTarget_iff _ _ _).mp hpt).2.2
  obtain ⟨T', hT', hstop, -⟩ := Http1Bridge.target_word_complete Http1Bridge.ipLitAgrees _ _ _ hpt
  obtain ⟨-, -, -, -, -, hs⟩ := (parseRequestWords_iff _ _ _ _).mp hwd
  have hdrop : (Http1ChunkLine.specBytes line.val).drop (rl.method.length + 1) =
      t ++ bSP :: rl.version.render := by rw [hs]; simp
  rw [hdrop, Http1Bridge.requestTargetM_stop _ _ _ Http1Bridge.stop_sp, hT'] at hT
  simp only [Option.some.injEq] at hT
  subst hT
  refine ⟨hw, hme, hts, by rw [hte, hstop, hrender], ?_⟩
  have hf : (Http1Bridge.ofTarget r.target).form = r.target.form := rfl
  rw [← hf, htg]
  simp only [Http1Bridge.TgtM.shift]
  cases htgt : rl.target <;> rw [htgt] at hagree <;> simp only [Http1Bridge.TgtAgrees] at hagree <;>
    simp [formOf, hagree]

/-- The octets of `bytes` a span names. -/
def spanOctets (bytes : Slice U8) (sp : fictionet_codec.parse.Span) : Bytes :=
  ((bytes.val.take sp.end.val).drop sp.start.val).map (fun b : U8 => UInt8.ofNat b.val)

/-- The request-line a delivered head was read from, in the octets
`request_head` was given: the method span holds the method, the target span
the request-target as received, and the form is the target's. -/
theorem request_head_words (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (start : Bytes)
    (hstarted : lines.started = true)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = start)
    (rl : RequestLine) (hp : parseRequestLine start = some rl)
    {rows' : Slice http1.lines.Row} {read' : http1.head.RequestHead}
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    spanOctets bytes read'.method = rl.method ∧
      spanOctets bytes read'.target = rl.target.render ∧
      read'.form = formOf rl.target ∧
      (read'.method.start.val ≤ read'.method.end.val ∧
        read'.method.end.val ≤ bytes.val.length) := by
  obtain ⟨first, line, read1, sec, framed, kind', hfirst, hline, hread1, -, -, -, hrf⟩ :=
    request_head_head bytes lines rows config extent read rows' read' h
  obtain ⟨first', hfirst', hfv⟩ := Http1Bridge.part_spec bytes
    (UScalar.cast .Usize lines.start.start) (UScalar.cast .Usize lines.start.end)
  rw [hfirst] at hfirst'
  simp only [Result.ok.injEq] at hfirst'
  subst hfirst'
  rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32] at hfv
  have hfs : Http1ChunkLine.specBytes first.val = start := by
    rw [hfv, ← hstart]
    exact seg_map bytes.val hs1 hs2
  obtain ⟨hw, hme, hts, hte, hform⟩ := request_line_positions first _ rl (by rw [hfs]; exact hp) hline
  obtain ⟨hm, ht, hfo, -, -, -, -, -, -, -⟩ := request_facts_fields _ _ _ _ _ _ _ hrf
  simp only [hstarted, ↓reduceIte] at hread1
  unfold http1.head.request_words at hread1
  simp only [hw, ↓reduceIte, http1.head.span, lift, Std.bind_ok, Result.ok.injEq] at hread1
  subst hread1
  -- the start-line is the method, SP, the target, SP and the version
  have hrend : start = rl.method ++ [bSP] ++ rl.target.render ++ [bSP] ++ rl.version.render :=
    ((parseRequestLine_iff _ _).mp hp).2.symm
  have hslen : start.length = lines.start.end.val - lines.start.start.val := by
    rw [← hstart]; simp; omega
  have hlen : rl.method.length + 1 + rl.target.render.length ≤
      lines.start.end.val - lines.start.start.val := by
    rw [← hslen, hrend]; simp; omega
  have hbase : (UScalar.cast .Usize lines.start.start : Usize).val = lines.start.start.val :=
    Http1Bridge.Field.cast_usize_u32 _
  have hmax : lines.start.end.val ≤ Usize.max := by
    have : bytes.val.length ≤ Usize.max := by scalar_tac
    omega
  have hseg : ∀ a b, a ≤ b → b ≤ lines.start.end.val - lines.start.start.val →
      ((bytes.val.take (lines.start.start.val + b)).drop (lines.start.start.val + a)).map
        (fun x : U8 => UInt8.ofNat x.val) = (start.take b).drop a := by
    intro a b hab hb
    rw [← hstart, ← List.map_take, ← List.map_drop]
    congr 1
    simp only [List.drop_take, List.take_take, List.drop_drop]
    rw [show min b (lines.start.end.val - lines.start.start.val) = b by omega]
    congr 1
    omega
  have hsp : ∀ a : Usize, a.val ≤ lines.start.end.val - lines.start.start.val →
      (core.num.Usize.wrapping_add (UScalar.cast .Usize lines.start.start) a).val =
        lines.start.start.val + a.val := by
    intro a ha
    rw [Http1Bridge.wadd_val _ _ (by rw [hbase]; omega), hbase]
  have hm0 := hseg 0 rl.method.length (Nat.zero_le _) (by omega)
  rw [Nat.add_zero, List.drop_zero, hrend] at hm0
  have ht0 := hseg (rl.method.length + 1) (rl.method.length + 1 + rl.target.render.length)
    (by omega) hlen
  rw [hrend] at ht0
  refine ⟨?_, ?_, by rw [hfo, hform], ?_⟩
  · unfold spanOctets
    rw [hm]
    simp only
    rw [hsp _ (by rw [hme]; omega), hbase, hme, hm0]
    simp
  · unfold spanOctets
    rw [ht]
    simp only
    rw [hsp _ (by rw [hts]; omega), hsp _ (by rw [hte]; omega), hts, hte, ht0]
    rw [show rl.method ++ [bSP] ++ rl.target.render ++ [bSP] ++ rl.version.render =
      (rl.method ++ [bSP] ++ rl.target.render) ++ ([bSP] ++ rl.version.render) by simp,
      List.take_left' (by simp; omega), List.drop_left' (by simp)]
  · rw [hm]
    simp only
    rw [hsp _ (by rw [hme]; omega), hbase, hme]
    omega


/-- The field rows a delivered head leaves: one per field line, in order, its
name and value where the line has them (`Decoder::field`). -/
theorem request_head_rows (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (hS : StrictServer ch) (fls : List Bytes)
    (hlen : lines.count.val ≤ rows.val.length) (hsmall : lines.count.val < 2 ^ 32)
    (hn : fls.length = lines.count.val)
    (hrows : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (fs : List Field) (hfs : parseFieldsStrict fls = some fs)
    {rows' : Slice http1.lines.Row} {read' : http1.head.RequestHead}
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    rows'.val.length = rows.val.length ∧ fs.length = lines.count.val ∧
      ∀ k (hk : k < fs.length), ∃ row, rows'.val[k]? = some row ∧
        Http1Bridge.Field.seg bytes.val row.start.val row.name_end.val = fs[k].name ∧
        Http1Bridge.Field.seg bytes.val row.value_start.val row.value_end.val = fs[k].value := by
  obtain ⟨-, -, -, sec, -, -, -, -, -, hsec, -, -, -⟩ :=
    request_head_head bytes lines rows config extent read rows' read' h
  obtain ⟨out, rows1, s, r, hsec1, -, hra, hfsr⟩ :=
    section_spec bytes rows lines.count ch hS.toStrictLines true fls hlen hsmall hn hrows
  rw [hsec] at hsec1
  simp only [Result.ok.injEq, Prod.mk.injEq] at hsec1
  obtain ⟨rfl, rfl⟩ := hsec1
  obtain ⟨hl, hla, -, hna⟩ := hfsr fs ((recvFieldSection_strict_iff ch hS.toStrictLines true fls fs).mpr hfs)
  refine ⟨hra.length, hl, fun k hk => ?_⟩
  obtain ⟨row, hrow, hre, -⟩ := hra.read k (by omega)
  refine ⟨row, hrow, ?_, ?_⟩
  · rw [hre]; exact (hna.names k hk).2.2
  · rw [hre]; exact hla.value k hk

/-! ## The host information of an absolute-form target -/

theorem take_drop_shift {α : Type} (P X : List α) (a b : Nat) :
    ((P ++ X).take (P.length + b)).drop (P.length + a) = (X.take b).drop a := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.drop_append]
  simp

/-- In an absolute-URI, the authority without its userinfo lies where
`absoluteM` puts it. -/
theorem absOf_hostInfo (u : AbsUri) :
    ((u.render.take (Http1Bridge.absOf u.render u).2.2.1.2.2.2).drop
      (Http1Bridge.absOf u.render u).2.2.1.2.1) = u.hostInfo := by
  obtain ⟨sch, auth, p, q⟩ := u
  cases auth with
  | none =>
    simp [Http1Bridge.absOf, AbsUri.hostInfo]
  | some a =>
    simp only [Http1Bridge.absOf, Http1Bridge.authOf, AbsUri.hostInfo, Option.map_some,
      Option.getD_some]
    rw [render_absUri]
    obtain ⟨ui, h, pt⟩ := a
    cases ui <;> cases pt <;>
      simp [Authority.withoutUserinfo, Authority.render, List.take_append, List.drop_append,
        Nat.add_assoc]

/-- An absolute-form request-target: `start::request_line` puts the host
information at the positions of the target `absoluteM` gives. -/
theorem request_line_hostinfo (line : Slice U8) (noCr : Bool) (rl : RequestLine) (u : AbsUri)
    (hp : parseRequestLine (Http1ChunkLine.specBytes line.val) = some rl)
    (ht : rl.target = .absolute u)
    {r : http1.start.RequestLine} (hr : http1.start.request_line line noCr = ok r) :
    r.target.host_start.val = rl.method.length + 1 + (Http1Bridge.absOf u.render u).2.2.1.2.1 ∧
      r.target.info_end.val = rl.method.length + 1 + (Http1Bridge.absOf u.render u).2.2.1.2.2.2 := by
  obtain ⟨r', hr', he⟩ := Http1Bridge.request_line_spec line noCr
  rw [hr] at hr'
  simp only [Result.ok.injEq] at hr'
  subst hr'
  obtain ⟨T, hT, -, hm⟩ := Http1Bridge.requestLineM_of_parse hp noCr
  rw [hm] at he
  simp only [Http1Bridge.ofRequestLine, Http1Bridge.RLM.mk.injEq] at he
  obtain ⟨-, -, -, -, -, -, htg⟩ := he
  obtain ⟨t, hwd, hpt⟩ := Http1Bridge.words_of_parse hp
  have hrender : rl.target.render = t := ((parseTarget_iff _ _ _).mp hpt).2.2
  rw [ht] at hrender hpt
  simp only [Target.render] at hrender
  subst hrender
  obtain ⟨-, -, -, -, -, hs⟩ := (parseRequestWords_iff _ _ _ _).mp hwd
  have hdrop : (Http1ChunkLine.specBytes line.val).drop (rl.method.length + 1) =
      u.render ++ bSP :: rl.version.render := by rw [hs]; simp
  rw [hdrop, Http1Bridge.requestTargetM_stop _ _ _ Http1Bridge.stop_sp] at hT
  -- the target is no CONNECT target, and begins with a letter of its scheme
  have hcon : (rl.method == str "CONNECT") = false := by
    cases hc : (rl.method == str "CONNECT")
    · rfl
    · simp only [parseTarget, hc, ↓reduceIte] at hpt
      revert hpt; split <;> simp
  obtain ⟨hvalid, -⟩ := (parseTarget_iff _ _ _).mp hpt
  have hu : parseAbsUri u.render = some u := by
    simp only [parseTarget, hcon, Bool.false_eq_true, ↓reduceIte] at hpt
    revert hpt
    split
    · simp
    · split
      · simp
      · split
        · simp
        · simp
  obtain ⟨⟨hsch, -⟩, -⟩ := parseAbsUri_sound hu
  obtain ⟨x, tl, hst, hx, -⟩ := (scheme_iff _).mp hsch
  obtain ⟨hx1, hx2⟩ := alpha_not_slash_star hx
  have hrt : u.render = x :: (tl ++ bColon :: (u.render.drop (u.scheme.length + 1))) := by
    obtain ⟨sch, auth, p, q⟩ := u
    simp only at hst
    subst hst
    rw [render_absUri]
    simp
  rw [hrt] at hT
  simp only [Http1Bridge.requestTargetM, hcon, Bool.false_eq_true, ↓reduceIte, hx1, hx2] at hT
  rw [← hrt, Http1Bridge.absoluteM_of_parse Http1Bridge.ipLitAgrees hu] at hT
  simp only [Option.map_some, Option.some.injEq] at hT
  subst hT
  have h1 : (Http1Bridge.ofTarget r.target).hostStart = r.target.host_start.val := rfl
  have h2 : (Http1Bridge.ofTarget r.target).infoEnd = r.target.info_end.val := rfl
  rw [← h1, ← h2, htg]
  simp [Http1Bridge.TgtM.shift]

/-- The host information a delivered head holds (`hostInfoOf`, RFC 9112 3.2,
3.3): for an absolute-form target its authority without userinfo, otherwise
the first Host field line's value, none without one. -/
theorem request_head_host (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (hS : StrictServer ch)
    (start : Bytes) (fls : List Bytes)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = start)
    (hlen : lines.count.val ≤ rows.val.length) (hsmall : lines.count.val < 2 ^ 32)
    (hn : fls.length = lines.count.val)
    (hrows : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (rl : RequestLine) (fs : List Field) (hd : decodeHead start fls = some (rl, fs))
    {rows' : Slice http1.lines.Row} {read' : http1.head.RequestHead}
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    read'.host_info.map (spanOctets bytes) = hostInfoOf rl.target fs := by
  have hdd := (decodeHead_some start fls rl fs).mp hd
  obtain ⟨first, line, read1, sec, framed, kind', hfirst, hline, hread1, hsec, -, -, hrf⟩ :=
    request_head_head bytes lines rows config extent read rows' read' h
  obtain ⟨first', hfirst', hfv⟩ := Http1Bridge.part_spec bytes
    (UScalar.cast .Usize lines.start.start) (UScalar.cast .Usize lines.start.end)
  rw [hfirst] at hfirst'
  simp only [Result.ok.injEq] at hfirst'
  subst hfirst'
  rw [Http1Bridge.Field.cast_usize_u32, Http1Bridge.Field.cast_usize_u32] at hfv
  have hfs : Http1ChunkLine.specBytes first.val = start := by
    rw [hfv, ← hstart]
    exact seg_map bytes.val hs1 hs2
  have hp : parseRequestLine (Http1ChunkLine.specBytes first.val) = some rl := by
    rw [hfs]; exact hdd.1
  obtain ⟨-, hme, -, -, hform⟩ := request_line_positions first _ rl hp hline
  obtain ⟨-, -, -, -, -, -, -, -, -, habs, hhost⟩ := request_facts_fields _ _ _ _ _ _ _ hrf
  cases htg : rl.target with
  | absolute u =>
    have hfa : line.target.form = .Absolute := by rw [hform, htg]; rfl
    rw [habs hfa]
    obtain ⟨hhs, hie⟩ := request_line_hostinfo first _ rl u hp htg hline
    simp only [Option.map_some, hostInfoOf, Option.some.injEq]
    -- the start-line holds the target after the method and an SP
    have hrend : start = rl.method ++ [bSP] ++ rl.target.render ++ [bSP] ++ rl.version.render :=
      ((parseRequestLine_iff _ _).mp hdd.1).2.symm
    rw [htg] at hrend
    simp only [Target.render] at hrend
    have hslen : start.length = lines.start.end.val - lines.start.start.val := by
      rw [← hstart]; simp; omega
    have hab := absOf_hostInfo u
    generalize hA : Http1Bridge.absOf u.render u = A at hab hhs hie
    have hle : A.2.2.1.2.1 ≤ A.2.2.1.2.2.2 ∧ A.2.2.1.2.2.2 ≤ u.render.length := by
      rw [← hA]
      obtain ⟨sch, auth, p, q⟩ := u
      cases auth with
      | none => simp [Http1Bridge.absOf, render_absUri]
      | some a =>
        obtain ⟨ui, hh, pt⟩ := a
        cases ui <;> cases pt <;> simp [Http1Bridge.absOf, Http1Bridge.authOf, render_absUri,
          Authority.render] <;> omega
    have hbase : (UScalar.cast .Usize lines.start.start : Usize).val = lines.start.start.val :=
      Http1Bridge.Field.cast_usize_u32 _
    have hlenS : rl.method.length + 1 + u.render.length ≤
        lines.start.end.val - lines.start.start.val := by
      rw [← hslen, hrend]; simp; omega
    have hmax : lines.start.end.val ≤ Usize.max := by
      have : bytes.val.length ≤ Usize.max := by scalar_tac
      omega
    unfold spanOctets
    simp only
    rw [Http1Bridge.wadd_val _ _ (by rw [hbase, hhs]; omega),
      Http1Bridge.wadd_val _ _ (by rw [hbase, hie]; omega), hbase, hhs, hie]
    rw [← hab]
    have e : ∀ a b, a ≤ b → b ≤ u.render.length →
        ((bytes.val.take (lines.start.start.val + (rl.method.length + 1 + b))).drop
          (lines.start.start.val + (rl.method.length + 1 + a))).map
          (fun x : U8 => UInt8.ofNat x.val) = (u.render.take b).drop a := by
      intro a b hab' hb
      have hst2 := hstart
      rw [hrend] at hst2
      have : ((start.take (rl.method.length + 1 + b)).drop (rl.method.length + 1 + a)) =
          (u.render.take b).drop a := by
        have hP : (rl.method ++ [bSP]).length = rl.method.length + 1 := by simp
        rw [hrend, show rl.method ++ [bSP] ++ u.render ++ [bSP] ++ rl.version.render =
          (rl.method ++ [bSP]) ++ (u.render ++ ([bSP] ++ rl.version.render)) by simp, ← hP,
          take_drop_shift, List.take_append_of_le_length hb]
      rw [← this, ← hstart, ← List.map_take, ← List.map_drop]
      congr 1
      simp only [List.drop_take, List.take_take, List.drop_drop]
      rw [show min (rl.method.length + 1 + b) (lines.start.end.val - lines.start.start.val) =
        rl.method.length + 1 + b by omega]
      congr 1
      omega
    exact e _ _ hle.1 hle.2
  | _ =>
    have hna : line.target.form ≠ .Absolute := by rw [hform, htg]; simp [formOf]
    obtain ⟨out, rows1, sh, r, hsec1, hsi, hra, hfsr⟩ :=
      section_spec bytes rows lines.count ch hS.toStrictLines true fls hlen hsmall hn hrows
    rw [hsec] at hsec1
    simp only [Result.ok.injEq, Prod.mk.injEq] at hsec1
    obtain ⟨rfl, rfl⟩ := hsec1
    obtain ⟨hl, hla, -⟩ := hfsr fs
      ((recvFieldSection_strict_iff ch hS.toStrictLines true fls fs).mpr hdd.2)
    rw [← hl] at hsi hra
    obtain ⟨-, -, -, -, ks, hks, hvals, hrowk⟩ := section_known bytes rows rows' sh r sec fs hsi hra
      hla 1 (str "Host") (by decide) (by decide) knownRef_host
    obtain ⟨fi, hfi, hfiv⟩ := first_cast sec http1.field.HOST
    rw [HOST_val, hks] at hfiv
    have hhf : ∀ o, http1.head.host_field rows' fi = ok o → read'.host_info = o :=
      fun o ho => hhost hna fi o hfi ho
    simp only [hostInfoOf, hvals]
    cases ks with
    | nil =>
      have hf0 : fi = 0#usize := UScalar.eq_of_val_eq (by rw [hfiv]; rfl)
      rw [hhf none (by simp [http1.head.host_field, hf0])]
      rfl
    | cons k ks' =>
      obtain ⟨row, hrow, -, hvs, hve, hseg⟩ := hrowk 0 k rfl
      have hf0 : fi ≠ 0#usize := fun e => by
        rw [e] at hfiv; simp [Http1Bridge.Head.plusOne] at hfiv
      have hk1 : (core.num.Usize.wrapping_sub fi 1#usize).val = k := by
        rw [Http1Bridge.wsub_val _ _ (by rw [hfiv]; simp [Http1Bridge.Head.plusOne])]
        rw [hfiv]; simp [Http1Bridge.Head.plusOne]
      have hrw : http1.lines.row rows' (core.num.Usize.wrapping_sub fi 1#usize) = ok row := by
        rw [Http1BridgeLines.row_spec, hk1, hrow]; rfl
      rw [hhf _ (by
        simp only [http1.head.host_field, hf0, ↓reduceIte, lift, Std.bind_ok, hrw,
          http1.head.span]
        rfl)]
      simp only [Option.map_some, List.map_cons, List.head?_cons, Option.some.injEq, spanOctets,
        Http1Bridge.Field.cast_usize_u32]
      rw [← seg_map bytes.val hvs hve, hseg]

/-! ## A delivered request head, read as the spec reads it -/

/-- What the decoder holds of a request head it delivered, in the spec's
words, over the octets its spans name: the method and the request-target as
received, the target's form, the version, the body kind and its codings
(`framingF`), the host information (`hostInfoOf`), whether the server closes
after its response (`closeRequired`), the option "close", an Upgrade naming a
protocol, the expectation 100-continue, and one row per field line, in order,
with its name and value. -/
structure RequestHeadReads (ch : Choices) (bytes : Slice U8) (read : http1.head.RequestHead)
    (rows : Slice http1.lines.Row) (rl : RequestLine) (fs : List Field) (kind : BodyKind) :
    Prop where
  method : spanOctets bytes read.method = rl.method
  /-- The method span is within `bytes`. -/
  methodIn : read.method.start.val ≤ read.method.end.val ∧ read.method.end.val ≤ bytes.val.length
  target : spanOctets bytes read.target = rl.target.render
  form : read.form = formOf rl.target
  version : Http1Bridge.Head.specVersion read.version = rl.version
  body : Http1Bridge.Head.KindAgrees read.kind kind
  codings : read.codings.val = (codingsOf kind).length
  host : read.host_info.map (spanOctets bytes) = hostInfoOf rl.target fs
  close : read.close = true ↔ closeRequired ch rl.version fs
  connection_close : read.connection_close = true ↔ hasConnectionOption fs (str "close")
  connection_upgrade : read.connection_upgrade = true ↔ hasConnectionOption fs (str "upgrade")
  upgrade : read.upgrade = true ↔ ∃ v ps, combinedValue fs (str "Upgrade") = some v ∧
    UpgradeValue v ps ∧ ps ≠ []
  expect_continue : read.expect_continue = true ↔ hasExpect100 fs
  fields : ∀ k (hk : k < fs.length), ∃ row, rows.val[k]? = some row ∧
    Http1Bridge.Field.seg bytes.val row.start.val row.name_end.val = fs[k].name ∧
    Http1Bridge.Field.seg bytes.val row.value_start.val row.value_end.val = fs[k].value

/-- A request head `request_head` delivered reads as the spec's (`RequestHeadReads`),
with as many field rows as field lines. The hypotheses are those of
`request_head_verdict`, for a head that decodes and frames, with no content
length over the decoder's limit. -/
theorem request_head_reads (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (start : Bytes) (fls : List Bytes)
    (hstarted : lines.started = true)
    (hs1 : lines.start.start.val ≤ lines.start.end.val)
    (hs2 : lines.start.end.val ≤ bytes.val.length)
    (hstart : ((bytes.val.take lines.start.end.val).drop lines.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = start)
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
    (rl : RequestLine) (fs : List Field) (kind : BodyKind)
    (hd : decodeHead start fls = some (rl, fs))
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hlen' : ∀ n, kind = .length n → n ≤ config.max_content.val)
    {rows' : Slice http1.lines.Row} {read' : http1.head.RequestHead}
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    RequestHeadReads ch bytes read' rows' rl fs kind ∧ fs.length = lines.count.val ∧
      rows'.val.length = rows.val.length := by
  have hrows6 : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨row, h1, h2, h3, h4, h5, h6, -⟩ := hrows k hk
    exact ⟨row, h1, h2, h3, h4, h5, h6⟩
  have hdd := (decodeHead_some start fls rl fs).mp hd
  obtain ⟨hv, hk, hc, hcl, hcc, hcu, hup, hex⟩ := request_head_facts bytes lines rows config extent read
    ch hS hinv hka start fls hstarted hs1 hs2 hstart hlen hsmall hn hrows hfit rl fs kind hd hf
    hlen' h
  obtain ⟨hm, ht, hfo, hmi⟩ := request_head_words bytes lines rows config extent read start hstarted
    hs1 hs2 hstart rl hdd.1 h
  have hho := request_head_host bytes lines rows config extent read ch hS start fls hs1 hs2 hstart
    hlen hsmall hn hrows6 rl fs hd h
  obtain ⟨hrl, hcount, hfl⟩ := request_head_rows bytes lines rows config extent read ch hS fls hlen
    hsmall hn hrows6 fs hdd.2 h
  exact ⟨⟨hm, hmi, ht, hfo, hv, hk, hc, hho, hcl, hcc, hcu, hup, hex, hfl⟩, hcount, hrl⟩
