import Http1BridgeHead

/-! # Bridge: `head.rs`, a whole request head

`request_head` on a head that the scanner read to its end (`Extent::Whole`,
or `Extent::WholeOver` when its field section is over the header limit) gives
the outcome the reference gives for it: `headVerdict` (RFC 9112 2.2, 3, 3.2, 5,
6.3; RFC 9110 5.4, 9.3.6, 4.2), in its order. `request_head_whole` says so.

What the other files read is taken in the reference's words, as in
`Http1BridgeHead.lean`: the request-line (`start.rs`: `valid` is whether
`parseRequestLine` reads the start-line, and `LineAgrees` on what it reads),
the field section (`field_section` here, `field.rs` for each line: the
section's flags are `wsColonLine` and `hasFoldB` over the lines, and the lines
read as fields exactly when `parseFieldsStrict` reads them), the framing
(`framing_spec` over `field.rs`), and the Host rules (`host_ok_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Bridge.Head

/-- A translated verdict is the reference's outcome: a delivered head where
the reference decodes one, the same error where it refuses. -/
def VerdictAgrees {α : Type} : http1.head.Verdict → Except RequestError α → Prop
  | .Head, .ok _ => True
  | .Rejected e, .error e' => requestErr e = e'
  | _, _ => False

/-! ## The request-line, moved into the head -/

theorem request_words_eq (read : http1.head.RequestHead) (line : http1.start.RequestLine)
    (base : Usize) :
    http1.head.request_words read line base =
      ok (if line.words then
        { read with
            method := ⟨base, core.num.Usize.wrapping_add base line.method_end⟩,
            target := ⟨core.num.Usize.wrapping_add base line.target_start,
              core.num.Usize.wrapping_add base line.target_end⟩,
            form := line.target.form, version := line.version }
      else { read with form := line.target.form, version := line.version }) := by
  unfold http1.head.request_words
  cases line.words <;> simp [Http1DecoderBody.head_span_eq, lift]

/-- `request_words`: the form and version of the request-line go into the
head (and the method and target spans when it read as three words). -/
theorem request_words_spec (read : http1.head.RequestHead) (line : http1.start.RequestLine)
    (base : Usize) :
    ∃ read', http1.head.request_words read line base = ok read' ∧
      read'.version = line.version ∧ read'.form = line.target.form ∧
      read'.kind = read.kind ∧ read'.codings = read.codings := by
  rw [request_words_eq]
  cases line.words <;> simp

theorem host_field_eq (rows : Slice http1.lines.Row) (first : Usize) :
    http1.head.host_field rows first =
      ok (if first = 0#usize then none
        else
          let r := rows.val[(core.num.Usize.wrapping_sub first 1#usize).val]?.getD
            http1.lines.Row.EMPTY
          some ⟨UScalar.cast .Usize r.value_start, UScalar.cast .Usize r.value_end⟩) := by
  unfold http1.head.host_field
  split
  · rfl
  · simp [lift, row_eq, Http1DecoderBody.head_span_eq]

/-! ## The Host rules (RFC 9112 3.2) -/

/-- `host_ok`: the Host rules a server enforces (`hostOkB`). It reads how many
Host lines the section has (`ln`, the number of values `valuesOf` gives) and,
when there is one, `uri::host_value` on that line's value, which the bridge of
`uri.rs` gives as `hostValueB` of the value. -/
theorem host_ok_spec (bytes : Slice U8) (rows : Slice http1.lines.Row)
    («section» : http1.head.Section) (version : http1.start.Version) (fs : List Field)
    (ln : Usize) (hln : http1.head.lines_of «section» http1.field.HOST = ok ln)
    (hlnv : ln.val = (valuesOf fs (str "Host")).length)
    (hone : ∀ x, valuesOf fs (str "Host") = [x] →
      ∃ fi line, http1.head.first_of «section» http1.field.HOST = ok fi ∧
        http1.lines.row rows (core.num.Usize.wrapping_sub fi 1#usize) = ok line ∧
        http1.uri.host_value bytes (UScalar.cast .Usize line.value_start)
          (UScalar.cast .Usize line.value_end) = ok (hostValueB x)) :
    http1.head.host_ok bytes rows «section» version = ok (hostOkB (specVersion version) fs) := by
  unfold http1.head.host_ok hostOkB countOf
  rw [hln]
  simp only [bind_ok]
  generalize hv : valuesOf fs (str "Host") = vs at hlnv hone
  match vs, hlnv, hone with
  | [], hlnv, _ =>
    have h0 : ln = 0#usize := UScalar.eq_of_val_eq (by simpa using hlnv)
    simp [h0, at_least_11_eq]
  | [x], hlnv, hone =>
    have h0 : ln ≠ 0#usize := fun e => by rw [e] at hlnv; simp at hlnv
    have h1 : ln = 1#usize := UScalar.eq_of_val_eq (by simpa using hlnv)
    obtain ⟨fi, line, hfi, hrow, hhv⟩ := hone x rfl
    subst h1
    simp [hfi, hrow, hhv, lift]
  | x :: y :: t, hlnv, _ =>
    have h0 : ln ≠ 0#usize := fun e => by rw [e] at hlnv; simp at hlnv
    have h1 : ln ≠ 1#usize := fun e => by rw [e] at hlnv; simp at hlnv
    simp only [h0, h1, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
    simp

/-! ## The facts of a head that decodes -/

/-- `request_facts` writes the closing, Connection, Upgrade, Expect and host
facts and leaves the version, the body kind and the codings as they were. It
returns as long as the field readers it calls return at the section's first
line of each field, which the bridge of `field.rs` proves. -/
theorem request_facts_keeps (bytes : Slice U8) (rows : Slice http1.lines.Row)
    («section» : http1.head.Section) (line : http1.start.RequestLine) (base : Usize)
    (read : http1.head.RequestHead)
    (hconn : ∀ i, http1.head.first_of «section» http1.field.CONNECTION = ok i →
      ∃ o, http1.field.connection bytes rows i false = ok o)
    (hupg : ∀ i, http1.head.first_of «section» http1.field.UPGRADE = ok i →
      ∃ b, http1.field.upgrade bytes rows i = ok b)
    (hexp : ∀ i, http1.head.first_of «section» http1.field.EXPECT = ok i →
      ∃ e, http1.field.expect bytes rows i false = ok e) :
    ∃ read', http1.head.request_facts bytes rows «section» line base read = ok read' ∧
      read'.version = read.version ∧ read'.kind = read.kind ∧ read'.codings = read.codings := by
  unfold http1.head.request_facts
  simp only [lines_of_spec, first_of_spec, is_10_eq, bind_ok]
  obtain ⟨o, ho⟩ := hconn _ (first_of_spec «section» http1.field.CONNECTION)
  obtain ⟨b, hb⟩ := hupg _ (first_of_spec «section» http1.field.UPGRADE)
  obtain ⟨e, he⟩ := hexp _ (first_of_spec «section» http1.field.EXPECT)
  rw [ho]
  simp only [bind_ok]
  obtain ⟨p, hp⟩ := persists_total o line.version
  rw [hp, hb, he]
  simp only [bind_ok]
  cases line.target.form <;>
    simp [host_field_eq, Http1DecoderBody.head_span_eq, lift]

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
    | (rw [Http1DecoderBody.bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h))
  all_goals
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro fi x hfi hx; simp_all)
      | (intro hf; simp_all [Http1DecoderBody.head_span_eq, lift])

theorem request_facts_close (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (sec : http1.head.Section) (line : http1.start.RequestLine) (base : Usize)
    (read : http1.head.RequestHead)
    (lte lcl fc fu fe : Usize) (cn : http1.field.Connection) (pb bu : Bool)
    (ex : http1.field.Expect)
    (hlte : http1.head.lines_of sec http1.field.TRANSFER_ENCODING = ok lte)
    (hlcl : http1.head.lines_of sec http1.field.CONTENT_LENGTH = ok lcl)
    (hfc : http1.head.first_of sec http1.field.CONNECTION = ok fc)
    (hcn : http1.field.connection bytes rows fc false = ok cn)
    (hp : http1.head.persists cn line.version = ok pb)
    (hfu : http1.head.first_of sec http1.field.UPGRADE = ok fu)
    (hbu : http1.field.upgrade bytes rows fu = ok bu)
    (hfe : http1.head.first_of sec http1.field.EXPECT = ok fe)
    (hex : http1.field.expect bytes rows fe false = ok ex) :
    ∃ read', http1.head.request_facts bytes rows sec line base read = ok read' ∧
      read'.close = ((((lcl != 0#usize) && (lte != 0#usize)) ||
        ((specVersion line.version == http10) && (lte != 0#usize))) ||
        decide ¬ (pb = true)) := by
  unfold http1.head.request_facts
  simp only [hlte, hlcl, is_10_eq, hfc, hcn, hp, hfu, hbu, hfe, hex, bind_ok]
  cases line.target.form <;>
    simp [first_of_spec, host_field_eq, Http1DecoderBody.head_span_eq, lift]

/-- An outcome that is an error when there is one, else `x`. -/
def liftErr {α ε : Type} (x : α) : Option ε → Except ε α
  | some e => .error e
  | none => .ok x

theorem liftErr_none {α ε : Type} (x : α) : (liftErr x none : Except ε α) = .ok x := rfl

theorem liftErr_ite {α ε : Type} (x : α) (c : Bool) (e : ε) (o : Option ε) :
    (if c = true then Except.error e else liftErr x o) =
      liftErr x (if c = true then some e else o) := by
  cases c <;> rfl

/-! ## `request_head` on a whole head -/

/-- The outcome `request_head` gives a complete head, in the spec's words: the
first error of the head in the order `head.rs` checks them, or the decoded
request-line, fields and body kind. `tooLarge`: the header section is over the
limits. The theorems of `Http1BridgeServer` show each outcome is one
`RequestErrorAt` and `headFrames` allow. -/
def headVerdict (ch : Choices) (maxTarget maxMethod : Nat) (understood : TransferCoding → Bool)
    (tooLarge : Bool) (start : Bytes) (fls : List Bytes) :
    Except RequestError (RequestLine × List Field × BodyKind) :=
  if targetLongB maxTarget start then .error .targetTooLong
  else if !start.isEmpty && fls.any wsColonLine then .error .wsBeforeColon
  else if !start.isEmpty && hasFoldB fls then .error .obsFold
  else
    match decodeHead start fls with
    | none =>
      if tooLarge then .error .headerTooLarge
      else if (parseRequestLine start).isNone then .error .badRequestLine
      else .error .malformed
    | some (rl, fs) =>
      let fr := framingF ch ⟨true, [], 0, fs⟩
      if !hostOkB rl.version fs then .error .host
      else if (match fr with | .error e => framingExact e | .ok _ => false) then
        (match fr with | .error e => .error (.framing e) | .ok _ => .error .malformed)
      else if tooLarge then .error .headerTooLarge
      else
        match fr with
        | .error e => .error (.framing e)
        | .ok kind =>
          if (match rl.target with | .authority _ p => !connectPortValidB p | _ => false) then
            .error .connectPort
          else if (match rl.target with | .absolute u => !httpHostOkB u | _ => false) then
            .error .httpEmptyHost
          else if rl.version.major != 1 then .error .versionNotSupported
          else if decide (rl.method.length > maxMethod) then .error .methodTooLong
          else if targetUserinfoB rl.target then .error .userinfo
          else if chunkedHasParamsB fs then .error .chunkedParams
          else if compressionHasParamsB fs then .error .compressionParams
          else if (codingsOf kind).any (fun tc => !understood tc) then .error .unknownCoding
          else if (match kind with | .length n => decide (n > ch.maxContent) | _ => false) then
            .error .contentTooLarge
          else .ok (rl, fs, kind)

/-- `request_head` on a head the scanner read to its end gives `headVerdict`'s
outcome. `tooLarge` is whether its field section is over the header limit
(`Extent::WholeOver`). The hypotheses are what the other files read, in the
reference's words:
* the start-line was read (`started`) and is `start`, empty exactly when its
  two ends meet; `request_line` reads it as `line`, valid exactly when
  `parseRequestLine` reads it, and as `parseRequestLine` reads it
  (`LineAgrees`); the target is long exactly as `targetLongB` says;
* `field_section` reads the field lines `fls` as `«section»`, with whitespace
  before a colon and an obs-fold exactly as `wsColonLine` and `hasFoldB` say,
  and every line a field line exactly when `parseFieldsStrict` reads them;
* on a head that decodes to `rl` and `fs`: `framing` agrees with `framingF`
  (`framing_spec`), and `host_ok` gives `hostOkB` (`host_ok_spec`);
* on a head that decodes, the field readers `request_facts` calls return at
  the section's first line of each field;
* the limits are the configuration's. -/
theorem request_head_whole (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (ch : Choices) (maxTarget maxMethod : Nat)
    (understood : TransferCoding → Bool) (tooLarge : Bool)
    (start : Bytes) (fls : List Bytes)
    (first : Slice U8) (line : http1.start.RequestLine)
    («section» : http1.head.Section) (rows1 : Slice http1.lines.Row)
    (hext : extent = if tooLarge then .WholeOver else .Whole)
    (hstarted : lines.started = true)
    (hnamed : (lines.start.end != lines.start.start) = !start.isEmpty)
    (hfirst : http1.class.part bytes (UScalar.cast .Usize lines.start.start)
      (UScalar.cast .Usize lines.start.end) = ok first)
    (hline : http1.start.request_line first (!lines.start.bare_cr) = ok line)
    (hvalid : line.valid = (parseRequestLine start).isSome)
    (hagree : ∀ rl, parseRequestLine start = some rl → LineAgrees line rl)
    (hlong : (line.words &&
        decide ((core.num.Usize.wrapping_sub line.target_end line.target_start).val >
          config.limits.max_target.val)) = targetLongB maxTarget start)
    (hsec : http1.head.field_section bytes rows lines.count = ok («section», rows1))
    (hws : «section».ws_colon = fls.any wsColonLine)
    (hfold : («section».fold && !«section».bare_cr) = hasFoldB fls)
    (hfields : (!(«section».bad || «section».ws_colon || «section».continuation)) =
      (parseFieldsStrict fls).isSome)
    (hframing : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      ∃ framed, http1.head.framing bytes rows1 «section» true false config.max_content =
        ok framed ∧ FramedAgrees ch.maxContent understood framed fs
          (framingF ch ⟨true, [], 200, fs⟩))
    (hhost : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      http1.head.host_ok bytes rows1 «section» line.version = ok (hostOkB rl.version fs))
    (hconn : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      ∀ i, http1.head.first_of «section» http1.field.CONNECTION = ok i →
        ∃ o, http1.field.connection bytes rows1 i false = ok o)
    (hupg : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      ∀ i, http1.head.first_of «section» http1.field.UPGRADE = ok i →
        ∃ b, http1.field.upgrade bytes rows1 i = ok b)
    (hexp : ∀ rl fs, decodeHead start fls = some (rl, fs) →
      ∀ i, http1.head.first_of «section» http1.field.EXPECT = ok i →
        ∃ e, http1.field.expect bytes rows1 i false = ok e)
    (hmethod : config.limits.max_method.val = maxMethod) :
    ∃ v rows' read', http1.head.request_head bytes lines rows config extent read =
        ok (v, rows', read') ∧ VerdictAgrees v (headVerdict ch maxTarget maxMethod understood tooLarge start fls) := by
  obtain ⟨read1, hr1, hv1, -, -⟩ := request_words_spec http1.head.RequestHead.EMPTY line
    (UScalar.cast .Usize lines.start.start)
  obtain ⟨r, hr, hrm⟩ := settled_spec line «section» config.limits
    (lines.start.end != lines.start.start) true start fls maxTarget hnamed hlong hws hfold
  simp only [Bool.true_and] at hrm
  unfold http1.head.request_head
  have hnb : (decide ¬ lines.start.bare_cr = true) = !lines.start.bare_cr := by
    cases lines.start.bare_cr <;> rfl
  simp only [Http1BridgeLines.started_eq, hstarted, lift, bind_ok, hfirst, hnb, hline,
    ↓reduceIte, hr1, Bool.true_and]
  cases tooLarge <;> subst hext <;>
    simp only [↓reduceIte, bind_ok, Bool.false_eq_true, hsec, Aeneas.Std.uncurry_apply_pair] <;>
    simp only [hr, bind_ok] <;>
    unfold headVerdict <;> dsimp only <;>
    generalize targetLongB maxTarget start = t at hrm ⊢ <;>
    generalize (!start.isEmpty && fls.any wsColonLine) = w at hrm ⊢ <;>
    generalize (!start.isEmpty && hasFoldB fls) = f at hrm ⊢ <;>
    cases r <;> cases t <;> cases w <;> cases f <;>
    simp only [Option.map_some, Option.map_none, ↓reduceIte, Bool.false_eq_true,
      reduceCtorEq, Option.some.injEq] at hrm ⊢ <;>
    try exact ⟨_, _, _, rfl, by simp [VerdictAgrees, hrm]⟩
  all_goals
    have hf2 : (decide ¬((«section».bad || «section».ws_colon || «section».continuation) = true)) =
        (parseFieldsStrict fls).isSome := by
      rw [← hfields]
      cases («section».bad || «section».ws_colon || «section».continuation) <;> rfl
    rw [hvalid, hf2]
    unfold decodeHead
    cases hp : parseRequestLine start with
    | none => simp [VerdictAgrees, requestErr]
    | some rl =>
      cases hq : parseFieldsStrict fls with
      | none => simp [VerdictAgrees, requestErr]
      | some fs =>
        have hd : decodeHead start fls = some (rl, fs) := by simp [decodeHead, hp, hq]
        obtain ⟨framed, hfr, hfa⟩ := hframing rl fs hd
        have hla := hagree rl hp
        simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.map_some, hfr,
          hhost rl fs hd, bind_ok]
        rw [framingF_request ch [] 0 fs]
        generalize framingF ch ⟨true, [], 200, fs⟩ = fr at hfa ⊢
        have hk0 := hfa.kind
        cases hk : framed.kind with
        | Ok kind =>
          rw [hk] at hk0
          cases fr with
          | error e' => simp [KindResultAgrees] at hk0
          | ok k' =>
          have hfe : ({ framed with kind := .Ok kind } : http1.head.Framed) = framed := by
            cases framed; simp only at hk; subst hk; rfl
          obtain ⟨read3, hr3, hv3, -, -⟩ := request_facts_keeps bytes rows1 «section» line
            (UScalar.cast .Usize lines.start.start)
            { read1 with kind := kind, codings := framed.codings } (hconn rl fs hd) (hupg rl fs hd)
            (hexp rl fs hd)
          obtain ⟨o1, ho1, ho1m⟩ := exact_error_spec ch.maxContent understood
            framed fs (.ok k') hfa (hostOkB rl.version fs)
          simp only [Aeneas.Std.uncurry_apply_pair, hfe, hr3, ho1, bind_ok]
          cases o1 with
          | some err =>
            simp only [Option.map_some] at ho1m
            cases hh : hostOkB rl.version fs <;> simp [hh, VerdictAgrees] at ho1m ⊢
            exact ho1m
          | none =>
            simp only [Option.map_none] at ho1m
            cases hh : hostOkB rl.version fs <;> simp [hh] at ho1m
            try simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            first
            | (simp [VerdictAgrees, requestErr]; done)
            | obtain ⟨o2, ho2, ho2m⟩ := other_error_spec ch.maxContent maxMethod understood read3 line framed config.limits rl fs
                (.ok k') hla (by rw [hv3, hv1]) hfa hmethod
              simp only [ho2, bind_ok]
              simp only [connectPortBad, httpHostBad, lengthOver] at ho2m
              simp only [← liftErr_none, liftErr_ite]
              cases o2 with
              | none =>
                refine ⟨_, _, _, rfl, ?_⟩
                have h0 : VerdictAgrees http1.head.Verdict.Head
                    (liftErr (rl, fs, k') (none : Option RequestError)) := trivial
                convert h0 using 2
                exact ho2m.symm.trans (Option.map_none requestErr)
              | some e2 =>
                refine ⟨_, _, _, rfl, ?_⟩
                have h0 : VerdictAgrees (http1.head.Verdict.Rejected e2)
                    (liftErr (rl, fs, k') (some (requestErr e2))) := rfl
                convert h0 using 2
                exact ho2m.symm.trans (Option.map_some e2 requestErr)
        | Err e =>
          rw [hk] at hk0
          cases fr with
          | ok k' => simp [KindResultAgrees] at hk0
          | error e' =>
          simp only [KindResultAgrees] at hk0
          subst hk0
          have hfe : ({ framed with kind := .Err e } : http1.head.Framed) = framed := by
            cases framed; simp only at hk; subst hk; rfl
          obtain ⟨read3, hr3, hv3, -, -⟩ := request_facts_keeps bytes rows1 «section» line
            (UScalar.cast .Usize lines.start.start)
            { read1 with codings := framed.codings } (hconn rl fs hd) (hupg rl fs hd)
            (hexp rl fs hd)
          obtain ⟨o1, ho1, ho1m⟩ := exact_error_spec ch.maxContent understood
            framed fs (.error (framingErr e)) hfa (hostOkB rl.version fs)
          simp only [Aeneas.Std.uncurry_apply_pair, hfe, hr3, ho1, bind_ok]
          cases o1 with
          | some err =>
            simp only [Option.map_some] at ho1m
            cases hh : hostOkB rl.version fs <;> cases hx : framingExact (framingErr e) <;>
              simp [hh, hx, VerdictAgrees] at ho1m ⊢ <;> exact ho1m
          | none =>
            simp only [Option.map_none] at ho1m
            cases hh : hostOkB rl.version fs <;> cases hx : framingExact (framingErr e) <;>
              simp [hh, hx] at ho1m
            try simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            first
            | (simp [VerdictAgrees, requestErr]; done)
            | obtain ⟨o2, ho2, ho2m⟩ := other_error_spec ch.maxContent maxMethod understood read3 line framed config.limits rl fs
                (.error (framingErr e)) hla (by rw [hv3, hv1]) hfa hmethod
              simp only [ho2]
              cases o2 with
              | none => simp at ho2m
              | some e2 =>
                simp only [Option.map_some, Option.some.injEq] at ho2m
                simp [VerdictAgrees, ho2m]

#print axioms liftErr_ite
#print axioms request_words_spec
#print axioms host_ok_spec
#print axioms request_facts_keeps
#print axioms request_head_whole

private theorem uncurry_eq' {α β γ : Type} (f : α → β → γ) (p : α × β) :
    uncurry f p = f p.1 p.2 := by cases p; rfl

theorem request_head_head (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (rows' : Slice http1.lines.Row)
    (read' : http1.head.RequestHead)
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    ∃ first line read1 sec framed kind,
      http1.class.part bytes (UScalar.cast .Usize lines.start.start)
        (UScalar.cast .Usize lines.start.end) = ok first ∧
      http1.start.request_line first (decide ¬ lines.start.bare_cr = true) = ok line ∧
      (if lines.started then http1.head.request_words http1.head.RequestHead.EMPTY line
        (UScalar.cast .Usize lines.start.start) else ok http1.head.RequestHead.EMPTY) = ok read1 ∧
      http1.head.field_section bytes rows lines.count = ok (sec, rows') ∧
      http1.head.framing bytes rows' sec true false config.max_content = ok framed ∧
      framed.kind = .Ok kind ∧
      http1.head.request_facts bytes rows' sec line (UScalar.cast .Usize lines.start.start)
        { read1 with kind := kind, codings := framed.codings } = ok read' := by
  unfold http1.head.request_head at h
  simp only [Http1BridgeLines.started_eq, lift, Std.bind_ok] at h
  obtain ⟨first, hfirst, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
  obtain ⟨line, hline, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
  obtain ⟨read1, hread1, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
  refine ⟨first, line, read1, ?_⟩
  cases extent
  case Whole =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨sec, rows1⟩, hsec, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨o, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
    cases o with
    | some e => simp at h
    | none =>
      simp only at h
      split at h
      · obtain ⟨framed, hfr, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
        obtain ⟨host, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
        cases hk : framed.kind with
        | Err e =>
          simp only [hk, Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨read3, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
          obtain ⟨o1, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
          cases o1 with
          | some e => simp at h
          | none =>
            simp only at h
            obtain ⟨o2, ho2, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
            cases o2 with
            | some e => simp at h
            | none => exact absurd ho2 (other_error_err _ _ _ _ e rfl)
        | Ok kind =>
          simp only [hk, Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨read3, hrf, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
          have hh : rows1 = rows' ∧ read3 = read' := by
            obtain ⟨o1, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
            cases o1 with
            | some e => simp at h
            | none =>
              simp only at h
              obtain ⟨o2, -, h⟩ := Http1DecoderBody.bind_eq_ok.mp h
              cases o2 with
              | some e => simp at h
              | none =>
                simp only [Result.ok.injEq, Prod.mk.injEq] at h
                exact ⟨h.2.1, h.2.2⟩
          obtain ⟨rfl, rfl⟩ := hh
          exact ⟨sec, framed, kind, hfirst, hline, hread1, hsec, hfr, hk, hrf⟩
      · split at h <;> simp at h
  all_goals
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    repeat' (first
      | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h)
      | (rw [Http1DecoderBody.bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
      | (split at h)
      | (simp only [uncurry_eq'] at h))

theorem request_head_whole_only (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (rows' : Slice http1.lines.Row)
    (read' : http1.head.RequestHead)
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    extent = .Whole := by
  cases extent
  case Whole => rfl
  all_goals
    unfold http1.head.request_head at h
    simp only [Http1BridgeLines.started_eq, lift, Std.bind_ok, Bool.false_eq_true,
      ↓reduceIte] at h
    repeat' (first
      | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h)
      | (rw [Http1DecoderBody.bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
      | (split at h)
      | (simp only [uncurry_eq'] at h))

theorem request_head_nonwhole_total (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead)
    (hext : extent = .Unsplittable ∨ extent = .UnsplittableOver ∨ extent = .Over ∨ extent = .Cut)
    (first : Slice U8)
    (hfirst : http1.class.part bytes (UScalar.cast .Usize lines.start.start)
      (UScalar.cast .Usize lines.start.end) = ok first)
    (line : http1.start.RequestLine)
    (hline : http1.start.request_line first (decide ¬ lines.start.bare_cr = true) = ok line)
    (sec : http1.head.Section × Slice http1.lines.Row)
    (hsec : http1.head.field_section bytes rows lines.count = ok sec) :
    ∃ r, http1.head.request_head bytes lines rows config extent read = ok r := by
  have hread : ∃ read1, (if lines.started then http1.head.request_words
      http1.head.RequestHead.EMPTY line (UScalar.cast .Usize lines.start.start)
      else ok http1.head.RequestHead.EMPTY) = ok read1 := by
    split
    · obtain ⟨r, hr, -⟩ := request_words_spec http1.head.RequestHead.EMPTY line
        (UScalar.cast .Usize lines.start.start)
      exact ⟨r, hr⟩
    · exact ⟨_, rfl⟩
  obtain ⟨read1, hr1⟩ := hread
  unfold http1.head.request_head
  simp only [Http1BridgeLines.started_eq, lift, Std.bind_ok, hfirst, hline, hr1]
  rcases hext with rfl | rfl | h
  · simp only [Std.bind_ok, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [Std.bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · obtain ⟨o, ho⟩ := settled_total line sec.1 config.limits
      (lines.started && (lines.start.end != lines.start.start)) false
    rcases h with rfl | rfl <;>
      simp only [Std.bind_ok, hsec, uncurry_eq', Bool.false_eq_true, ↓reduceIte, ho] <;>
      cases o <;> exact ⟨_, rfl⟩

end Http1Bridge.Head
