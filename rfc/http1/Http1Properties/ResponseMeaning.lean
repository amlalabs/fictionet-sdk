import Http1Properties.OneMeaning

/-! # A response has one meaning, up to the SP that replace an obs-fold

RFC 9112 5.2: "A user agent that receives an obs-fold in a response message
... MUST replace each received obs-fold with one or more SP octets prior to
interpreting the field value." The number of SP is the recipient's, so a
response whose field section has an obs-fold has several readings by the RFC's
own words (`recvResponse_fold_two_readings`). Under strict client choices
(`StrictClient`):

* every two readings of the same octets have the same status-line, the same
  content, the same octets after the body, and header fields that agree up to
  the length of runs of SP (`recvResponse_agree`);
* when no field line of the head or of the trailer section starts with
  whitespace (no obs-fold), the octets decode to one response and one next
  state of the connection (`recvResponse_unique`).
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

/-- With no line that starts with whitespace, the obs-fold replacement has
nothing to replace. -/
theorem unfold_noWs {kept logical : List Bytes} (hu : Unfold true kept logical)
    (hw : ∀ l ∈ kept, startsWs l = false) : Unfold false kept logical := by
  induction hu with
  | nil => exact .nil
  | @line l conts rest logical ks hl hc hr _ hk hks _ ih =>
    have hconts : conts = [] := by
      cases conts with
      | nil => rfl
      | cons c cs =>
        have h1 : startsWs c = true := by simpa using (List.all_eq_true.mp hc) c (by simp)
        have h2 := hw c (by simp)
        rw [h1] at h2
        cases h2
    subst hconts
    exact .line hl hc hr (Or.inr rfl) hk hks
      (ih (fun x hx => hw x (List.mem_cons_of_mem _ (by simpa using hx))))

/-- A field section with no whitespace-preceded line reads as with obs-fold
refused. -/
theorem recvFieldSection_noWs {ch : Choices} (hS : StrictLines ch) {a : Bool} {fls : List Bytes}
    {fs : List Field} (h : RecvFieldSection ch a true fls fs) (hw : ∀ l ∈ fls, startsWs l = false) :
    RecvFieldSection ch a false fls fs := by
  obtain ⟨hcr, logical, hu, hp⟩ := (recvFieldSection_lines ch hS a true fls fs).mp h
  exact (recvFieldSection_lines ch hS a false fls fs).mpr ⟨hcr, logical, unfold_noWs hu hw, hp⟩

/-- The trailer lines of a chunked body as `RecvChunked` reads them are the
body's `ChunkedTrailerLines`, and the trailer fields are read from them. -/
theorem recvChunked_lines {ch : Choices} (hS : StrictLines ch) {f : Bool} {s rest : Bytes}
    {cb : ChunkedBody} {tlen : Nat} (h : RecvChunked ch f s cb rest tlen) :
    ∃ tl, ChunkedTrailerLines ch s tl ∧ RecvFieldSection ch false f tl cb.trailers := by
  obtain ⟨sect, tl, hf, hl, hfs, _⟩ := ChunkedFacts.recv_framed hS h
  exact ⟨tl, (ChunkedFacts.ctl_framed hS).mpr ⟨_, sect, rest, hf, hl⟩, hfs⟩

/-- Two readings of the head of a response share the head's octets. -/
theorem respHead_same {ch : Choices} (hS : StrictClient ch) {input start start' ah ah' : Bytes}
    {fls fls' : List Bytes} (h1 : HeadSplit ch false input start fls ah)
    (h2 : HeadSplit ch false input start' fls' ah') : start = start' ∧ fls = fls' ∧ ah = ah' := by
  have e1 := (headOf_complete_iff ch hS.lf false input start fls ah).mpr h1.1
  have e2 := (headOf_complete_iff ch hS.lf false input start' fls' ah').mpr h2.1
  rw [e1] at e2
  injection e2 with hs hf ha
  exact ⟨hs, hf, ha⟩

/-- A body framed by its kind is read one way, trailer fields included, when
no trailer line starts with whitespace. -/
theorem readBody_unique_noWs {ch : Choices} (hS : StrictLines ch) {conn : ConnEnd}
    {kind : BodyKind} {s c c' : Bytes} {t t' : List Field} {n n' : Option Bytes} {tl tl' : Nat}
    (h1 : ReadBody ch true conn kind s c t n tl) (h2 : ReadBody ch true conn kind s c' t' n' tl')
    (hw : ∀ ls, ChunkedTrailerLines ch s ls → ∀ l ∈ ls, startsWs l = false) :
    c = c' ∧ t = t' ∧ n = n' := by
  cases kind with
  | length k =>
    obtain ⟨rest, hs, hc, ht, ha⟩ := readBody_length_inv h1
    obtain ⟨rest', hs', hc', ht', ha'⟩ := readBody_length_inv h2
    have hl : c.length = c'.length := by rw [hc, hc']
    obtain ⟨rfl, rfl⟩ := List.append_inj (hs.symm.trans hs') hl
    exact ⟨rfl, ht.trans ht'.symm, ha.trans ha'.symm⟩
  | chunked o =>
    cases h1 with
    | chunked hc =>
    cases h2 with
    | chunked hc' =>
    obtain ⟨e1, e2, _⟩ := ChunkedFacts.recvChunked_unique hS hc hc'
    obtain ⟨ls, hl, hf⟩ := recvChunked_lines hS hc
    obtain ⟨ls', hl', hf'⟩ := recvChunked_lines hS hc'
    have := trailerLines_unique hS hl hl'
    subst this
    have p1 := (recvFieldSection_strict_iff ch hS false ls _).mp (recvFieldSection_noWs hS hf (hw ls hl))
    have p2 := (recvFieldSection_strict_iff ch hS false ls _).mp (recvFieldSection_noWs hS hf' (hw ls hl))
    rw [p1] at p2
    injection p2 with p2
    exact ⟨e1, p2, by rw [e2]⟩
  | none => cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩
  | tunnel => cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩
  | switched => cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩
  | untilClose tcs => cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩
  | untilCloseOpaque => cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩

/-- RFC 9112 2.2, 4, 5, 6, 7, 9.3: under strict client choices, the octets of a
response with no obs-fold (no field line of its head or of its trailer section
starts with whitespace) decode to one response, and to one next state of the
connection. -/
theorem recvResponse_unique {ch : Choices} (hS : StrictClient ch) {method input : Bytes}
    {conn : ConnEnd} {resp resp' : Response} {after after' : After}
    (h : RecvResponse ch method input conn resp after)
    (h' : RecvResponse ch method input conn resp' after')
    (hw : ∀ start fls ah, HeadSplit ch false input start fls ah →
      (∀ l ∈ fls, startsWs l = false) ∧
        ∀ ls, ChunkedTrailerLines ch ah ls → ∀ l ∈ ls, startsWs l = false) :
    resp = resp' ∧ after = after' := by
  obtain ⟨start, fls, ah, sl, kind, next, hsplit, hsl, hfs, hv, hs, hr, hfr, ⟨tlen, hrb⟩, hcod,
    hafter⟩ := h
  obtain ⟨start', fls', ah', sl', kind', next', hsplit', hsl', hfs', hv', hs', hr', hfr',
    ⟨tlen', hrb'⟩, hcod', hafter'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := respHead_same hS hsplit hsplit'
  obtain ⟨hwh, hwt⟩ := hw start fls ah hsplit
  have p1 := (recvStatusLine_iff ch hS.cr hS.lenient start sl).mp hsl
  have p2 := (recvStatusLine_iff ch hS.cr hS.lenient start sl').mp hsl'
  rw [p1] at p2
  injection p2 with p2
  subst p2
  have f1 := (recvFieldSection_strict_iff ch hS.toStrictLines true fls _).mp
    (recvFieldSection_noWs hS.toStrictLines hfs hwh)
  have f2 := (recvFieldSection_strict_iff ch hS.toStrictLines true fls _).mp
    (recvFieldSection_noWs hS.toStrictLines hfs' hwh)
  rw [f1] at f2
  injection f2 with hhd
  have k1 := (framingF_iff _ _ _).mp hfr
  have k2 := (framingF_iff _ _ _).mp hfr'
  rw [hhd] at k1
  rw [← k1] at k2
  injection k2 with hk
  subst hk
  obtain ⟨hc, ht, hn⟩ := readBody_unique_noWs hS.toStrictLines hrb hrb' hwt
  subst hn
  have hresp : resp = resp' := by
    obtain ⟨v, st, rs, hd, c, cods, ts⟩ := resp
    obtain ⟨v', st', rs', hd', c', cods', ts'⟩ := resp'
    simp only at hv hv' hs hs' hr hr' hcod hcod' hhd hc ht
    subst hv hv' hs hs' hr hr' hcod hcod' hhd hc ht
    rfl
  subst hresp
  refine ⟨rfl, ?_⟩
  split at hafter <;> rename_i hcnd
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcnd)] at hafter'
    rw [hafter, hafter']
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcnd)] at hafter'
    split at hafter <;> simp only at hafter' <;>
      first
      | (rw [hafter, hafter'])
      | (by_cases hk : persists ch sl.version resp.headers ∧
            ¬ (sl.version = http10 ∧ countOf resp.headers (str "Transfer-Encoding") > 0)
         · rw [hafter.1 hk, hafter'.1 hk]
         · rw [hafter.2 hk, hafter'.2 hk])

/-- Two kinds that agree as `respFraming_agree` says frame the same content
from the same octets. -/
theorem readBody_content_agree {ch : Choices} (hS : StrictLines ch) {conn : ConnEnd}
    {k k' : BodyKind} {s c c' : Bytes} {t t' : List Field} {n n' : Option Bytes} {tl tl' : Nat}
    (h1 : ReadBody ch true conn k s c t n tl) (h2 : ReadBody ch true conn k' s c' t' n' tl')
    (hho : headOnly k' = headOnly k) (htc : toClose k' = toClose k)
    (hlen : ∀ m, k = .length m ↔ k' = .length m)
    (hch : (∃ o, k = .chunked o) ↔ ∃ o, k' = .chunked o)
    (htu : k = .tunnel ↔ k' = .tunnel) (hsw : k = .switched ↔ k' = .switched) :
    c = c' ∧ n = n' := by
  cases h1 with
  | none =>
    cases h2 with
    | none => exact ⟨rfl, rfl⟩
    | tunnel => exact absurd (htu.mpr rfl) (by simp)
    | switched => exact absurd (hsw.mpr rfl) (by simp)
    | length hb => exact absurd ((hlen _).mpr rfl) (by simp)
    | chunked _ => exact absurd (hch.mpr ⟨_, rfl⟩) (by simp)
    | untilClose _ => cases htc
    | untilCloseOpaque _ => cases htc
  | tunnel =>
    have := htu.mp rfl
    subst this
    cases h2
    exact ⟨rfl, rfl⟩
  | switched =>
    have := hsw.mp rfl
    subst this
    cases h2
    exact ⟨rfl, rfl⟩
  | length hb =>
    have := (hlen _).mp rfl
    subst this
    obtain ⟨rest', hs', hc', -, ha'⟩ := readBody_length_inv h2
    have hl : _ := hb.trans hc'.symm
    obtain ⟨rfl, rfl⟩ := List.append_inj hs' hl
    exact ⟨rfl, ha'.symm⟩
  | chunked hc =>
    obtain ⟨o', rfl⟩ := hch.mp ⟨_, rfl⟩
    cases h2 with
    | chunked hc' =>
    obtain ⟨e1, e2, _⟩ := ChunkedFacts.recvChunked_unique hS hc hc'
    exact ⟨e1, by rw [e2]⟩
  | untilClose _ =>
    cases h2 with
    | untilClose _ => exact ⟨rfl, rfl⟩
    | untilCloseOpaque _ => exact ⟨rfl, rfl⟩
    | _ => simp [toClose] at htc
  | untilCloseOpaque _ =>
    cases h2 with
    | untilClose _ => exact ⟨rfl, rfl⟩
    | untilCloseOpaque _ => exact ⟨rfl, rfl⟩
    | _ => simp [toClose] at htc

/-- RFC 9112 2.2, 4, 5.2, 6, 7: under strict client choices, every two readings
of a response, obs-fold or not, have the same status-line, the same content
and the same octets after the body; their header fields have the same names in
order and values that differ at most in the length of the runs of SP that
replace an obs-fold. -/
theorem recvResponse_agree {ch : Choices} (hS : StrictClient ch) {method input : Bytes}
    {conn : ConnEnd} {resp resp' : Response} {after after' : After}
    (h : RecvResponse ch method input conn resp after)
    (h' : RecvResponse ch method input conn resp' after') :
    resp.version = resp'.version ∧ resp.status = resp'.status ∧ resp.reason = resp'.reason ∧
      ClientFacts.FoldAgree resp.headers resp'.headers ∧ resp.content = resp'.content := by
  obtain ⟨start, fls, ah, sl, kind, next, hsplit, hsl, hfs, hv, hs, hr, hfr, ⟨tlen, hrb⟩, -, -⟩ := h
  obtain ⟨start', fls', ah', sl', kind', next', hsplit', hsl', hfs', hv', hs', hr', hfr',
    ⟨tlen', hrb'⟩, -, -⟩ := h'
  have d1 : respHeadDecodes ch input sl resp.headers ah := ⟨start, fls, hsplit, hsl, hfs⟩
  have d2 : respHeadDecodes ch input sl' resp'.headers ah' := ⟨start', fls', hsplit', hsl', hfs'⟩
  obtain ⟨rfl, rfl, -, hok⟩ := respFraming_agree ch hS method input sl sl' _ _ ah ah' d1 d2
  obtain ⟨-, -, start0, fls0, -, -, f1, f2⟩ :=
    ClientFacts.respHeadDecodes_same ch hS.toStrictLines hS.lenient input _ _ _ _ _ _ d1 d2
  have k1 := ((framingF_iff _ _ _).mp hfr).symm
  have k2 := ((framingF_iff _ _ _).mp hfr').symm
  obtain ⟨hho, htc, hlen, hch, htu, hsw⟩ := hok kind kind' k1 k2
  obtain ⟨hc, -⟩ := readBody_content_agree hS.toStrictLines hrb hrb' hho htc hlen hch htu hsw
  exact ⟨hv.trans hv'.symm, hs.trans hs'.symm, hr.trans hr'.symm,
    ClientFacts.recvFieldSection_agree ch hS.toStrictLines fls0 _ _ f1 f2, hc⟩

/-! ## Witnesses: a response that meets the premises, and one with two readings -/

/-- A response framed by Content-Length, read from its parts. -/
theorem recvResponse_length {ch : Choices} (hS : StrictClient ch) {method input start ah : Bytes}
    {fls : List Bytes} {sl : StatusLine} {fs : List Field} {n : Nat} {body rest : Bytes}
    (hh : headOf ch false input = .complete start fls ah) (hne : start ≠ [])
    (hsl : parseStatusLine start = some sl) (hfs : RecvFieldSection ch true true fls fs)
    (hk : framingF ch ⟨false, method, sl.code, fs⟩ = .ok (.length n))
    (hb : ah = body ++ rest) (hn : body.length = n) (hv : sl.version ≠ http10)
    (hp : persistsB ch sl.version fs = true) :
    RecvResponse ch method input .open
      ⟨sl.version, sl.code, sl.reason, fs, body, respCodingsOf (.length n), []⟩ (.next rest) := by
  subst hb
  refine ⟨start, fls, body ++ rest, sl, .length n, some rest,
    ⟨(headOf_complete_iff ch hS.lf false input start fls _).mp hh, hne⟩,
    (recvStatusLine_iff ch hS.cr hS.lenient start sl).mpr hsl, hfs, rfl, rfl, rfl,
    (framingF_iff _ _ _).mpr hk.symm, ⟨0, ReadBody.length hn⟩, rfl, ?_⟩
  have hc : ¬ (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0) :=
    fun h => hv h.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact ⟨fun _ => rfl, fun hk' => absurd ⟨(persistsB_iff ch _ _).mp hp, hc⟩ hk'⟩

def okInput : Bytes := str "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi"

def okStatus : StatusLine := ⟨http11, 200, str "OK"⟩

def okFields : List Field := [⟨str "Content-Length", str "2"⟩]

def okResponse : Response :=
  ⟨http11, 200, str "OK", okFields, str "hi", respCodingsOf (.length 2), []⟩

theorem okInput_head :
    headOf clientChoices false okInput =
      .complete (str "HTTP/1.1 200 OK") [str "Content-Length: 2"] (str "hi") := by
  rfl

/-- A 200 with two octets of content, read by the strict client. -/
theorem okInput_reads :
    RecvResponse clientChoices (str "GET") okInput .open okResponse (.next []) :=
  recvResponse_length clientChoices_strict (body := str "hi") (rest := []) okInput_head
    (by decide) (sl := okStatus) rfl
    (parseFieldsFold_sound _ clientChoices_strict.toStrictLines true _ okFields rfl)
    rfl rfl rfl (by decide) rfl

/-- The premises of `recvResponse_unique` hold: strict client choices, a
response that decodes, and no field line that starts with whitespace. -/
theorem recvResponse_unique_premise :
    StrictClient clientChoices ∧
      RecvResponse clientChoices (str "GET") okInput .open okResponse (.next []) ∧
      ∀ start fls ah, HeadSplit clientChoices false okInput start fls ah →
        (∀ l ∈ fls, startsWs l = false) ∧
          ∀ ls, ChunkedTrailerLines clientChoices ah ls → ∀ l ∈ ls, startsWs l = false := by
  have hS : StrictClient clientChoices := clientChoices_strict
  refine ⟨hS, okInput_reads, ?_⟩
  intro start fls ah hsplit
  have e := (headOf_complete_iff _ hS.lf false okInput start fls ah).mpr hsplit.1
  rw [okInput_head] at e
  injection e with _ hf ha
  subst hf ha
  refine ⟨by decide, fun ls hl => ?_⟩
  obtain ⟨d, sect, rest, ⟨parts, chunks, lastRaw, lastLine, exts, he, -⟩, -⟩ :=
    (ChunkedFacts.ctl_framed hS.toStrictLines).mp hl
  have hcr : bCR ∈ str "hi" := by
    rw [he]
    simp [CRLF]
  exact absurd hcr (by decide)

/-- A response with an obs-fold in field `X`. -/
def foldInput : Bytes := str "HTTP/1.1 200 OK\r\nX: a\r\n b\r\nContent-Length: 0\r\n\r\n"

/-- Its field section with the obs-fold replaced by `k` SP. -/
def foldFields (k : Nat) : List Field :=
  [⟨str "X", str "a" ++ List.replicate k bSP ++ str "b"⟩, ⟨str "Content-Length", str "0"⟩]

def foldResponse (k : Nat) : Response :=
  ⟨http11, 200, str "OK", foldFields k, [], respCodingsOf (.length 0), []⟩

theorem foldInput_head :
    headOf clientChoices false foldInput =
      .complete (str "HTTP/1.1 200 OK") [str "X: a", str " b", str "Content-Length: 0"] [] := by
  rfl

/-- RFC 9112 5.2: the obs-fold replaced by one SP, or by two. -/
theorem foldInput_section (k : Nat) (hk : k = 1 ∨ k = 2) :
    RecvFieldSection clientChoices true true [str "X: a", str " b", str "Content-Length: 0"]
      (foldFields k) := by
  refine (recvFieldSection_lines _ clientChoices_strict.toStrictLines true true _ _).mpr
    ⟨by decide, [joinFold (str "X: a") [str " b"] [k], str "Content-Length: 0"], ?_, ?_⟩
  · refine Unfold.line (conts := [str " b"]) (rest := [str "Content-Length: 0"]) (ks := [k])
      (by decide) (by decide) (by intro r hr; cases hr; decide) (Or.inl rfl) rfl
      (by simp; omega) ?_
    exact Unfold.line (conts := []) (rest := []) (ks := []) (by decide) rfl
      (by intro r hr; cases hr) (Or.inr rfl) rfl rfl Unfold.nil
  · rcases hk with rfl | rfl <;> rfl

theorem foldInput_reads (k : Nat) (hk : k = 1 ∨ k = 2) :
    RecvResponse clientChoices (str "GET") foldInput .open (foldResponse k) (.next []) := by
  have h := recvResponse_length clientChoices_strict (method := str "GET")
    (body := []) (rest := []) foldInput_head (by decide) (sl := okStatus) rfl
    (foldInput_section k hk) (by rcases hk with rfl | rfl <;> rfl) rfl rfl (by decide)
    (by rcases hk with rfl | rfl <;> rfl)
  exact h

/-- RFC 9112 5.2: "MUST replace each received obs-fold with one or more SP
octets". The number is the recipient's, so the same octets have two readings
under the strict client choices; `recvResponse_unique` needs its premise that
no field line starts with whitespace. -/
theorem recvResponse_fold_two_readings :
    RecvResponse clientChoices (str "GET") foldInput .open (foldResponse 1) (.next []) ∧
      RecvResponse clientChoices (str "GET") foldInput .open (foldResponse 2) (.next []) ∧
      foldResponse 1 ≠ foldResponse 2 :=
  ⟨foldInput_reads 1 (Or.inl rfl), foldInput_reads 2 (Or.inr rfl), by decide⟩

end Http1Spec.Properties
