import Http1Decode

namespace Http1Spec.Ref

set_option autoImplicit false

namespace DecodeFacts

open HeadFacts ServerOkFacts ServerFacts ChunkedFacts

theorem acceptedHead_some {lim : Limits} {ch : Choices} {w : Bytes} {rl : RequestLine}
    {fs : List Field} {kind : BodyKind} {ah : Bytes}
    (h : acceptedHead lim ch w = some (rl, fs, kind, ah)) :
    ∃ start fls, headOf ch true w = .complete start fls ah ∧
      decodeHead start fls = some (rl, fs) ∧ framingF ch ⟨true, [], 0, fs⟩ = .ok kind ∧
      headMandatoryB lim ch w start fls rl fs = true ∧ headOptionalB lim ch rl fs kind = false := by
  unfold acceptedHead at h
  split at h
  next start fls ah' hc =>
    split at h
    next rl' fs' hd =>
      split at h
      next kind' hf =>
        split at h
        next hb =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
          exact ⟨start, fls, hc, hd, hf, hb.1, hb.2⟩
        next => cases h
      next => cases h
    next => cases h
  all_goals cases h

/-- The request kinds: a request's body is empty, Content-Length or chunked. -/
theorem request_kind {ch : Choices} (hS : StrictServer ch) {fs : List Field} {kind : BodyKind}
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind) :
    (∃ o, kind = .chunked o) ∨ (∃ n, kind = .length n) ∨ kind = .none :=
  (framing_request hS.repeated ((framingF_iff _ _ _).mpr hf.symm)).1

/-- The body a server's reader ends, in the spec's terms (`ReadBody`, for any
state of the connection), within its limits. -/
theorem body_done {lim : Limits} {ch : Choices} (hS : StrictServer ch) {fs : List Field}
    {kind : BodyKind} (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hlen : ∀ n, kind = .length n → n ≤ ch.maxContent) {ah c rest : Bytes} {ts : List Field}
    (hb : bodyRun true (serverBody lim ch) kind ah = .done c ts rest) :
    ∃ tlen, (∀ conn, ReadBody ch ch.foldAllowed conn kind ah c ts (some rest) tlen) ∧
      c.length ≤ ch.maxContent ∧ tlen ≤ lim.maxTrailer ∧
      ∀ others, kind = .chunked others → ∃ tlines, ChunkedTrailerLines ch ah tlines ∧
        parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ lim.maxFieldLine := by
  rcases request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
  · obtain ⟨cb, tlen, hrc, rfl, rfl, hcl, htl, hlines⟩ :=
      (chunkedRun_server_done_iff hS.toStrictLines (serverBody lim ch) ah c rest ts).mp hb
    obtain ⟨sect, tl, hfr, hl, hfs, _⟩ := recv_framed hS.toStrictLines hrc
    have hctl : ChunkedTrailerLines ch ah tl := (ctl_framed hS.toStrictLines).mpr ⟨_, sect, rest, hfr, hl⟩
    refine ⟨tlen, fun conn => ?_, hcl, htl, fun others _ => ⟨tl, hctl,
      (recvFieldSection_strict_iff ch hS.toStrictLines false tl _).mp hfs, hlines tl hctl⟩⟩
    rw [foldAllowed_false hS]
    exact ReadBody.chunked hrc
  · rw [show bodyRun true (serverBody lim ch) (.length n) ah =
        if n ≤ ah.length then .done (ah.take n) [] (ah.drop n) else .more ah from rfl] at hb
    split at hb
    next hn =>
      simp only [ChunkRun.done.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      refine ⟨0, fun conn => ?_, ?_, Nat.zero_le _, fun _ h => by cases h⟩
      · have e : ah = ah.take n ++ ah.drop n := (List.take_append_drop n ah).symm
        conv => arg 5; rw [e]
        exact ReadBody.length (by rw [List.length_take]; omega)
      · rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (hlen n rfl)
    next => cases hb
  · rw [show bodyRun true (serverBody lim ch) .none ah = .done [] [] ah from rfl] at hb
    simp only [ChunkRun.done.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact ⟨0, fun _ => ReadBody.none, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩

/-- The connection a trusted gateway forwards: no request is misdirected on it
(RFC 9110 7.4). `recvRequest_passed` does not read it. -/
def gatewayCtx : TargetContext :=
  { fixedScheme := none, secured := false, defaultAuthority := none, trustedGateway := true }

/-- A request a strict server reads to its end is a request the spec receives,
and none of the optional errors the server raises applies to it. -/
theorem readRequest_recv {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    (tctx : TargetContext) (conn : ConnEnd) {w : Bytes} {h : Request} {c rest : Bytes}
    {ts : List Field} (hr : readRequest lim ch w = some (h, .done c ts rest)) :
    RecvRequest lim ch w conn { h with content := c, trailers := ts } rest
        (closeRequired ch h.version h.headers) ∧
      ∀ e ∈ serverOptional, ¬ RequestErrorAt lim ch isChunked tctx w conn e := by
  unfold readRequest at hr
  cases ha : acceptedHead lim ch w with
  | none => rw [ha] at hr; cases hr
  | some x =>
    obtain ⟨rl, fs, kind, ah⟩ := x
    rw [ha] at hr
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, hb⟩ := hr
    obtain ⟨start, fls, hc, hd, hf, hm, ho⟩ := acceptedHead_some ha
    -- the checks, one by one
    simp only [headMandatoryB, Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hm
    simp only [headOptionalB, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
      bne_eq_false_iff_eq, Bool.not_eq_false'] at ho
    obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ho
    have hlen : ∀ n, kind = .length n → n ≤ ch.maxContent := by
      intro n hk
      subst hk
      simpa using o7
    obtain ⟨tlen, hrb, hcl, htl, hch⟩ := body_done hS hf hlen hb
    have hP : Passed lim ch gatewayCtx (headerTooLargeB lim ch w) start fls rl fs kind :=
      { target := h1, ws := h2, fold := h3, decode := hd, host := h4, framing := hf, large := h5,
        connect := fun hh p ht => by rw [ht] at h6; exact h6,
        http := fun a ht => by rw [ht] at h6; exact h6,
        misdirected := by simp [misdirectedB, gatewayCtx] }
    refine ⟨recvRequest_passed hS hc hP conn (hrb conn) htl hch, ?_⟩
    have hdec := decodes_intro hS hc hd
    intro e he
    simp only [serverOptional, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rintro ⟨_, hall⟩
      have hsplit : HeadSplit ch true (w ++ []) start fls ah := by
        rw [List.append_nil]
        exact ⟨headSplitAny_of_complete hS hc, start_ne_nil hS (words_of_decode hS hd)⟩
      have := hall [] start fls ah rl.method rl.target.render rl.version hsplit
        (words_of_decode hS hd)
      omega
    · rintro ⟨rl', fs', ah', hd', hv⟩
      obtain ⟨rfl, -, -⟩ := decodes_inj hS hc hd hd'
      exact hv o2
    · rintro ⟨rl', fs', ah', u, a, ui, hd', ht, hhttp, hau, hui⟩
      obtain ⟨rfl, -, -⟩ := decodes_inj hS hc hd hd'
      rw [ht] at o3
      simp [targetUserinfoB, hhttp, hau, hui] at o3
    · rintro ⟨rl', fs', ah', hd', hp⟩
      obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
      rw [← chunkedHasParamsB_iff, o4] at hp
      cases hp
    · rintro ⟨rl', fs', ah', hd', hp⟩
      obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
      rw [← compressionHasParamsB_iff, o5] at hp
      cases hp
    · rintro ⟨rl', fs', ah', k, hd', hfk, tc, htc, hu⟩
      obtain ⟨-, rfl, -⟩ := decodes_inj hS hc hd hd'
      rw [framingF_iff, hf] at hfk
      cases hfk
      have := List.all_eq_true.mp o6 tc htc
      rw [hu] at this
      cases this
    · rintro ⟨rl', fs', ah', k, hd', hfk, _, hall⟩
      obtain ⟨-, rfl, rfl⟩ := decodes_inj hS hc hd hd'
      rw [framingF_iff, hf] at hfk
      cases hfk
      have := hall [] c ts rest tlen (by rw [List.append_nil]; exact hrb .open)
      omega

/-- A line that parses as a field line has no whitespace before its colon. -/
theorem wsColon_of_parse {l : Bytes} {f : Field} (hp : parseFieldLine l = some f) :
    wsColonLine l = false := by
  unfold parseFieldLine at hp
  unfold wsColonLine
  cases hd : l.dropWhile isTchar with
  | nil => simp [hd] at hp
  | cons x r =>
    rw [hd] at hp
    simp only at hp
    by_cases hx : x = bColon
    · subst hx
      have : isWsp bColon = false := by decide
      simp [this]
    · have : (x == bColon) = false := by simpa using hx
      simp [this] at hp

theorem wsColon_strict : ∀ {fls : List Bytes} {fs : List Field}, parseFieldsStrict fls = some fs →
    fls.any wsColonLine = false
  | [], _, _ => rfl
  | l :: ls, fs, hp => by
    simp only [parseFieldsStrict] at hp
    cases hl : parsePlainLine l with
    | none => rw [hl] at hp; cases hp
    | some f =>
      rw [hl] at hp
      cases hr : parseFieldsStrict ls with
      | none => rw [hr] at hp; cases hp
      | some fs' =>
        have h1 : parseFieldLine l = some f := by
          unfold parsePlainLine at hl
          split at hl
          · cases hl
          · exact hl
        simp only [List.any_cons, wsColon_of_parse h1, Bool.false_or]
        exact wsColon_strict hr

/-- The octets after the start-line of a complete head: its field lines, the
empty line, and what follows. -/
theorem headFieldBytes_complete {ch : Choices} {w start : Bytes} {fls : List Bytes} {ah : Bytes}
    (hc : headOf ch true w = .complete start fls ah) :
    headFieldBytes ch w = joinLines fls ++ bCR :: bLF :: ah := by
  rw [headFieldBytes_eq]
  rw [headOf_server] at hc
  obtain ⟨hst, _, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hc
  rw [hD]
  exact afterLF_crlf _ hst

theorem recvChunked_append {ch : Choices} {f : Bool} {s rest : Bytes} {cb : ChunkedBody}
    {tlen : Nat} (h : RecvChunked ch f s cb rest tlen) (ext : Bytes) :
    RecvChunked ch f (s ++ ext) cb (rest ++ ext) tlen := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨parts, lastRaw, lastLine, tsect, tlines, endT, by rw [he]; simp, h1, h2, h3, h4, h5, h6,
    h7, h8⟩

/-- A request the spec receives, with none of the optional errors the server
raises, is the request a strict server reads to its end. -/
theorem readRequest_of_recv {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    (tctx : TargetContext) (conn : ConnEnd) {w : Bytes} {req : Request} {rest : Bytes} {mc : Prop}
    (hR : RecvRequest lim ch w conn req rest mc)
    (hopt : ∀ e ∈ serverOptional, ¬ RequestErrorAt lim ch isChunked tctx w conn e) :
    ∃ h, readRequest lim ch w = some (h, .done req.content req.trailers rest) ∧
      req = { h with content := req.content, trailers := req.trailers } := by
  obtain ⟨m0, tg0, v0, hdrs, content, cods, trs, hi0⟩ := req
  obtain ⟨start, fls, ah, rl, kind, tlen, hsplit, hrl, ⟨kept, logical, hfs, hwithin⟩, hm, htg, hv,
    hhi, htarget, hheader, hhost, hconn, hhttp, hfr, hrb, hcod, htl, hch, _⟩ := hR
  simp only at hm htg hv hhi hcod hfs hhost hfr hrb hch ⊢
  subst hm htg hv hhi hcod
  have hc : headOf ch true w = .complete start fls ah :=
    (headOf_complete_iff ch hS.lf true w start fls ah).mpr hsplit.1
  rw [foldAllowed_false hS] at hfs hrb hch
  obtain ⟨hk, hlg, hps⟩ := (parseFieldsStrict_iff ch hS.toStrictLines true fls kept logical _).mp hfs
  subst kept
  subst logical
  have hpr := (recvRequestLine_iff ch hS.cr hS.lenient _ _).mp hrl
  have hd : decodeHead start fls = some (rl, hdrs) := (decodeHead_some _ _ _ _).mpr ⟨hpr, hps⟩
  have hf : framingF ch ⟨true, [], 0, hdrs⟩ = .ok kind := ((framingF_iff _ _ _).mp hfr).symm
  have hdec := decodes_intro hS hc hd
  have hw := words_of_decode hS hd
  have hws : Words start rl.method rl.target.render rl.version :=
    (words_iff _ _ _ _).mp ((recvRequestWords_iff ch hS.cr hS.lenient _ _ _ _).mp hw)
  have hrbo : ∀ cn, ReadBody ch ch.foldAllowed cn kind ah content trs (some rest) tlen := by
    intro cn
    rw [foldAllowed_false hS]
    rcases request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
    · obtain ⟨cb, r, hrc, h1, h2, h3⟩ := readBody_chunked_inv hrb
      cases h3
      rw [h1, h2]
      exact ReadBody.chunked hrc
    · obtain ⟨r, he, hl, h3⟩ := readBody_length_inv hrb
      cases h3
      have hrb2 := hrb
      generalize hk : BodyKind.length n = k at hrb2
      cases hrb2 with
      | length _ => cases hk; exact ReadBody.length hl
      | _ => cases hk
    · have hrb2 := hrb
      generalize hk : BodyKind.none = k at hrb2
      cases hrb2 with
      | none => exact ReadBody.none
      | _ => cases hk
  -- the mandatory checks
  have h1 : targetLongB lim.maxTarget start = false := by
    cases hb : targetLongB lim.maxTarget start with
    | false => rfl
    | true =>
      obtain ⟨m, t, v, hw', ht⟩ := (targetLongB_iff _ _).mp hb
      obtain ⟨-, het⟩ := words_unique hws hw'
      rw [het] at ht
      omega
  have h2 : (!start.isEmpty && fls.any wsColonLine) = false := by
    rw [wsColon_strict hps, Bool.and_false]
  have h3 : (!start.isEmpty && hasFoldB fls) = false := by
    unfold hasFoldB
    rw [hasFoldGo_plain fls false (fun l hm => (strict_lines hps l hm).2)]
    simp
  have h4 : hostOkB rl.version hdrs = true := (hostOkB_iff _ _).mpr hhost
  have hle : ∀ l ∈ fls, l.length ≤ lim.maxFieldLine :=
    fun l hm => hwithin l (List.mem_append_left _ hm)
  have h5 : headerTooLargeB lim ch w = false := by
    cases hb : headerTooLargeB lim ch w with
    | false => rfl
    | true =>
      rcases (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl w).mp hb with
        hp | hp | ⟨s', f', r', hsa, _, hall⟩
      · rw [headPart_length_iff ch hS.lf, headSectionLen_complete hc] at hp
        omega
      · rw [← fieldLineTooLongB_iff ch hS.lf hS.cr, headFieldBytes_complete hc] at hp
        have hg : GoodLines fls :=
          ((scanHead_complete_iff _ _ _ _).mp (by rw [← headOf_server]; exact hc)).2.1
        unfold fieldLineTooLongB at hp
        rw [tooLongGo_lines _ (fun f s => tooLongGo_end _ f s ah) fls _ false hg
          (fun l hm => (strict_lines hps l hm).1) hle] at hp
        cases hp
      · obtain ⟨-, hff, -⟩ := headSplitAny_complete hS hc hsa
        subst f'
        rw [foldAllowed_false hS] at hall
        exact (hall fls fls hdrs
          ((parseFieldsStrict_iff ch hS.toStrictLines true fls fls fls _).mpr ⟨rfl, rfl, hps⟩)
          hwithin).elim
  have h6 : (match rl.target with
      | .authority _ p => connectPortValidB p
      | .absolute u => httpHostOkB u
      | _ => true) = true := by
    cases ht : rl.target with
    | authority hh p => exact (connectPortValidB_iff p).mpr (hconn hh p ht)
    | absolute u => exact (httpHostOkB_iff u).mpr (hhttp u ht)
    | origin _ _ => rfl
    | asterisk => rfl
  -- the optional errors
  have o1 : ¬ rl.method.length > lim.maxMethod := by
    intro hgt
    refine hopt .methodTooLong (by simp [serverOptional]) ⟨⟨[], start, fls, ah, rl.method,
      rl.target.render, rl.version, by rw [List.append_nil]; exact hsplit, hw⟩, ?_⟩
    intro ext s' f' r' m t v hsp hw'
    have hc' := headOf_complete_append ch true w ext start fls ah hc
    obtain ⟨hss, -, -⟩ := headSplitAny_complete hS hc' hsp.1
    subst hss
    have hws' : Words s' m t v :=
      (words_iff _ _ _ _).mp ((recvRequestWords_iff ch hS.cr hS.lenient _ _ _ _).mp hw')
    obtain ⟨hmm, -⟩ := words_unique hws hws'
    rw [hmm]
    exact hgt
  have o2 : rl.version.major = 1 := by
    apply Classical.byContradiction
    intro hne
    exact hopt .versionNotSupported (by simp [serverOptional]) ⟨rl, hdrs, ah, hdec, hne⟩
  have o3 : targetUserinfoB rl.target = false := by
    cases hb : targetUserinfoB rl.target with
    | false => rfl
    | true =>
      obtain ⟨u, a, ui, ht, hh, ha, hu⟩ := userinfo_of hb
      exact absurd ⟨rl, hdrs, ah, u, a, ui, hdec, ht, hh, ha, hu⟩
        (hopt .userinfo (by simp [serverOptional]))
  have o4 : chunkedHasParamsB hdrs = false := by
    cases hb : chunkedHasParamsB hdrs with
    | false => rfl
    | true =>
      exact absurd ⟨rl, hdrs, ah, hdec, (chunkedHasParamsB_iff _).mp hb⟩
        (hopt .chunkedParams (by simp [serverOptional]))
  have o5 : compressionHasParamsB hdrs = false := by
    cases hb : compressionHasParamsB hdrs with
    | false => rfl
    | true =>
      exact absurd ⟨rl, hdrs, ah, hdec, (compressionHasParamsB_iff _).mp hb⟩
        (hopt .compressionParams (by simp [serverOptional]))
  have o6 : (codingsOf kind).all isChunked = true := by
    rw [List.all_eq_true]
    intro tc htc
    apply Classical.byContradiction
    intro hu
    exact hopt .unknownCoding (by simp [serverOptional])
      ⟨rl, hdrs, ah, kind, hdec, hfr, tc, htc, by simpa using hu⟩
  -- the content is within the server's limit
  have hcl : content.length ≤ ch.maxContent := by
    apply Classical.byContradiction
    intro hgt
    refine hopt .contentTooLarge (by simp [serverOptional])
      ⟨rl, hdrs, ah, kind, hdec, hfr, ⟨[], content, trs, rest, tlen, by
        rw [List.append_nil]; exact hrbo .open⟩, ?_⟩
    intro ext c' t' r' tl' hrb'
    rcases request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
    · obtain ⟨cb, r, hrc, e1, -, e3⟩ := readBody_chunked_inv hrb
      cases e3
      obtain ⟨cb', r'', hrc', e1', -, -⟩ := readBody_chunked_inv hrb'
      rw [foldAllowed_false hS] at hrc'
      have := (ChunkedFacts.recvChunked_unique hS.toStrictLines (recvChunked_append hrc ext) hrc').1
      rw [e1', ← this, ← e1]
      omega
    · obtain ⟨r, -, hl, -⟩ := readBody_length_inv hrb
      obtain ⟨r2, -, hl2, -⟩ := readBody_length_inv hrb'
      omega
    · have hrb2 := hrb
      generalize hk : BodyKind.none = k at hrb2
      cases hrb2 with
      | none => simp at hgt
      | _ => cases hk
  have o7 : ∀ n, kind = .length n → n ≤ ch.maxContent := by
    intro n hk
    subst hk
    obtain ⟨r, -, hl, -⟩ := readBody_length_inv hrb
    omega
  -- the body
  have hbody : bodyRun true (serverBody lim ch) kind ah = .done content trs rest := by
    rcases request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl
    · obtain ⟨cb, r, hrc, e1, e2, e3⟩ := readBody_chunked_inv hrb
      cases e3
      show chunkedRun true (serverBody lim ch) ah = _
      refine (chunkedRun_server_done_iff hS.toStrictLines _ _ _ _ _).mpr
        ⟨cb, tlen, hrc, e1.symm, e2.symm, hcl, htl, ?_⟩
      intro tl' htl'
      obtain ⟨tl, kept, logical, hctl, hrf, hwl⟩ := hch o rfl
      obtain ⟨hk, hlg, -⟩ :=
        (parseFieldsStrict_iff ch hS.toStrictLines false tl kept logical _).mp hrf
      subst kept
      subst logical
      rw [← Http1Spec.Properties.trailerLines_unique hS.toStrictLines hctl htl']
      exact fun l hm => hwl l (List.mem_append_left _ hm)
    · obtain ⟨r, he, hl, h3⟩ := readBody_length_inv hrb
      cases h3
      have hrb2 := hrb
      generalize hk : BodyKind.length n = k at hrb2
      cases hrb2 with
      | length _ =>
        cases hk
        rw [he]
        show (if n ≤ (content ++ rest).length then _ else _) = _
        rw [ite_eq_left_iff.mpr (fun hn => absurd (by simp [hl]) hn)]
        simp [← hl]
      | _ => cases hk
    · have hrb2 := hrb
      generalize hk : BodyKind.none = k at hrb2
      cases hrb2 with
      | none => rfl
      | _ => cases hk
  have ha : acceptedHead lim ch w = some (rl, hdrs, kind, ah) := by
    unfold acceptedHead
    rw [hc]
    simp only [hd, hf]
    have hmand : headMandatoryB lim ch w start fls rl hdrs = true := by
      simp only [headMandatoryB, h1, h2, h3, h4, h5, Bool.not_false, Bool.and_true, Bool.true_and]
      exact h6
    have hopt' : headOptionalB lim ch rl hdrs kind = false := by
      simp only [headOptionalB, o3, o4, o5, o6, Bool.not_true, Bool.or_false,
        bne_eq_false_iff_eq, decide_eq_false_iff_not, Bool.or_eq_false_iff]
      refine ⟨⟨o1, o2⟩, ?_⟩
      cases hk : kind with
      | length n => simpa using o7 n hk
      | _ => rfl
    rw [hmand, hopt']
    rfl
  refine ⟨⟨rl.method, rl.target, rl.version, hdrs, [], codingsOf kind, [],
    hostInfoOf rl.target hdrs⟩, ?_, rfl⟩
  unfold readRequest
  rw [ha]
  simp only [Option.map_some]
  rw [hbody]

/-- A strict server reads a request to its end exactly where the spec receives
one (`RecvRequest`) and none of the optional errors the server raises applies
(`serverOptional`, each as `RequestErrorAt` gives it). -/
theorem readRequest_done_iff {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    (tctx : TargetContext) (conn : ConnEnd) (w : Bytes) (req : Request) (rest : Bytes) :
    (∃ h, readRequest lim ch w = some (h, .done req.content req.trailers rest) ∧
        req = { h with content := req.content, trailers := req.trailers }) ↔
      RecvRequest lim ch w conn req rest (closeRequired ch req.version req.headers) ∧
        ∀ e ∈ serverOptional, ¬ RequestErrorAt lim ch isChunked tctx w conn e := by
  constructor
  · rintro ⟨h, hr, he⟩
    have := readRequest_recv hS tctx conn hr
    rw [← he] at this
    have hv : req.version = h.version := by rw [he]
    have hh : req.headers = h.headers := by rw [he]
    rw [hv, hh]
    exact this
  · rintro ⟨hR, hopt⟩
    exact readRequest_of_recv hS tctx conn hR hopt

theorem readResponse_some {ch : Choices} {b : BodyLimits} {method w : Bytes} {r : Response}
    {kind : BodyKind} {run : ChunkRun} (h : readResponse ch b method w = some (r, kind, run)) :
    ∃ start fls ah sl fs, headOf ch false w = .complete start fls ah ∧
      parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs ∧
      framingF ch ⟨false, method, sl.code, fs⟩ = .ok kind ∧
      r = ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩ ∧
      run = bodyRun false b kind ah := by
  unfold readResponse at h
  split at h
  next start fls ah hc =>
    split at h
    next sl fs hs hf =>
      split at h
      next kind' hk =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨start, fls, ah, sl, fs, hc, hs, hf, hk, rfl, rfl⟩
      next => cases h
    next => cases h
  all_goals cases h

/-- What follows a response, in the spec's words (the last clause of
`RecvResponse`). -/
theorem responseAfter_spec (ch : Choices) (r : Response) (kind : BodyKind) (rest : Option Bytes) :
    (if r.version = http10 ∧ countOf r.headers (str "Transfer-Encoding") > 0 then
      responseAfter ch r kind rest = .close
     else match kind, rest with
     | .tunnel, some x => responseAfter ch r kind rest = .tunnel x
     | .switched, some x => responseAfter ch r kind rest = .switched x
     | _, none => responseAfter ch r kind rest = .close
     | _, some x =>
        let keep := persists ch r.version r.headers ∧
          ¬ (r.version = http10 ∧ countOf r.headers (str "Transfer-Encoding") > 0)
        (keep → responseAfter ch r kind rest = .next x) ∧
          (¬ keep → responseAfter ch r kind rest = .close)) := by
  unfold responseAfter
  by_cases hf : r.version = http10 ∧ countOf r.headers (str "Transfer-Encoding") > 0
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hf hn)]
    have : (r.version == http10 && decide (countOf r.headers (str "Transfer-Encoding") > 0)) = true := by
      simp [hf.1, hf.2]
    rw [this]
    rfl
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hf)]
    have : (r.version == http10 && decide (countOf r.headers (str "Transfer-Encoding") > 0)) = false := by
      simpa [Bool.and_eq_false_iff, not_and] using fun h1 => fun h2 => hf ⟨h1, h2⟩
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    cases kind <;> cases rest <;> simp [persistsB_iff, hf]

/-- A response a strict client reads to its end is a response the spec
receives, with what follows it. -/
theorem readResponse_recv {ch : Choices} (hC : StrictClient ch) {b : BodyLimits} (conn : ConnEnd)
    {method w : Bytes} {r : Response} {kind : BodyKind} {c rest : Bytes} {ts : List Field}
    (hr : readResponse ch b method w = some (r, kind, .done c ts rest)) :
    RecvResponse ch method w conn { r with content := c, trailers := ts }
      (responseAfter ch r kind (some rest)) := by
  obtain ⟨start, fls, ah, sl, fs, hc, hs, hf, hk, rfl, hb⟩ := readResponse_some hr
  have hsplit : HeadSplitAny ch false w start fls ah := (headOf_complete_iff ch hC.lf false w start fls ah).mp hc
  have hne : start ≠ [] := by
    intro e
    rw [e] at hs
    cases hs
  have hrb : ∃ tlen, ReadBody ch true conn kind ah c ts (some rest) tlen := by
    cases kind with
    | length n =>
      rw [show bodyRun false b (.length n) ah =
        if n ≤ ah.length then .done (ah.take n) [] (ah.drop n) else .more ah from rfl] at hb
      split at hb
      next hn =>
        simp only [ChunkRun.done.injEq] at hb
        obtain ⟨h1, h2, h3⟩ := hb
        subst c ts rest
        refine ⟨0, ?_⟩
        have e : ah = ah.take n ++ ah.drop n := (List.take_append_drop n ah).symm
        conv => arg 5; rw [e]
        exact ReadBody.length (by rw [List.length_take]; omega)
      next => cases hb
    | chunked o =>
      obtain ⟨cb, tlen, hrc, h1, h2⟩ := chunkedRun_client_done hC.toStrictLines hb.symm
      refine ⟨tlen, ?_⟩
      rw [← h1, ← h2]
      exact ReadBody.chunked hrc
    | none =>
      cases hb
      exact ⟨0, ReadBody.none⟩
    | tunnel =>
      cases hb
      exact ⟨0, ReadBody.tunnel⟩
    | switched =>
      cases hb
      exact ⟨0, ReadBody.switched⟩
    | untilClose _ => cases hb
    | untilCloseOpaque => cases hb
  refine ⟨start, fls, ah, sl, kind, some rest, ⟨hsplit, hne⟩,
    (recvStatusLine_iff ch hC.cr hC.lenient _ _).mpr hs,
    parseFieldsFold_sound ch hC.toStrictLines true fls fs hf, rfl, rfl, rfl,
    (framingF_iff _ _ _).mpr hk.symm, hrb, rfl, ?_⟩
  exact responseAfter_spec ch ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩
    kind (some rest)

/-- A body read to the close: a client reads it to its end once the connection
closed with no error (RFC 9112 6.3 items 4 and 8; RFC 9112 8, 9.8). -/
theorem readResponse_recv_closed {ch : Choices} (hC : StrictClient ch) {b : BodyLimits}
    {method w : Bytes} {r : Response} {kind : BodyKind} {c : Bytes}
    (hr : readResponse ch b method w = some (r, kind, .more c)) (hk : toClose kind = true) :
    RecvResponse ch method w .closed { r with content := c } (responseAfter ch r kind none) := by
  obtain ⟨start, fls, ah, sl, fs, hc, hs, hf, hkk, rfl, hb⟩ := readResponse_some hr
  have hsplit : HeadSplitAny ch false w start fls ah := (headOf_complete_iff ch hC.lf false w start fls ah).mp hc
  have hne : start ≠ [] := by
    intro e
    rw [e] at hs
    cases hs
  have hrb : ReadBody ch true .closed kind ah c [] none 0 := by
    cases kind with
    | untilClose tcs =>
      cases hb
      exact ReadBody.untilClose rfl
    | untilCloseOpaque =>
      cases hb
      exact ReadBody.untilCloseOpaque rfl
    | _ => simp [toClose] at hk
  refine ⟨start, fls, ah, sl, kind, none, ⟨hsplit, hne⟩,
    (recvStatusLine_iff ch hC.cr hC.lenient _ _).mpr hs,
    parseFieldsFold_sound ch hC.toStrictLines true fls fs hf, rfl, rfl, rfl,
    (framingF_iff _ _ _).mpr hkk.symm, ⟨0, hrb⟩, rfl, ?_⟩
  exact responseAfter_spec ch ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩
    kind none

/-- The body read depends on the framing's shape only, not on the coding
parameters. -/
theorem bodyRun_shape (server : Bool) (b : BodyLimits) {k k' : BodyKind}
    (h : ClientFacts.kindShape k = ClientFacts.kindShape k') (s : Bytes) :
    bodyRun server b k s = bodyRun server b k' s := by
  cases k <;> cases k' <;> simp [ClientFacts.kindShape] at h <;> first | rfl | (subst h; rfl)

/-- Where the spec receives a response, a chunked body's content within what
the client can count and its trailer section within the client's limits, a
strict client reads a response there: a decoding of the
same head (fields equal up to the SP each obs-fold became), with the same
content, read to its end, or read until the close once the connection
closed. -/
theorem readResponse_of_recv {ch : Choices} (hC : StrictClient ch) (b : BodyLimits)
    {conn : ConnEnd} {method w : Bytes} {resp : Response} {after : After}
    (hR : RecvResponse ch method w conn resp after)
    (hch : ∀ o, Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok (.chunked o)) →
      resp.content.length ≤ b.maxContent ∧
      ∀ start fls ah, HeadSplit ch false w start fls ah → ¬ ∃ part,
        ChunkedTrailerPart ch ah part ∧
          (part.length > b.maxTrailer ∨ FieldLineTooLong ch b.maxFieldLine part)) :
    ∃ r kind run, readResponse ch b method w = some (r, kind, run) ∧
      ClientFacts.FoldAgree resp.headers r.headers ∧ r.version = resp.version ∧ r.status = resp.status ∧
      r.reason = resp.reason ∧
      ((∃ ts rest, run = .done resp.content ts rest) ∨
        (conn = .closed ∧ toClose kind = true ∧ run = .more resp.content)) := by
  obtain ⟨v0, st0, re0, hdrs, content, cods, trs⟩ := resp
  obtain ⟨start, fls, ah, sl, kind0, next, hsplit, hsl, hfs, hv, hst, hre, hfr, ⟨tlen, hrb⟩,
    _, _⟩ := hR
  simp only at hfs hv hst hre hfr hrb ⊢
  have hc : headOf ch false w = .complete start fls ah :=
    (headOf_complete_iff ch hC.lf false w start fls ah).mpr hsplit.1
  have hs := (recvStatusLine_iff ch hC.cr hC.lenient _ _).mp hsl
  obtain ⟨fs0, h0, _⟩ := parseFieldsFold_complete ch hC.toStrictLines true fls _ hfs
  have hagree := ClientFacts.recvFieldSection_agree ch hC.toStrictLines fls _ fs0 hfs
    (parseFieldsFold_sound ch hC.toStrictLines true fls fs0 h0)
  have hshape := ClientFacts.framingF_shape ch method sl.code hagree
  have hf0 : framingF ch ⟨false, method, sl.code, hdrs⟩ = .ok kind0 :=
    ((framingF_iff _ _ _).mp hfr).symm
  rw [hf0] at hshape
  cases hk : framingF ch ⟨false, method, sl.code, fs0⟩ with
  | error e => rw [hk] at hshape; cases hshape
  | ok kind =>
    rw [hk] at hshape
    simp only [ClientFacts.resShape, Except.ok.injEq] at hshape
    refine ⟨⟨sl.version, sl.code, sl.reason, fs0, [], respCodingsOf kind, []⟩, kind,
      bodyRun false b kind ah, ?_, hagree, hv.symm, hst.symm, hre.symm, ?_⟩
    · unfold readResponse
      rw [hc]
      simp only [hs, h0, hk]
    · rw [← bodyRun_shape false b hshape]
      cases kind0 with
      | length n =>
        obtain ⟨rest, he, hl, -⟩ := readBody_length_inv hrb
        refine Or.inl ⟨[], rest, ?_⟩
        rw [show bodyRun false b (.length n) ah =
          if n ≤ ah.length then .done (ah.take n) [] (ah.drop n) else .more ah from rfl, he,
          ite_eq_left_iff.mpr (fun hn => absurd (by simp [hl]) hn)]
        simp [← hl]
      | chunked o =>
        obtain ⟨cb, rest, hrc, e1, -, -⟩ := readBody_chunked_inv hrb
        obtain ⟨hcount, hno⟩ := hch o (by rw [hst]; exact hfr)
        obtain ⟨ts, hts⟩ := chunkedRun_client_of_recv hC.toStrictLines hrc
          (by rw [← e1]; exact hcount) (hno start fls ah hsplit)
        exact Or.inl ⟨ts, rest, by rw [e1]; exact hts⟩
      | none =>
        have hrb2 := hrb
        generalize hkk : BodyKind.none = k at hrb2
        cases hrb2 with
        | none => exact Or.inl ⟨[], ah, rfl⟩
        | _ => cases hkk
      | tunnel =>
        have hrb2 := hrb
        generalize hkk : BodyKind.tunnel = k at hrb2
        cases hrb2 with
        | tunnel => exact Or.inl ⟨[], ah, rfl⟩
        | _ => cases hkk
      | switched =>
        have hrb2 := hrb
        generalize hkk : BodyKind.switched = k at hrb2
        cases hrb2 with
        | switched => exact Or.inl ⟨[], ah, rfl⟩
        | _ => cases hkk
      | untilClose tcs =>
        have hrb2 := hrb
        generalize hkk : BodyKind.untilClose tcs = k at hrb2
        cases hrb2 with
        | untilClose hcl =>
          cases hkk
          refine Or.inr ⟨hcl, ?_, rfl⟩
          cases kind <;> simp [ClientFacts.kindShape] at hshape <;> rfl
        | _ => cases hkk
      | untilCloseOpaque =>
        have hrb2 := hrb
        generalize hkk : BodyKind.untilCloseOpaque = k at hrb2
        cases hrb2 with
        | untilCloseOpaque hcl =>
          refine Or.inr ⟨hcl, ?_, rfl⟩
          cases kind <;> simp [ClientFacts.kindShape] at hshape <;> rfl
        | _ => cases hkk

end DecodeFacts

end Http1Spec.Ref

#print axioms Http1Spec.Ref.DecodeFacts.readRequest_done_iff
#print axioms Http1Spec.Ref.ChunkedFacts.chunkedRun_client_of_recv
#print axioms Http1Spec.Ref.ChunkedFacts.chunkedRun_client_done

namespace Http1Spec.Ref.DecodeWitness

open Http1Spec Http1Spec.Ref

/-- Positive: the GET of the examples is read to its end, with no body. -/
theorem get_read :
    readRequest serverLimits serverChoices (str "GET / HTTP/1.1\r\nHost: a\r\n\r\n") =
      some (⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [],
        [], [], some (str "a")⟩, .done [] [] []) := by
  decide +kernel

/-- Negative: whitespace before the colon (RFC 9112 5.1): no head is accepted. -/
theorem wsColon_not_read :
    readRequest serverLimits serverChoices (str "GET / HTTP/1.1\r\nHost : a\r\n\r\n") = none := by
  decide +kernel

end Http1Spec.Ref.DecodeWitness
