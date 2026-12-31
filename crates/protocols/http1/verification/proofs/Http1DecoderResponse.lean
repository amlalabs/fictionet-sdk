import Http1DecoderResponse.Whole

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines Http1Rfc
open Http1Bridge (sb)
open Http1ChunkLine (specBytes)
open Http1DecoderRun (took contentOf Runs)
open Http1DecoderRequest (Entered TrailersRead specBytes_take specBytes_app specBytes_len)

set_option autoImplicit false

namespace Http1DecoderResponse

variable {HEAD LINES : Usize}

/-! ## A whole response delivered -/

/-- What follows a response, as the spec says it, for the decoder's stop `a`
with the octets `rest` after the response. -/
def afterOf (a : http1.head.After) (rest : Bytes) : After :=
  match a with
  | .Next => .next rest
  | .Tunnel => .tunnel rest
  | .Switched => .switched rest
  | .Close => .close

theorem afterOf_shape (ch : Choices) (r : Response) (kind : BodyKind) (rest : Bytes) :
    afterOf (Http1Bridge.Head.afterShape (responseAfter ch r kind (some rest))) rest =
      responseAfter ch r kind (some rest) := by
  unfold responseAfter
  split
  · rfl
  · cases kind <;> simp only <;> first | rfl | (split <;> rfl)

/-- The body limits the client reads a response with: all it can count, and
the trailer limits. -/
def clientBody (lim : Limits) : BodyLimits := ⟨2 ^ 64 - 1, lim.maxTrailer, lim.maxFieldLine⟩

/-- The response at the front of `w`, `resp` as the spec receives it, is
within the client's limits: its head within the octets the client takes for
one (a status-line as long as a request-line within the limits, its CRLF,
and a header section of `maxHeader` octets), the content of a body that does
not run to the close within what the client counts (a `u64`), and a chunked
body's trailer section within the trailer limit and the field-line limit. -/
def Within (lim : Limits) (ch : Choices) (method w : Bytes) (resp : Response) : Prop :=
  (∀ start fls ah, HeadSplit ch false w start fls ah →
    w.length - ah.length ≤ lim.maxStatusLine + lim.maxHeader + 2) ∧
  (∀ kind, Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok kind) →
    toClose kind = false → resp.content.length ≤ 2 ^ 64 - 1) ∧
  (∀ o, Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok (.chunked o)) →
    ∀ start fls ah, HeadSplit ch false w start fls ah → ¬ ∃ part, ChunkedTrailerPart ch ah part ∧
      (part.length > lim.maxTrailer ∨ FieldLineTooLong ch lim.maxFieldLine part))

/-- The decoder delivers the response `resp` over the stream `w`, ending at
`d'`, the connection ending as `conn`, with `after` following it: its first
answer that reports anything reports `ResponseHead`; the decoder then holds
`resp`'s version, status code, reason-phrase and field lines (`fields`,
`field`, `octets`), and its codings are those of its framing; the content
reported is `resp`'s content. Then either the last answer stops, with
`EndBody` and `resp`'s trailer fields held, or on the head with none, `after`
being its stop with the octets of `w` after those taken; or the head says
the body runs to the close, the connection closed, no answer stops, every
octet is taken, and `Decoder::end` closes the connection. -/
def Delivered (ch : Choices) (method : Bytes) (conn : ConnEnd)
    (outs : List (List U8 × Step × Decoder HEAD LINES)) (d' : Decoder HEAD LINES)
    (resp : Response) (after : After) (w : List U8) : Prop :=
  ∃ (i : Nat) (x : List U8) (o : Step) (s : Decoder HEAD LINES), outs[i]? = some (x, o, s) ∧
    o.event = some .ResponseHead ∧
    (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → o'.event = none ∧ o'.stop = none) ∧
    (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
      resp.version = ⟨s.response.version.major.val, s.response.version.minor.val⟩ ∧
      resp.status = s.response.status.val ∧
      resp.reason = ((bytes.val.take s.response.reason.end.val).drop
        s.response.reason.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
      resp.headers.length = s.fields.val ∧
      ∀ k (hk : k < resp.headers.length), ∃ row, s.rows.list.val[k]? = some row ∧
        (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
          (bytes.val.take row.name_end.val).drop row.start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].name ∧
        (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
          (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].value) ∧
    (∃ kind, framingF ch ⟨false, method, resp.status, resp.headers⟩ = .ok kind ∧
      resp.codings = respCodingsOf kind) ∧
    (outs.map fun a => match a.2.1.event with
      | some (.Content sp) => (a.1.drop sp.start.val).take (sp.end.val - sp.start.val)
      | _ => []).flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.content ∧
    ((∃ pre z oz sz a rest, outs = pre ++ [(z, oz, sz)] ∧ oz.stop = some a ∧
        ((oz.event = some .EndBody ∧ TrailersRead sz z resp.trailers) ∨
          (oz.event = some .ResponseHead ∧ resp.trailers = [])) ∧
        (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ++ rest =
            w.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
        after = afterOf a rest) ∨
      (conn = .closed ∧ s.response.kind = .UntilClose ∧ (∀ a ∈ outs, a.2.1.stop = none) ∧
        resp.trailers = [] ∧ after = .close ∧
        (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
            w.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
        ∃ d2, http1.decoder.Decoder.end d' =
          ok ({ consumed := 0#usize, event := none, stop := some .Close }, d2)))

/-- What the decoder holds of a response head, as `Delivered` reads it, is the
head `readResponse` reads. -/
theorem resp_head_part {ch : Choices} {bytes : Slice U8} {s : Decoder HEAD LINES}
    {sl : StatusLine} {fs : List Field} {kind : BodyKind} (resp : Response)
    (hRH : ResponseHeadReads ch bytes s.response s.rows.list.deref sl fs kind)
    (hfl : s.fields.val = fs.length) :
    (resp.version = ⟨s.response.version.major.val, s.response.version.minor.val⟩ ∧
      resp.status = s.response.status.val ∧
      resp.reason = ((bytes.val.take s.response.reason.end.val).drop
        s.response.reason.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
      resp.headers.length = s.fields.val ∧
      ∀ k (hk : k < resp.headers.length), ∃ row, s.rows.list.val[k]? = some row ∧
        (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
          (bytes.val.take row.name_end.val).drop row.start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].name ∧
        (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
          (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].value) ↔
    (resp.version = sl.version ∧ resp.status = sl.code ∧ resp.reason = sl.reason ∧
      resp.headers = fs) := by
  have hv := hRH.version
  have hst := hRH.status
  have hre := hRH.reason
  have hfs := hRH.fields
  unfold spanOctets at hre
  unfold Http1Bridge.Head.specVersion at hv
  have hrows : s.rows.list.deref.val = s.rows.list.val := by simp
  rw [hrows] at hfs
  have key : ∀ f g : Field, f.name = g.name → f.value = g.value → f = g := by
    intro f g h1 h2; cases f; cases g; simp_all
  constructor
  · rintro ⟨e1, e2, e3, e4, e5⟩
    refine ⟨by rw [e1, ← hv], by rw [e2, hst], by rw [e3, hre], ?_⟩
    have hlen : resp.headers.length = fs.length := by rw [e4, hfl]
    apply List.ext_getElem hlen
    intro k hk hk'
    obtain ⟨r1, hr1, n1, v1⟩ := e5 k hk
    obtain ⟨r2, hr2, n2, v2⟩ := hfs k hk'
    rw [hr1] at hr2
    simp only [Option.some.injEq] at hr2
    subst hr2
    rw [Http1DecoderRequest.seg_eq] at n2 v2
    exact key _ _ (n1.symm.trans n2) (v1.symm.trans v2)
  · rintro ⟨e1, e2, e3, rfl⟩
    refine ⟨by rw [e1, ← hv], by rw [e2, hst], by rw [e3, hre], by rw [hfl], fun k hk => ?_⟩
    obtain ⟨r, hr, n, v⟩ := hfs k hk
    rw [Http1DecoderRequest.seg_eq] at n v
    exact ⟨r, hr, n, v⟩

open Http1DecoderRequest (gathered_eq first_same gathered_quiet trailers_unique last_eq)
open Http1Spec.Ref.DecodeFacts

/-- The head the client reads is the one `readResponse` reads. -/
theorem clientHead_read {lim : Limits} {ch : Choices} {method w : Bytes} {sl : StatusLine}
    {fs : List Field} {kind : BodyKind} {ah : Bytes} (b : BodyLimits)
    (h : ClientHead lim ch method w sl fs kind ah) :
    readResponse ch b method w = some (respOf sl fs kind, kind, bodyRun false b kind ah) := by
  obtain ⟨start, fls, hc, hs, hf, hk, -, -⟩ := h
  unfold readResponse
  simp [hc, hs, hf, hk, respOf]

/-- A body the client reads to its end, not one that runs to the close, is
within what it counts; a chunked one within its trailer limits. -/
theorem body_within (lim : Limits) (ch : Choices) (hC : StrictClient ch) {kind : BodyKind}
    {ah c rest : Bytes} {ts : List Field} (hover : Http1Bridge.Head.overCountB kind = false)
    (hr : bodyRun false (clientBody lim) kind ah = .done c ts rest) :
    c.length ≤ 2 ^ 64 - 1 ∧ ∀ o, kind = .chunked o → ¬ ∃ part, ChunkedTrailerPart ch ah part ∧
      (part.length > lim.maxTrailer ∨ FieldLineTooLong ch lim.maxFieldLine part) := by
  cases kind with
  | length n =>
    simp only [bodyRun] at hr
    split at hr
    · simp only [ChunkRun.done.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      have hn : n ≤ 2 ^ 64 - 1 := by
        simpa [Http1Bridge.Head.overCountB, Http1Bridge.Head.countLimit] using hover
      refine ⟨by rw [List.length_take]; omega, fun o h => by cases h⟩
    · cases hr
  | chunked o =>
    obtain ⟨h1, h2⟩ := ChunkedFacts.chunkedRun_client_within hC.toStrictLines hr
    exact ⟨h1, fun o' _ => h2⟩
  | none => cases hr; exact ⟨by simp, fun o h => by cases h⟩
  | tunnel => cases hr; exact ⟨by simp, fun o h => by cases h⟩
  | switched => cases hr; exact ⟨by simp, fun o h => by cases h⟩
  | untilClose => cases hr
  | untilCloseOpaque => cases hr

/-- What the decoder delivers is a response the spec receives, within the
client's limits, with `after` following it. -/
theorem delivered_recv {lim : Limits} {ch : Choices} (hC : StrictClient ch) {method : Bytes}
    {w : List U8} {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hR : ResponseOk lim ch (clientBody lim) method w outs d')
    (hfit : ∀ a ∈ outs, a.1.length ≤ Usize.max) {conn : ConnEnd} {resp : Response}
    {after : After} (hD : Delivered ch method conn outs d' resp after w) :
    RecvResponse ch method (specBytes w) conn resp after ∧
      Within lim ch method (specBytes w) resp := by
  obtain ⟨i, x, o, s, hi, hev, hbefore, hhead, hkind, hcont, hend⟩ := hD
  have hnq : ¬ Quiet o := fun h => by rw [h.1] at hev; cases hev
  have hCH : ∃ sl fs kind ah, ClientHead lim ch method (specBytes w) sl fs kind ah := by
    by_contra hno
    exact hR.1 hno _ (List.mem_of_getElem? hi) hev
  obtain ⟨sl, fs, kind, ah, hCH⟩ := hCH
  obtain ⟨pre, x1, o1, s1, post, he, hpq, hev1, hreads, hafter, htk, hbody⟩ := hR.2 sl fs kind ah hCH
  have hnq1 : ¬ Quiet o1 := fun h => by rw [h.1] at hev1; cases hev1
  obtain ⟨-, rfl, rfl, rfl⟩ := first_same he hpq hnq1 hi hnq hbefore
  have hxl : x.length ≤ Usize.max := hfit _ (List.mem_of_getElem? hi)
  obtain ⟨bytes, hoct, hRH, hfl⟩ := hreads (Slice.from x hxl) (Slice.from_val x hxl)
  obtain ⟨bytes', hoct', hHP⟩ := hhead (Slice.from x hxl) (Slice.from_val x hxl)
  rw [hoct] at hoct'
  simp only [Result.ok.injEq] at hoct'
  subst hoct'
  obtain ⟨hv, hst, hre, hhd⟩ := (resp_head_part resp hRH hfl).mp hHP
  have hCH' := hCH
  obtain ⟨start, fls, hc, hs, hf, hk, hover, hlenb⟩ := hCH'
  have hcod : resp.codings = respCodingsOf kind := by
    obtain ⟨k', hk', hc'⟩ := hkind
    rw [hst, hhd, hk] at hk'
    cases hk'
    exact hc'
  have hrr := clientHead_read (clientBody lim) hCH
  have hgat : Feed.gathered contentOf outs = Feed.gathered contentOf post := by
    rw [he, Feed.gathered_append, gathered_quiet pre hpq, Feed.gathered_cons]
    simp [contentOf, hev]
  have hcontent : specBytes (Feed.gathered contentOf post) = resp.content := by
    rw [← hgat, ← hcont]
    rfl
  have htkn : Feed.taken took outs =
      Feed.taken took (pre ++ [(x, o, s)]) ++ Feed.taken took post := by
    rw [he]; simp
  have hmem : ∀ a ∈ outs, a ∉ post → a.2.1.stop = none ∨ a = (x, o, s) := by
    intro a ha hp
    rw [he] at ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | ha | ha
    · exact Or.inl (hpq a ha).2
    · exact Or.inr ha
    · exact absurd ha hp
  -- the response, in the words of `readResponse`
  have hresp : ∀ c ts, resp.content = c → resp.trailers = ts →
      resp = { respOf sl fs kind with content := c, trailers := ts } := by
    intro c ts h1 h2
    cases resp
    simp only [respOf] at hv hst hre hhd hcod h1 h2 ⊢
    subst hv hst hre hhd hcod h1 h2
    rfl
  -- the head's bound, and the framing of `resp` is the head's
  have hW1 : ∀ start' fls' ah', HeadSplit ch false (specBytes w) start' fls' ah' →
      (specBytes w).length - ah'.length ≤ lim.maxStatusLine + lim.maxHeader + 2 := by
    intro start' fls' ah' hsp
    have := (headOf_complete_iff ch hC.lf false _ _ _ _).mpr hsp.1
    rw [hc] at this
    simp only [HeadScan.complete.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    exact hlenb
  have hfr : ∀ kind', Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok kind') →
      kind' = kind := by
    intro kind' hf'
    have := (framingF_iff _ _ _).mp hf'
    rw [hst, hhd, hk] at this
    cases this
    rfl
  have hah : ∀ start' fls' ah', HeadSplit ch false (specBytes w) start' fls' ah' → ah' = ah := by
    intro start' fls' ah' hsp
    have := (headOf_complete_iff ch hC.lf false _ _ _ _).mpr hsp.1
    rw [hc] at this
    simp only [HeadScan.complete.injEq] at this
    exact this.2.2.symm
  -- a body read to its end
  have hdone : ∀ rest, bodyRun false (clientBody lim) kind ah = .done resp.content resp.trailers rest →
      after = afterOf s.after rest →
      RecvResponse ch method (specBytes w) conn resp after ∧
        Within lim ch method (specBytes w) resp := by
    intro rest hrun hafter'
    have htc : toClose kind = false := by
      cases kind <;> first | rfl | (simp only [bodyRun] at hrun; cases hrun)
    have hA : after = responseAfter ch (respOf sl fs kind) kind (some rest) := by
      rw [hafter', hafter, hRH.after rest, htc]
      exact afterOf_shape ch _ kind rest
    rw [hrun] at hrr
    obtain ⟨hw2, hw3⟩ := body_within lim ch hC hover hrun
    refine ⟨?_, hW1, fun kind' hf' _ => hw2, fun o' hf' start' fls' ah' hsp => ?_⟩
    · rw [hA, hresp resp.content resp.trailers rfl rfl]
      exact readResponse_recv hC conn hrr
    · rw [hah start' fls' ah' hsp]
      exact hw3 o' (hfr _ hf').symm
  have hlastS : ∀ pre' z oz sz, outs = pre' ++ [(z, oz, sz)] → oz.stop.isSome = true →
      (z, oz, sz) ∈ post ∨ (z, oz, sz) = (x, o, s) := by
    intro pre' z oz sz h1 h2
    have hm : (z, oz, sz) ∈ outs := by rw [h1]; simp
    by_cases hp : (z, oz, sz) ∈ post
    · exact Or.inl hp
    · rcases hmem _ hm hp with h | h
      · simp only at h; rw [h] at h2; cases h2
      · exact Or.inr h
  rcases hbody with ⟨hst1, hpost, hrun⟩ | ⟨hst1, r, hr, hRB, hUC⟩
  · -- no body: the head's answer is the last
    subst hpost
    rcases hend with ⟨pre', z, oz, sz, a, rest, h1, h2, h3, h4, h5⟩ |
      ⟨-, -, hns, -⟩
    · obtain ⟨-, rfl, -⟩ : z = x ∧ oz = o ∧ sz = s := by
        have := last_eq (h1.symm.trans he)
        simpa using this
      rw [hst1] at h2
      simp only [Option.some.injEq] at h2
      subst h2
      have htr : resp.trailers = [] := by
        rcases h3 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hev] at h; cases h
        · exact h
      have hc0 : resp.content = [] := by rw [← hcontent]; rfl
      have hrest : rest = ah := by
        rw [Http1DecoderRequest.taken_eq, htkn, Feed.taken_nil, List.append_nil] at h4
        exact List.append_cancel_left (h4.trans htk.symm)
      exact hdone ah (by rw [hrun, hc0, htr]) (by rw [h5, hrest])
    · have := hns (x, o, s) (by rw [he]; simp)
      rw [hst1] at this; cases this
  · have hrw : specBytes (Feed.taken took outs) =
        specBytes (Feed.taken took (pre ++ [(x, o, s)])) ++ specBytes (Feed.taken took post) := by
      rw [htkn, specBytes_app]
    have hwr : specBytes w = specBytes (Feed.taken took (pre ++ [(x, o, s)])) ++ specBytes r := by
      rw [hr, htk]
    generalize hrun : bodyRun false (clientBody lim) kind ah = run at hRB
    cases run with
    | done c tr rest' =>
      obtain ⟨p2, z2, oz2, sz2, hp2, hs2, he2, htr2, hc2, ht2⟩ := hRB
      have hout : outs = (pre ++ (x, o, s) :: p2) ++ [(z2, oz2, sz2)] := by
        rw [he, hp2]; simp
      have hz2 : z2.length ≤ Usize.max := hfit (z2, oz2, sz2) (by rw [hout]; simp)
      rcases hend with ⟨pre', z, oz, sz, a, rest, h1, h2, h3, h4, h5⟩ | ⟨-, -, hns, -⟩
      · rw [hout] at h1
        obtain ⟨rfl, rfl, rfl⟩ : z = z2 ∧ oz = oz2 ∧ sz = sz2 := by
          have := last_eq h1.symm
          simpa using this
        rw [hs2] at h2
        simp only [Option.some.injEq] at h2
        subst h2
        have htrl : resp.trailers = tr := by
          rcases h3 with ⟨-, h⟩ | ⟨h, -⟩
          · exact trailers_unique hz2 h htr2
          · rw [he2] at h; cases h
        have hcc : resp.content = c := by rw [← hcontent, hc2]
        have hrest : rest = rest' := by
          rw [Http1DecoderRequest.taken_eq] at h4
          change specBytes (Feed.taken took outs) ++ rest = specBytes w at h4
          rw [hrw, hwr, ← ht2, List.append_assoc] at h4
          exact List.append_cancel_left (List.append_cancel_left h4)
        subst hrest
        exact hdone rest (by rw [hrun, hcc, htrl]) h5
      · have := hns (z2, oz2, sz2) (by rw [hout]; simp)
        rw [hs2] at this; cases this
    | more c =>
      obtain ⟨hns, hc2, -⟩ := hRB
      rcases hend with ⟨pre', z, oz, sz, a, rest, h1, h2, -⟩ | ⟨hconn, hkd, -, htr, haft, -⟩
      · rcases hlastS pre' z oz sz h1 (by rw [h2]; rfl) with h | h
        · rw [hns _ h] at h2; cases h2
        · simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [hst1] at h2; cases h2
      · -- the body ran to the close
        have hK := hRH.body
        rw [hkd] at hK
        cases kind <;> simp only [Http1Bridge.Head.KindAgrees] at hK
        rename_i tcs
        have hcc : c = ah := by
          simp only [bodyRun] at hrun
          cases hrun; rfl
        rw [hrun] at hrr
        have hRC := readResponse_recv_closed hC hrr rfl
        have hA : responseAfter ch (respOf sl fs (.untilClose tcs)) (.untilClose tcs) none = .close := by
          unfold responseAfter; split <;> rfl
        rw [hA] at hRC
        subst hconn
        refine ⟨?_, hW1, fun kind' hf' htc => ?_, fun o' hf' => ?_⟩
        · rw [haft, hresp c [] (by rw [← hcontent, hc2]) htr]
          exact hRC
        · rw [hfr _ hf'] at htc; cases htc
        · cases hfr _ hf'
    | broken c e =>
      obtain ⟨p2, z2, oz2, sz2, hp2, hs2, he2⟩ := hRB
      rcases hend with ⟨pre', z, oz, sz, a, rest, h1, -, h3, -⟩ | ⟨-, -, hns, -⟩
      · rw [he, hp2] at h1
        have := last_eq (show pre' ++ [(z, oz, sz)] = (pre ++ (x, o, s) :: p2) ++ [(z2, oz2, sz2)]
          by rw [← h1]; simp)
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, -⟩ := this
        rcases he2 with h | ⟨e', h⟩ <;> rcases h3 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h] at h' <;> cases h'
      · have := hns (z2, oz2, sz2) (by rw [he, hp2]; simp)
        rw [this] at hs2; cases hs2

/-- Where the spec receives a response within the client's limits, the
decoder delivers one: the same head decoded (fields equal up to the SP each
obs-fold became), with the same content. -/
theorem recv_delivered {lim : Limits} {ch : Choices} (hC : StrictClient ch) {method : Bytes}
    {w : List U8} {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hR : ResponseOk lim ch (clientBody lim) method w outs d')
    (hfit : ∀ a ∈ outs, a.1.length ≤ Usize.max) {conn : ConnEnd}
    {resp : Response} {after : After} (hRR : RecvResponse ch method (specBytes w) conn resp after)
    (hW : Within lim ch method (specBytes w) resp) :
    ∃ resp' after', Delivered ch method conn outs d' resp' after' w ∧
      ClientFacts.FoldAgree resp.headers resp'.headers ∧ resp'.version = resp.version ∧
      resp'.status = resp.status ∧ resp'.reason = resp.reason ∧ resp'.content = resp.content := by
  obtain ⟨hW1, hW2, hW3⟩ := hW
  have hRR' := hRR
  obtain ⟨-, -, -, sl0, kind0, -, -, -, -, -, hst0, -, hfr0, -⟩ := hRR'
  obtain ⟨r, kind, run, hrr, hagree, hv, hs, hre, hrun⟩ :=
    readResponse_of_recv hC (clientBody lim) hRR (fun o hf => ⟨hW2 _ hf rfl, hW3 o hf⟩)
  obtain ⟨start, fls, ah, sl, fs, hc, hsl, hf, hk, rfl, hb⟩ := readResponse_some hrr
  simp only at hagree hv hs hre
  have hfrk : Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok kind0) := by
    rw [hst0]; exact hfr0
  have hshape : ClientFacts.kindShape kind = ClientFacts.kindShape kind0 := by
    have h1 := ClientFacts.framingF_shape ch method sl.code hagree
    have h2 : framingF ch ⟨false, method, sl.code, resp.headers⟩ = .ok kind0 := by
      rw [hs]; exact ((framingF_iff _ _ _).mp hfrk).symm
    rw [h2, hk] at h1
    simp only [ClientFacts.resShape, Except.ok.injEq] at h1
    exact h1.symm
  have hsplit : HeadSplit ch false (specBytes w) start fls ah :=
    ⟨(headOf_complete_iff ch hC.lf false _ _ _ _).mp hc, fun e => by rw [e] at hsl; cases hsl⟩
  have hover : Http1Bridge.Head.overCountB kind = false := by
    cases kind with
    | length n =>
      have hk0 : kind0 = .length n := by
        cases kind0 <;> simp [ClientFacts.kindShape] at hshape; rw [hshape]
      have hlen : resp.content.length = n := by
        rcases hrun with ⟨ts, rest, hd⟩ | ⟨-, htc, -⟩
        · rw [hb] at hd
          simp only [bodyRun] at hd
          split at hd
          · simp only [ChunkRun.done.injEq] at hd
            rw [← hd.1, List.length_take]
            omega
          · cases hd
        · cases htc
      have h2 := hW2 (.length n) (by rw [← hk0]; exact hfrk) rfl
      rw [hlen] at h2
      show decide (n > Http1Bridge.Head.countLimit) = false
      unfold Http1Bridge.Head.countLimit
      simp only [decide_eq_false_iff_not, Nat.not_lt]
      exact h2
    | _ => rfl
  have hCH : ClientHead lim ch method (specBytes w) sl fs kind ah :=
    ⟨start, fls, hc, hsl, hf, hk, hover, by unfold respMax; exact hW1 _ _ _ hsplit⟩
  obtain ⟨pre, x, o, s1, post, he, hpq, hev, hreads, hafter, htk, hbody⟩ := hR.2 sl fs kind ah hCH
  have hat : outs[pre.length]? = some (x, o, s1) := by rw [he]; simp
  have hbefore : ∀ j y o' s', j < pre.length → outs[j]? = some (y, o', s') →
      o'.event = none ∧ o'.stop = none := by
    intro j y o' s' hj hy
    rw [he, List.getElem?_append_left hj] at hy
    exact hpq _ (List.mem_of_getElem? hy)
  have hhead : ∀ c ts, ∀ xs : Slice U8, xs.val = x → ∃ bytes,
      http1.decoder.Decoder.octets s1 xs = ok bytes ∧ _ := fun c ts xs hxs => by
    obtain ⟨bytes, hoct, hRH, hfl⟩ := hreads xs hxs
    exact ⟨bytes, hoct, (resp_head_part { respOf sl fs kind with content := c, trailers := ts }
      hRH hfl).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  have hgat : Feed.gathered contentOf outs = Feed.gathered contentOf post := by
    rw [he, Feed.gathered_append, gathered_quiet pre hpq, Feed.gathered_cons]
    simp [contentOf, hev]
  have htkn : Feed.taken took outs =
      Feed.taken took (pre ++ [(x, o, s1)]) ++ Feed.taken took post := by
    rw [he]; simp
  have hcod : ∀ c ts, ∃ k, framingF ch ⟨false, method,
      ({ respOf sl fs kind with content := c, trailers := ts } : Response).status,
      ({ respOf sl fs kind with content := c, trailers := ts } : Response).headers⟩ = .ok k ∧
      ({ respOf sl fs kind with content := c, trailers := ts } : Response).codings =
        respCodingsOf k := fun _ _ => ⟨kind, hk, rfl⟩
  rcases hrun with ⟨ts, rest, hd⟩ | ⟨hconn, htc, hm⟩
  · rw [hb] at hd
    rcases hbody with ⟨hst1, rfl, hd0⟩ | ⟨hst1, r', hr', hRB, -⟩
    · -- no body: the head's answer stops
      rw [hd0] at hd
      simp only [ChunkRun.done.injEq] at hd
      obtain ⟨hc0, rfl, rfl⟩ := hd
      refine ⟨{ respOf sl fs kind with content := [], trailers := [] }, afterOf s1.after ah,
        ⟨pre.length, x, o, s1, hat, hev, hbefore, hhead [] [], hcod [] [], ?_, Or.inl
          ⟨pre, x, o, s1, s1.after, ah, he, hst1, Or.inr ⟨hev, rfl⟩, ?_, rfl⟩⟩,
        hagree, hv, hs, hre, hc0⟩
      · change specBytes (Feed.gathered contentOf outs) = _
        rw [hgat]; rfl
      · rw [Http1DecoderRequest.taken_eq, he]
        exact htk
    · -- the body ends
      rw [hd] at hRB
      obtain ⟨p2, z, oz, sz, hp2, hs2, he2, htr2, hc2, ht2⟩ := hRB
      have hout : outs = (pre ++ (x, o, s1) :: p2) ++ [(z, oz, sz)] := by
        rw [he, hp2]; simp
      refine ⟨{ respOf sl fs kind with content := resp.content, trailers := ts },
        afterOf s1.after rest,
        ⟨pre.length, x, o, s1, hat, hev, hbefore, hhead _ _, hcod _ _, ?_, Or.inl
          ⟨_, z, oz, sz, s1.after, rest, hout, hs2, Or.inl ⟨he2, htr2⟩, ?_, rfl⟩⟩,
        hagree, hv, hs, hre, rfl⟩
      · change specBytes (Feed.gathered contentOf outs) = _
        rw [hgat]; exact hc2
      · rw [Http1DecoderRequest.taken_eq]
        change specBytes (Feed.taken took outs) ++ rest = specBytes w
        rw [htkn, specBytes_app, List.append_assoc, ht2, hr', htk]
  · -- the body runs to the close
    rw [hb] at hm
    rcases hbody with ⟨-, -, hd0⟩ | ⟨hst1, r', hr', hRB, hUC⟩
    · rw [hd0] at hm; cases hm
    rw [hm] at hRB
    obtain ⟨hns, hc2, ht2⟩ := hRB
    have hxl : x.length ≤ Usize.max := hfit (x, o, s1) (by rw [he]; simp)
    obtain ⟨bytes, -, hRH, -⟩ := hreads (Slice.from x hxl) (Slice.from_val x hxl)
    have hK := hRH.body
    have hkd : s1.response.kind = .UntilClose := by
      generalize s1.response.kind = rk at hK
      cases rk <;> cases kind <;>
        first | rfl | (simp [toClose] at htc; done) | (simp [Http1Bridge.Head.KindAgrees] at hK)
    rw [hkd] at hK
    refine ⟨{ respOf sl fs kind with content := resp.content, trailers := [] }, .close,
      ⟨pre.length, x, o, s1, hat, hev, hbefore, hhead _ _, hcod _ _, ?_, Or.inr
        ⟨hconn, hkd, ?_, rfl, rfl, ?_, ?_⟩⟩, hagree, hv, hs, hre, rfl⟩
    · change specBytes (Feed.gathered contentOf outs) = _
      rw [hgat]; exact hc2
    · intro a ha
      rw [he] at ha
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · exact (hpq a ha).2
      · exact hst1
      · exact hns a ha
    · rw [Http1DecoderRequest.taken_eq]
      change specBytes (Feed.taken took outs) = specBytes w
      rw [htkn, specBytes_app, ht2, hr', htk]
    · exact ⟨_, Http1DecoderRun.end_inside d'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hUC htc))))))⟩

/-- A decoder `Decoder::client config` makes: a client's, for `config`, with
the head bounds `fn bounds` gives and a buffer and table that `fits`. -/
theorem client_made (config : http1.head.Config) (d0 : Decoder HEAD LINES)
    (h : http1.decoder.Decoder.client HEAD LINES config = ok (some d0)) :
    d0.server = false ∧ d0.config = config ∧
      http1.decoder.bounds config.limits false true = ok d0.head_bounds ∧
      http1.decoder.bounds config.limits false false = ok d0.trailer_bounds ∧
      Http1BridgeDecoder.Fits config.limits false HEAD.val LINES.val := by
  rw [Http1DecoderBody.client_eq, Http1DecoderBody.new_eq] at h
  rw [Http1BridgeDecoder.fits_spec] at h
  simp only [Std.bind_ok] at h
  by_cases hf : Http1BridgeDecoder.Fits config.limits false HEAD.val LINES.val
  · simp only [hf, decide_true, ↓reduceIte] at h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨sc, -, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨b1, hb1, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨b2, hb2, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨cl, -, h⟩ := h
    simp only [http1.lines.Rows.new, Std.bind_ok, Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, hb1, hb2, hf⟩
  · simp [hf] at h

/-- The client's decoder made by `Decoder::client config`, after
`response(asked)` for a request with method `m`, for the strict client
choices `ch` and the limits `lim` of `config`, over a stream cut into
segments anyhow (each shorter than `usize::MAX`): a run exists, and in every
run the decoder delivers a whole response exactly when `RecvResponse`
receives one within the client's limits (`Within`): what it delivers is a
response `RecvResponse` receives, with what follows it (its stop and the
octets after those taken, or the close for a body that ran to it); and where
`RecvResponse` receives a response within the limits, it delivers one, the
same head decoded (fields equal up to the SP each obs-fold became) with the
same content. Given an account of the chunked trailer section (`hTP`). -/
theorem client_response_of (config : http1.head.Config) (d0 d : Decoder HEAD LINES)
    (hd0 : http1.decoder.Decoder.client HEAD LINES config = ok (some d0))
    (m : Slice U8) (asked : http1.head.Asked) (hask : http1.head.asked m = ok asked)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d) (hHU : HEAD.val + 2 ≤ Usize.max)
    (lim : Limits) (ch : Choices) (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (hS : config.limits.max_status_line.val = lim.maxStatusLine)
    (hH : config.limits.max_header.val = lim.maxHeader)
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = false →
      d1.config = d0.config → d1.budget = core.num.U64.MAX →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ TP : Http1DecoderChunked.TrailerPart (clientBody lim) d1,
        ∀ P C x o d2, TP.Done P C x o d2 → RespChunkDone (clientBody lim) d1.after P C x o d2)
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max) (conn : ConnEnd) :
    (∃ outs d', Runs d false [] segs outs d') ∧
    ∀ outs d', Runs d false [] segs outs d' →
      (∀ resp after, Delivered ch (sb m) conn outs d' resp after segs.flatten →
        RecvResponse ch (sb m) (specBytes segs.flatten) conn resp after ∧
          Within lim ch (sb m) (specBytes segs.flatten) resp) ∧
      (∀ resp after, RecvResponse ch (sb m) (specBytes segs.flatten) conn resp after →
        Within lim ch (sb m) (specBytes segs.flatten) resp →
        ∃ resp' after', Delivered ch (sb m) conn outs d' resp' after' segs.flatten ∧
          ClientFacts.FoldAgree resp.headers resp'.headers ∧ resp'.version = resp.version ∧
          resp'.status = resp.status ∧ resp'.reason = resp.reason ∧
          resp'.content = resp.content) := by
  obtain ⟨hsrv, hcfg, hbnd, -, hfits⟩ := client_made config d0 hd0
  subst hcfg
  have hbm : (clientBody lim).maxContent = core.num.U64.MAX.val := by
    rw [u64_max_val]; rfl
  refine ⟨response_exists lim ch hC hka h0 d0 d m asked hask hresp hsrv hbnd hfits hHU hS hH
    (fun d1 h1 h2 h3 h4 h5 => (hTP d1 h1 h2 h3 h4 h5).elim fun TP _ =>
      ⟨clientBody lim, by rw [hbm, h4], ⟨TP⟩⟩) segs hsegs, fun outs d' hrun => ?_⟩
  have hR := response_reads lim ch hC hka h0 (clientBody lim) hbm d0 d m asked hask hresp hsrv hbnd
    hfits hHU hS hH hTP hsegs hrun
  have hfit := Http1DecoderRequest.answers_fit hrun hsegs
  exact ⟨fun resp after hD => delivered_recv hC hR hfit hD,
    fun resp after hRR hW => recv_delivered hC hR hfit hRR hW⟩

end Http1DecoderResponse

#print axioms Http1DecoderResponse.response_reads
#print axioms Http1DecoderResponse.delivered_recv
#print axioms Http1DecoderResponse.recv_delivered
#print axioms Http1DecoderResponse.client_response_of
