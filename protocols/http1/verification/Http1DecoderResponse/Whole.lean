import Http1DecoderRespExists
import Http1DecoderRequest

/-! # A response over every cut of the stream, read as `readResponse`

The client's decoder after `response(asked)`, fed the octets of a connection
in segments cut anywhere (`Feed.Feeds` of `Decoder::step`, as `rules.rs`
calls it), against `readResponse` of `rfc/http1/Http1Decode.lean` on the
whole stream: the response head the client reads within its limits
(`ClientHead`), then its body by its framing (`bodyRun`).

* `resp_head_shape`: the answers of a run from a response head, up to the
  first that reports something.
* `resp_length_body`, `resp_until_close_body`, `resp_chunked_body`: the runs
  of a body from where `enter` left the decoder, read as `bodyRun`
  (`RBodyOk`), each stop with what follows the response.
* `response_reads`: every run reads as `readResponse` of the whole stream
  within the client's limits (`ResponseOk`): no `ResponseHead` while no head
  is read; once one is, the head as the spec reads it, then the body as
  `bodyRun` reads it; a body that runs to the close leaves the decoder where
  `Decoder::end` closes the connection.
* `delivered_recv`, `recv_delivered`, `client_response_of`: with
  `readResponse_recv`, `readResponse_recv_closed` and `readResponse_of_recv`,
  the decoder delivers a whole response (`Delivered`) exactly when
  `RecvResponse` receives one within the client's limits (`Within`); what it
  delivers is a response `RecvResponse` receives, with what follows it as the
  decoder's stop and the octets after those taken.

The run-splitting lemmas (`Feed.Feeds.split`, `first_same`,
`gathered_quiet`, `taken_full`, `trailers_unique`) are the server's, from
`Http1DecoderRequest`. -/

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

/-! ## The head's answers -/

/-- The answer that settles a head the client reads took no more octets than
its call was given. -/
theorem head_took_le {lim : Limits} {ch : Choices} (h0 : ch.emptyLinesBeforeResponse = 0)
    (hU : respMax lim ≤ Usize.max) (method q : Bytes) (x : Slice U8) (o : Step)
    (hnm : (ref (cltB lim) (q ++ sb x)).out ≠ .more)
    (hiff : o.event = some .ResponseHead ↔
      ∃ sl fs kind ah, ClientHead lim ch method (q ++ sb x) sl fs kind ah)
    (hcons : o.event = some .ResponseHead →
      o.consumed.val + q.length = settledAt (cltB lim) (q ++ sb x))
    (hev : o.event = some .ResponseHead) : o.consumed.val ≤ x.val.length := by
  obtain ⟨hA, -⟩ := settled_answer_client h0 hU method (q ++ sb x) [] hnm q o hiff hcons
  obtain ⟨sl, fs, kind, ah, hres⟩ := hA hev
  have hlen := hres.2.2
  simp only [List.append_nil, List.length_append, Http1Rfc.sb_length] at hlen
  omega

/-- The answers of a run from a response head: all report nothing; or the
first that reports something comes after answers that each took the whole
segment they were given, and it reports `ResponseHead`, having taken no more
than it was given, or it stops. -/
theorem resp_head_shape (lim : Limits) (ch : Choices) (hC : StrictClient ch)
    (hka : ch.honorKeepAlive = true) (h0 : ch.emptyLinesBeforeResponse = 0)
    {bd : http1.lines.Bounds} (S : ScanSpec LINES (cltB lim) bd)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max) (m : Slice U8)
    {d : Decoder HEAD LINES} {owed : Bool} {h0' : List U8} {segs : List (List U8)}
    {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed h0' segs outs d') :
    ∀ q, owed = false → HeadAt S d q → d.server = false → http1.head.asked m = ok d.asked →
      h0'.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      (∀ a ∈ outs, Quiet a.2.1) ∨
      ∃ pre x o s1 post, outs = pre ++ (x, o, s1) :: post ∧
        (∀ a ∈ pre, Quiet a.2.1 ∧ took a.2.1 = a.1.length) ∧ ¬ Quiet o ∧
        (o.event = some .ResponseHead → took o ≤ x.length) ∧
        (o.event ≠ some .ResponseHead → Http1DecoderRun.stopped o = true) ∧
        (o.event = some .ResponseHead → s1.config = d.config ∧ s1.server = false ∧
          s1.trailer_bounds = d.trailer_bounds ∧ s1.budget = core.num.U64.MAX ∧
          s1.after = s1.response.after ∧ Entered s1.response.kind o s1) := by
  have hU : respMax lim ≤ Usize.max := by omega
  induction hrun with
  | idle s => intros; exact Or.inl (by simp)
  | arrive _ ih =>
    intro q hown hd hsrv hask _ hls
    exact ih q hown hd hsrv hask (hls _ (List.mem_cons_self ..))
      (fun x hx => hls x (List.mem_cons_of_mem _ hx))
  | @stop s s1 owed held segs x o hn hx hc hst =>
    intro q hown hd hsrv hask hl0 _
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_response_head lim ch hC hka h0 S hroom h32 hHU s q hd hsrv m hask
      x (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hc
    have hnq : ¬ Quiet o := fun hq => by simp [Http1DecoderRun.stopped, hq.2] at hst
    refine Or.inr ⟨[], held, o, s1, [], rfl, by simp, hnq, fun hev => ?_, fun _ => hst,
      step_response_enter s x hd.state hsrv hc⟩
    have hnm : (ref (cltB lim) (q ++ sb x)).out ≠ .more := fun hm =>
      hnq ⟨(hmo hm).1, (hmo hm).2.1⟩
    obtain ⟨-, hiff, hcons⟩ := hset hnm
    have := head_took_le h0 hU (sb m) q x o hnm hiff (fun he => (hcons he).1) hev
    simpa [took, ← hx] using this
  | @step s s1 s' owed held segs x o outs hn hx hc hst hf ih =>
    intro q hown hd hsrv hask hl0 hls
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_response_head lim ch hC hka h0 S hroom h32 hHU s q hd hsrv m hask
      x (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hc
    by_cases hq : Quiet o
    · have hm : (ref (cltB lim) (q ++ sb x)).out = .more := by
        apply Classical.byContradiction
        intro hnm
        rcases (hset hnm).1 with h | ⟨e, h⟩ <;> rw [hq.1] at h <;> cases h
      obtain ⟨-, -, htk, hd', hsrv', hask'⟩ := hmo hm
      obtain ⟨hcfg, -, htb⟩ := Http1DecoderRequest.step_head_keeps s x hd.state hc
      have hdrop : held.drop (took o) = [] := by
        rw [List.drop_eq_nil_iff, took, htk, hx]
      have hag : Http1DecoderRun.again o = false := by simp [Http1DecoderRun.again, hq.1]
      have hih := ih (q ++ sb x) hag hd' (by rw [hsrv']; exact hsrv) (by rw [hask']; exact hask)
        (by rw [hdrop]; simp; omega) hls
      have htl : took o = held.length := by
        rw [took, htk, hx]
      rcases hih with hall | ⟨pre, y, o', s2, post, he, hpre, hnq, hk, hstp, hent⟩
      · refine Or.inl fun a ha => ?_
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hq
        · exact hall a ha
      · refine Or.inr ⟨(held, o, s1) :: pre, y, o', s2, post, by rw [he]; rfl, fun a ha => ?_, hnq,
          hk, hstp, fun hev => ?_⟩
        swap
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hent hev
          exact ⟨e1.trans hcfg, e2, e3.trans htb, e4, e5, e6⟩
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨hq, htl⟩
        · exact hpre a ha
    · have hst' : o.stop = none := by simpa [Http1DecoderRun.stopped] using hst
      have hnm : (ref (cltB lim) (q ++ sb x)).out ≠ .more := fun hm =>
        hq ⟨(hmo hm).1, (hmo hm).2.1⟩
      obtain ⟨-, hiff, hcons⟩ := hset hnm
      refine Or.inr ⟨[], held, o, s1, outs, rfl, by simp, hq, fun hev => ?_, fun hne => ?_,
        step_response_enter s x hd.state hsrv hc⟩
      · have := head_took_le h0 hU (sb m) q x o hnm hiff (fun he => (hcons he).1) hev
        simpa [took, ← hx] using this
      · rcases step_client_answer s x hd.state hsrv hc with h | h | h
        · exact absurd h hq
        · exact absurd h hne
        · exact absurd hst' h

/-! ## The body, read as `bodyRun` -/

/-- What a call that ends a chunked body owes the reading: `EndBody`, the stop
`A` (what follows the response), and the client's reference reads, in the
octets taken so far, a whole body with the content reported and the trailer
fields the decoder holds. -/
def RespChunkDone (b : BodyLimits) (A : http1.head.After) (P C x : List U8) (o : Step)
    (d1 : Decoder HEAD LINES) : Prop :=
  o.event = some .EndBody ∧ o.stop = some A ∧ ∃ tr, TrailersRead d1 x tr ∧
    chunkedRun false b (specBytes (P ++ x.take (took o))) = .done (specBytes C) tr []

/-- The answers `post` of a run over the octets `r` after a response head,
read as the body `run` the client's reference reads from `r`: a body that
ends is the run's last answer, `EndBody` with the stop `A`, having reported
its content and taken it, the trailer fields held; a body that can still end
has no stop, all of `r` taken and its content reported; a broken body ends
the run with a stop, and `BrokenBody` or no event. -/
def RBodyOk (A : http1.head.After) (run : ChunkRun)
    (post : List (List U8 × Step × Decoder HEAD LINES)) (r : List U8) : Prop :=
  match run with
  | .done c tr rest => ∃ pre z oz sz, post = pre ++ [(z, oz, sz)] ∧ oz.stop = some A ∧
      oz.event = some .EndBody ∧ TrailersRead sz z tr ∧
      specBytes (Feed.gathered contentOf post) = c ∧
      specBytes (Feed.taken took post) ++ rest = specBytes r
  | .more c => (∀ a ∈ post, a.2.1.stop = none) ∧ specBytes (Feed.gathered contentOf post) = c ∧
      Feed.taken took post = r
  | .broken _ _ => ∃ pre z oz sz, post = pre ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
      (oz.event = none ∨ ∃ e, oz.event = some (.BrokenBody e))

/-- A body of `n > 0` octets. -/
theorem resp_length_body (b : BodyLimits) (d : Decoder HEAD LINES) (len : U64)
    (hpos : 0 < len.val) (hs : d.state = .Length len) (owed : Bool) (held : List U8)
    (segs : List (List U8)) (hh : held.length ≤ Usize.max)
    (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') :
    RBodyOk d.after (bodyRun false b (.length len.val) (specBytes (held ++ segs.flatten))) post
      (held ++ segs.flatten) := by
  obtain ⟨-, hall⟩ := Http1DecoderRun.length_runs d len hpos hs owed held segs hh hsg
  obtain ⟨hgat, hle, hlt⟩ := hall post d' hrun
  simp only [bodyRun, specBytes_len]
  split
  · rename_i hn
    obtain ⟨⟨pre, x, o, rfl, hev, hstop, hf⟩, htk, -⟩ := hle hn
    refine ⟨pre, x, o, d', rfl, hstop, hev, ⟨by simp [hf], fun _ _ k hk => by simp at hk⟩,
      by rw [hgat, specBytes_take], ?_⟩
    rw [htk, specBytes_take, List.take_append_drop]
  · rename_i hn
    obtain ⟨hns, htk, -⟩ := hlt (by omega)
    refine ⟨hns, ?_, htk⟩
    rw [hgat, List.take_of_length_le (by omega)]

/-- A body that runs to the close: and the decoder is then where
`Decoder::end` closes the connection (`Http1DecoderRun.until_close_end`). -/
theorem resp_until_close_body (b : BodyLimits) (A : http1.head.After) (d : Decoder HEAD LINES)
    (hs : d.state = .UntilClose) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length ≤ Usize.max) (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') (tcs : List TransferCoding) :
    RBodyOk A (bodyRun false b (.untilClose tcs) (specBytes (held ++ segs.flatten))) post
      (held ++ segs.flatten) ∧ d'.state = .UntilClose := by
  obtain ⟨-, hall⟩ := Http1DecoderRun.until_close_runs d hs owed held segs hh hsg
  obtain ⟨hgat, hns, htk, hs'⟩ := hall post d' hrun
  exact ⟨⟨hns, by rw [hgat], htk⟩, hs'⟩

/-- A chunked body, given an account of its trailer section whose ends read
as `RespChunkDone`. -/
theorem resp_chunked_body (b : BodyLimits) (d : Decoder HEAD LINES)
    (TP : Http1DecoderChunked.TrailerPart b d)
    (hdone : ∀ P C x o d1, TP.Done P C x o d1 → RespChunkDone b d.after P C x o d1)
    (hs : d.state = .ChunkSize) (hsrv : d.server = false)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length < Usize.max) (hsg : ∀ seg ∈ segs, seg.length < Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') :
    RBodyOk d.after (chunkedRun false b (specBytes (held ++ segs.flatten))) post
      (held ++ segs.flatten) := by
  obtain ⟨-, hall⟩ := Http1DecoderChunked.chunked_runs b d TP hs hline hb owed held segs hh hsg
  rw [hsrv] at hall
  rcases hall post d' hrun with ⟨hns, htk, hmore⟩ | ⟨pre, x, o, y, rfl, ht, hstop, hcase⟩
  · rw [hmore]
    exact ⟨hns, rfl, htk⟩
  · rcases hcase with ⟨e, hev, hset⟩ | ⟨-, hev, e, -, hset⟩ | hD
    · obtain ⟨⟨e', hbr⟩, -⟩ := Http1DecoderChunked.settles_broken b hset
      rw [hbr]
      exact ⟨pre, x, o, d', rfl, hstop, Or.inr ⟨e, hev⟩⟩
    · obtain ⟨⟨e', hbr⟩, -⟩ := Http1DecoderChunked.settles_broken b hset
      rw [hbr]
      exact ⟨pre, x, o, d', rfl, hstop, Or.inl hev⟩
    · obtain ⟨hev, hst, tr, htr, hrun'⟩ := hdone _ _ _ _ _ hD
      have hr : held ++ segs.flatten =
          Feed.taken took pre ++ x.take (took o) ++ (x.drop (took o) ++ y) := by
        rw [← ht]
        conv => rhs; rw [List.append_assoc, ← List.append_assoc (x.take _), List.take_append_drop]
        simp
      have hc : Feed.gathered contentOf (pre ++ [(x, o, d')]) = Feed.gathered contentOf pre := by
        simp [contentOf, hev]
      have h2 := Http1Rfc.TrailerRef.chunkedRun_done_append hrun' (specBytes (x.drop (took o) ++ y))
      rw [← specBytes_app, ← hr, List.nil_append] at h2
      rw [h2]
      refine ⟨pre, x, o, d', rfl, hst, hev, htr, by rw [hc], ?_⟩
      rw [hr, ← specBytes_app]
      congr 1
      simp [took]

/-! ## The whole response -/

open Http1DecoderRequest (taken_full)

/-- A head the client reads is the only one: the stream decides it. -/
theorem clientHead_unique {lim : Limits} {ch : Choices} {method w : Bytes} {sl sl' : StatusLine}
    {fs fs' : List Field} {kind kind' : BodyKind} {ah ah' : Bytes}
    (h : ClientHead lim ch method w sl fs kind ah) (h' : ClientHead lim ch method w sl' fs' kind' ah') :
    sl' = sl ∧ fs' = fs ∧ kind' = kind ∧ ah' = ah := by
  obtain ⟨start, fls, hc, hs, hf, hk, -, -⟩ := h
  obtain ⟨start', fls', hc', hs', hf', hk', -, -⟩ := h'
  rw [hc] at hc'
  simp only [HeadScan.complete.injEq] at hc'
  obtain ⟨rfl, rfl, rfl⟩ := hc'
  rw [hs] at hs'
  rw [hf] at hf'
  simp only [Option.some.injEq] at hs' hf'
  subst hs' hf'
  rw [hk] at hk'
  simp only [Except.ok.injEq] at hk'
  exact ⟨rfl, rfl, hk'.symm, rfl⟩

/-- How the answers `outs` of a run over the stream `w`, ending at the decoder
`d'`, read against the response the client reads from all of `w`
(`readResponse`, within its limits: `ClientHead`, then `bodyRun` of the octets
after the head). While no head is read, no answer reports `ResponseHead`.
Once one is: the first answer that reports anything reports `ResponseHead`,
the decoder then holds the head as the spec reads it and what follows the
response as the head says, and the octets taken by then are the head's; then
the body as `RBodyOk` reads it, each stop what follows the response, or, for
a body of no octets, the head's answer stops so; a body that runs to the
close leaves `d'` in it. -/
def ResponseOk (lim : Limits) (ch : Choices) (b : BodyLimits) (method : Bytes) (w : List U8)
    (outs : List (List U8 × Step × Decoder HEAD LINES)) (d' : Decoder HEAD LINES) : Prop :=
  ((¬ ∃ sl fs kind ah, ClientHead lim ch method (specBytes w) sl fs kind ah) →
    ∀ a ∈ outs, a.2.1.event ≠ some .ResponseHead) ∧
  ∀ sl fs kind ah, ClientHead lim ch method (specBytes w) sl fs kind ah →
    ∃ pre x o s1 post, outs = pre ++ (x, o, s1) :: post ∧ (∀ a ∈ pre, Quiet a.2.1) ∧
      o.event = some .ResponseHead ∧
      (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s1 xs = ok bytes ∧
        ResponseHeadReads ch bytes s1.response (Array.to_slice s1.rows) sl fs kind ∧
        s1.fields.val = fs.length) ∧
      s1.after = s1.response.after ∧
      specBytes (Feed.taken took (pre ++ [(x, o, s1)])) ++ ah = specBytes w ∧
      ((o.stop = some s1.after ∧ post = [] ∧ bodyRun false b kind ah = .done [] [] ah) ∨
        (o.stop = none ∧ ∃ r, specBytes r = ah ∧
          RBodyOk s1.after (bodyRun false b kind ah) post r ∧
          (toClose kind = true → d'.state = .UntilClose)))

/-- Every run of a response decoder after `response(asked)`, `asked` standing
for the request method `m`, reads as `readResponse` of the whole stream within
the client's limits (`ResponseOk`), for a decoder built for the limits `lim`
(`fn bounds`, `fn fits`), the strict client choices `ch`, the body limits `b`
with the whole count budget, and an account of the chunked trailer section
(`hTP`). -/
theorem response_reads (lim : Limits) (ch : Choices) (hC : StrictClient ch)
    (hka : ch.honorKeepAlive = true) (h0 : ch.emptyLinesBeforeResponse = 0)
    (b : BodyLimits) (hbm : b.maxContent = core.num.U64.MAX.val)
    (d0 d : Decoder HEAD LINES) (m : Slice U8) (asked : http1.head.Asked)
    (hask : http1.head.asked m = ok asked)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d)
    (hsrv : d0.server = false)
    (hbnd : http1.decoder.bounds d0.config.limits false true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits false HEAD.val LINES.val)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (hS : d0.config.limits.max_status_line.val = lim.maxStatusLine)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = false →
      d1.config = d0.config → d1.budget = core.num.U64.MAX →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ TP : Http1DecoderChunked.TrailerPart b d1,
        ∀ P C x o d2, TP.Done P C x o d2 → RespChunkDone b d1.after P C x o d2)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d false [] segs outs d') :
    ResponseOk lim ch b (sb m) segs.flatten outs d' := by
  have hfits' := hfits
  have hL := bounds_capacity d0.config.limits false true d0.head_bounds HEAD.val LINES.val
    hfits hbnd
  obtain ⟨-, h1, -, h3, -, -, -⟩ := hfits
  simp only [Http1BridgeDecoder.respNeed, Bool.false_eq_true, ↓reduceIte] at h1
  have hU : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hB := bounds_shape d0.config.limits false true d0.head_bounds hbnd
  have heq := lbOf_client d0.config.limits d0.head_bounds lim hbnd (by omega) hS hH
  have S := scanSpec_tracks true d0.head_bounds hB hL
  rw [heq] at S
  obtain ⟨hd, hs, hc, hak⟩ := response_headAt S d0 d asked rfl hresp
  have htb : d.trailer_bounds = d0.trailer_bounds := by
    unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at hresp
    rw [bind_ok_iff] at hresp
    obtain ⟨st, -, hresp⟩ := hresp
    simp only [Result.ok.injEq] at hresp
    subst hresp
    rfl
  have hroom : respMax lim ≤ HEAD.val := by unfold respMax; omega
  have hshape := resp_head_shape lim ch hC hka h0 S hroom (by omega) hHU m hrun [] rfl hd
    (by rw [hs]; exact hsrv) (by rw [hak]; exact hask) (by simp; omega) hsegs
  obtain ⟨-, hA, hB', -⟩ := run_response_head_segments lim ch hC hka h0 d0 d m asked hask hresp
    hsrv hbnd hfits' hHU hS hH hsegs hrun
  have hquiet : ∀ (pre : List (List U8 × Step × Decoder HEAD LINES)) x o s1 post,
      outs = pre ++ (x, o, s1) :: post → (∀ a ∈ pre, Quiet a.2.1) →
      ∀ j y o' s', j < pre.length → outs[j]? = some (y, o', s') → Quiet o' := by
    intro pre x o s1 post he hpre j y o' s' hj hy
    rw [he, List.getElem?_append_left hj] at hy
    exact hpre _ (List.mem_of_getElem? hy)
  have hat : ∀ (pre : List (List U8 × Step × Decoder HEAD LINES)) x o s1 post,
      outs = pre ++ (x, o, s1) :: post → outs[pre.length]? = some (x, o, s1) := by
    intro pre x o s1 post he
    rw [he]
    simp
  refine ⟨fun hno a ha hev => ?_, fun sl fs kind ah hCH => ?_⟩
  · rcases hshape with hall | ⟨pre, x, o, s1, post, he, hpre, hnq, -, hstp, -⟩
    · rw [(hall a ha).1] at hev
      cases hev
    · have hpre' : ∀ a ∈ pre, Quiet a.2.1 := fun a h => (hpre a h).1
      by_cases ho : o.event = some .ResponseHead
      · obtain ⟨sl, fs, kind, ah, hch, -⟩ := hA pre.length x o s1
          (hat pre x o s1 post he) (hquiet pre x o s1 post he hpre') ho
        exact hno ⟨sl, fs, kind, ah, hch⟩
      · obtain ⟨hstop, -⟩ := Feed.Feeds.split hrun pre x o s1 post he
        obtain ⟨rfl, -⟩ := hstop (hstp ho)
        rw [he] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · rw [(hpre' a ha).1] at hev
          cases hev
        · exact ho hev
  · obtain ⟨i, o', ⟨⟨x', s', hx'⟩, hpre'⟩, hev'⟩ := hB' ⟨sl, fs, kind, ah, hCH⟩
    rcases hshape with hall | ⟨pre, x, o, s1, post, he, hpre, hnq, hk, hstp, hent⟩
    · have := (hall _ (List.mem_of_getElem? hx')).1
      simp only at this
      rw [this] at hev'
      cases hev'
    have hpq : ∀ a ∈ pre, Quiet a.2.1 := fun a h => (hpre a h).1
    have hi : i = pre.length := by
      rcases Nat.lt_trichotomy i pre.length with h | h | h
      · have := hquiet pre x o s1 post he hpq i x' o' s' h hx'
        rw [this.1] at hev'
        cases hev'
      · exact h
      · exact absurd (hpre' pre.length x o s1 h (hat pre x o s1 post he)) hnq
    subst hi
    rw [hat pre x o s1 post he] at hx'
    simp only [Option.some.injEq, Prod.mk.injEq] at hx'
    obtain ⟨e1, e2, e3⟩ := hx'
    subst e1 e2 e3
    obtain ⟨sl2, fs2, kind2, ah2, hch2, hsum, hreads⟩ :=
      hA pre.length x o s1 (hat pre x o s1 post he) (hquiet pre x o s1 post he hpq) hev'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := clientHead_unique hch2 hCH
    obtain ⟨hstopc, hcont, ⟨y, hy⟩, hxb⟩ := Feed.Feeds.split hrun pre x o s1 post he
    simp only [List.nil_append] at hy
    -- the octets taken up to the head's answer are the head's
    have htake : outs.take (pre.length + 1) = pre ++ [(x, o, s1)] := by
      rw [he, List.take_append, List.take_of_length_le (by omega)]
      simp
    rw [htake] at hsum
    have hlen : (Feed.taken took (pre ++ [(x, o, s1)])).length =
        (specBytes segs.flatten).length - ah.length := by
      have hk' := hk hev'
      rw [← hsum, Feed.taken_append, List.length_append, taken_full took pre (fun a h => (hpre a h).2),
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Feed.taken_cons,
        Feed.taken_nil, List.append_nil, List.length_take]
      have e : (List.map (fun e => took e.2.1) pre).sum =
          (List.map (fun (e : List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES) =>
            took e.2.1) pre).sum := rfl
      rw [e]
      omega
    obtain ⟨start, fls, hcomp, -⟩ := hCH
    obtain ⟨head, hw, -⟩ := headOf_complete_length ch false _ start fls ah hcomp
    have hrest : ∀ z, Feed.taken took (pre ++ [(x, o, s1)]) ++ z = segs.flatten →
        specBytes (Feed.taken took (pre ++ [(x, o, s1)])) = head ∧ specBytes z = ah := by
      intro z hz
      have e := congrArg specBytes hz
      rw [specBytes_app, hw] at e
      have hl : (specBytes (Feed.taken took (pre ++ [(x, o, s1)]))).length = head.length := by
        rw [specBytes_len, hlen, hw]
        simp
      exact List.append_inj e hl
    have hz0 : Feed.taken took (pre ++ [(x, o, s1)]) ++ (x.drop (took o) ++ y) = segs.flatten := by
      rw [← hy, Feed.taken_append]
      simp only [Feed.taken_cons, Feed.taken_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc (x.take _), List.take_append_drop]
    obtain ⟨hhead, -⟩ := hrest _ hz0
    have hxl : x.length ≤ Usize.max := by
      rcases hxb with h | ⟨g, hg, h⟩
      · simp only [List.length_nil] at h; omega
      · have := hsegs g hg; omega
    have hxl' : x.length < Usize.max := by
      rcases hxb with h | ⟨g, hg, h⟩
      · simp only [List.length_nil] at h
        have : 4294967295 ≤ Usize.max := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
        omega
      · have := hsegs g hg; omega
    obtain ⟨bytes, -, hR, -⟩ := hreads (Slice.from x hxl) (Slice.from_val x hxl)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hent hev'
    refine ⟨pre, x, o, s1, post, he, hpq, hev', hreads, e5, by rw [hhead, ← hw], ?_⟩
    have hK := hR.body
    -- the body after the head's answer
    have hnext : o.stop = none → ∃ segs1, Runs s1 (Http1DecoderRun.again o) (x.drop (took o))
        segs1 post d' ∧ specBytes (x.drop (took o) ++ segs1.flatten) = ah ∧
        (x.drop (took o)).length < Usize.max ∧ ∀ g ∈ segs1, g.length < Usize.max := by
      intro hst
      obtain ⟨segs1, hf', heq', hsub⟩ := hcont (by simp [Http1DecoderRun.stopped, hst])
      refine ⟨segs1, hf', (hrest _ ?_).2, by simp; omega, fun g hg => by
        have := hsegs g (hsub g hg); omega⟩
      rw [← List.nil_append segs.flatten, ← heq', Feed.taken_append]
      simp only [Feed.taken_cons, Feed.taken_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc (x.take _), List.take_append_drop]
    have hlast : o.stop.isSome = true → post = [] := fun h =>
      (hstopc (by simpa [Http1DecoderRun.stopped] using h)).1
    generalize hrk : s1.response.kind = rk at e6 hK
    cases rk <;> cases kind <;> simp only [Http1Bridge.Head.KindAgrees] at hK
    · -- no body
      have hs1 : o.stop = some s1.after := by simpa [Entered] using e6
      exact Or.inl ⟨hs1, hlast (by simp [hs1]), rfl⟩
    · have hs1 : o.stop = some s1.after := by simpa [Entered] using e6
      exact Or.inl ⟨hs1, hlast (by simp [hs1]), rfl⟩
    · have hs1 : o.stop = some s1.after := by simpa [Entered] using e6
      exact Or.inl ⟨hs1, hlast (by simp [hs1]), rfl⟩
    · -- chunked
      obtain ⟨hcs, hline, hst⟩ := e6
      obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
      obtain ⟨TP, hD⟩ := hTP s1 hcs e2 (e1.trans hc) e4 (e3.trans htb)
      refine Or.inr ⟨hst, _, hah, ?_, by simp [toClose]⟩
      rw [← hah]
      exact resp_chunked_body b s1 TP hD hcs e2 hline (by rw [hbm, e4]) _ _ _ hhl hsg hf'
    · -- until the close
      obtain ⟨hcs, hst⟩ := e6
      obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
      rename_i tcs
      have hb := resp_until_close_body b s1.after s1 hcs _ _ _ (Nat.le_of_lt hhl)
        (fun g hg => Nat.le_of_lt (hsg g hg)) hf' tcs
      refine Or.inr ⟨hst, _, hah, ?_, fun _ => hb.2⟩
      rw [← hah]
      exact hb.1
    · -- a length
      rename_i n mm
      subst hK
      rcases e6 with ⟨hz, hst⟩ | ⟨hz, hls, hst⟩
      · refine Or.inl ⟨hst, hlast (by simp [hst]), ?_⟩
        simp [bodyRun, hz]
      · obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
        refine Or.inr ⟨hst, _, hah, ?_, by simp [toClose]⟩
        rw [← hah]
        exact resp_length_body b s1 n (by omega) hls _ _ _ (Nat.le_of_lt hhl)
          (fun g hg => Nat.le_of_lt (hsg g hg)) hf'


end Http1DecoderResponse
