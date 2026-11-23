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
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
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
  obtain ⟨h1, -, h3, -, -, -⟩ := hfits
  have hU : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hB := bounds_shape d0.config.limits false true d0.head_bounds hbnd
  have heq := lbOf_client d0.config.limits d0.head_bounds lim hbnd (by omega) hT hM hH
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
    hsrv hbnd hfits' hHU hT hM hH hsegs hrun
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
    w.length - ah.length ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 12) ∧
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
      ∀ k (hk : k < resp.headers.length), ∃ row, s.rows.val[k]? = some row ∧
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
    (hRH : ResponseHeadReads ch bytes s.response (Array.to_slice s.rows) sl fs kind)
    (hfl : s.fields.val = fs.length) :
    (resp.version = ⟨s.response.version.major.val, s.response.version.minor.val⟩ ∧
      resp.status = s.response.status.val ∧
      resp.reason = ((bytes.val.take s.response.reason.end.val).drop
        s.response.reason.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
      resp.headers.length = s.fields.val ∧
      ∀ k (hk : k < resp.headers.length), ∃ row, s.rows.val[k]? = some row ∧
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
  have hrows : (Array.to_slice s.rows).val = s.rows.val := by simp [Array.to_slice]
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
      (specBytes w).length - ah'.length ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 12 := by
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
  unfold http1.decoder.Decoder.client http1.decoder.Decoder.new at h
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
    simp only [Result.ok.injEq, Option.some.injEq] at h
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
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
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
  refine ⟨response_exists lim ch hC hka h0 d0 d m asked hask hresp hsrv hbnd hfits hHU hT hM hH
    (fun d1 h1 h2 h3 h4 h5 => (hTP d1 h1 h2 h3 h4 h5).elim fun TP _ =>
      ⟨clientBody lim, by rw [hbm, h4], ⟨TP⟩⟩) segs hsegs, fun outs d' hrun => ?_⟩
  have hR := response_reads lim ch hC hka h0 (clientBody lim) hbm d0 d m asked hask hresp hsrv hbnd
    hfits hHU hT hM hH hTP hsegs hrun
  have hfit := Http1DecoderRequest.answers_fit hrun hsegs
  exact ⟨fun resp after hD => delivered_recv hC hR hfit hD,
    fun resp after hRR hW => recv_delivered hC hR hfit hRR hW⟩

end Http1DecoderResponse

#print axioms Http1DecoderResponse.response_reads
#print axioms Http1DecoderResponse.delivered_recv
#print axioms Http1DecoderResponse.recv_delivered
#print axioms Http1DecoderResponse.client_response_of
