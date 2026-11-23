import Http1DecoderRespStep
import Http1DecoderHeadScan

/-! # A response head fed in segments cut anywhere

Every run of the client's decoder after `response(asked)` (`Http1DecoderRun.Runs`,
called as `rules.rs` calls `Decoder::step`), over the octets of a stream cut
into segments anywhere, for a decoder `Decoder::client` made for the limits
`lim` and the strict client choices `ch`:

* its first answer that reports anything reports `ResponseHead` or
  `RejectedResponse`;
* it reports `ResponseHead` only when the stream begins with a response head
  the client reads (`ClientHead`: the head `readResponse` of `Http1Decode`
  reads, `clientHead_iff`, with a Content-Length the client can count and at
  most `respMax lim` octets in all), the octets it took by then are that
  head's, `w.length - ah.length` in all, and the decoder then holds the head
  as the spec reads it (`ResponseHeadReads`);
* when the stream begins with such a head, its first answer reports
  `ResponseHead`;
* when no answer reports anything, the stream holds no complete head
  (`headOf ch false`).

`run_response_head_segments` takes nothing on trust about the scanner
(`scanSpec_tracks`). Every head whose status-line is no longer than a
request-line within the limits and whose header section is within
`maxHeader` octets is within `respMax lim` (`respMax_of_within`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

theorem not_complete_of_more_client {lim : Limits} {ch : Choices}
    (h0 : ch.emptyLinesBeforeResponse = 0) (hU : respMax lim ≤ Usize.max) {w : Bytes}
    (h : (ref (cltB lim) w).out = .more) : ∀ st fls ah, headOf ch false w ≠ .complete st fls ah := by
  intro st fls ah hc
  have hnd := ref_more_noDec (cltB lim) w h
  have hwl := clt_unsettled_le (respLim lim) Usize.max w w.length (Nat.le_refl _) hnd
  have hlen : w.length - ah.length ≤ (respLim lim).maxHeader + 1 := by omega
  have := clt_complete (respLim lim) Usize.max ch h0 w st fls ah hc hlen
    (by simp only [respLim]; unfold respMax at hU; omega)
  unfold cltB at h
  rw [h] at this
  cases this

/-- What a step on a segment that settles the head answers, in the words of
the whole stream `P ++ X`. -/
theorem settled_answer_client {lim : Limits} {ch : Choices} (h0 : ch.emptyLinesBeforeResponse = 0)
    (hU : respMax lim ≤ Usize.max) (method P X : Bytes)
    (hnm : (ref (cltB lim) P).out ≠ .more) (q : Bytes) (o : http1.decoder.Step)
    (hiff : o.event = some .ResponseHead ↔ ∃ sl fs kind ah, ClientHead lim ch method P sl fs kind ah)
    (hcons : o.event = some .ResponseHead →
      o.consumed.val + q.length = settledAt (cltB lim) P) :
    (o.event = some .ResponseHead →
      ∃ sl fs kind ah, ClientHead lim ch method P sl fs kind ah ∧
        ClientHead lim ch method (P ++ X) sl fs kind (ah ++ X) ∧
        o.consumed.val + q.length = (P ++ X).length - (ah ++ X).length) ∧
    ((∃ sl fs kind ah, ClientHead lim ch method (P ++ X) sl fs kind ah) →
      o.event = some .ResponseHead) := by
  refine ⟨fun hev => ?_, fun hacc => hiff.mpr ((clientHead_settled_iff h0 hU method P X hnm).mpr hacc)⟩
  obtain ⟨sl, fs, kind, ah, ha⟩ := hiff.mp hev
  refine ⟨sl, fs, kind, ah, ha, clientHead_append X ha, ?_⟩
  rw [hcons hev]
  have hd := clientHead_done h0 hU ha
  have := (clt_done (respLim lim) Usize.max ch h0 P _ hd).2.1
  unfold cltB
  rw [this]
  simp only [List.length_append]
  omega

/-- Every run of the client's decoder from a response head whose first
octets `q` came earlier, holding `h0'` of the current segment, over the
segments `segs` still to come; `w` is all of the head's octets. -/
theorem run_resp_head {HEAD LINES : Usize} (lim : Limits) (ch : Choices) (hC : StrictClient ch)
    (hka : ch.honorKeepAlive = true) (h0 : ch.emptyLinesBeforeResponse = 0)
    {bd : http1.lines.Bounds} (S : ScanSpec LINES (cltB lim) bd)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max) (m : Slice U8)
    {d : http1.decoder.Decoder HEAD LINES} {owed : Bool} {h0' : List U8} {segs : List (List U8)}
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d owed h0' segs outs d') :
    ∀ q : Bytes, owed = false → HeadAt S d q → d.server = false → http1.head.asked m = ok d.asked →
      h0'.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      let w := q ++ Http1ChunkLine.specBytes h0' ++ Http1ChunkLine.specBytes segs.flatten
      (∀ (i : Nat) x o s, outs[i]? = some (x, o, s) →
        (∀ (j : Nat) y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') → ¬ Quiet o →
        o.event = some .ResponseHead ∨ ∃ e, o.event = some (.RejectedResponse e)) ∧
      (∀ (i : Nat) x o s, outs[i]? = some (x, o, s) →
        (∀ (j : Nat) y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') →
        o.event = some .ResponseHead →
        ∃ sl fs kind ah, ClientHead lim ch (sb m) w sl fs kind ah ∧
          ((outs.take (i + 1)).map (fun e => Http1DecoderRun.took e.2.1)).sum + q.length =
            w.length - ah.length ∧
          ∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
            ResponseHeadReads ch bytes s.response (Array.to_slice s.rows) sl fs kind ∧
            s.fields.val = fs.length) ∧
      ((∃ sl fs kind ah, ClientHead lim ch (sb m) w sl fs kind ah) →
        ∃ i o, FirstAnswer outs i o ∧ o.event = some .ResponseHead) ∧
      ((∀ (j : Nat) y o s, outs[j]? = some (y, o, s) → Quiet o) →
        ∀ st fls ah, headOf ch false w ≠ .complete st fls ah) := by
  have hU : respMax lim ≤ Usize.max := by omega
  induction hrun with
  | idle s =>
    intro q _ hd _ _ _ _
    simp only [Http1ChunkLine.specBytes, List.map_nil, List.flatten_nil, List.append_nil]
    refine ⟨fun i x o s' hx => by simp at hx, fun i x o s' hx => by simp at hx,
      fun hacc => absurd hacc (not_clientHead_of_more h0 hU hd.more),
      fun _ => not_complete_of_more_client h0 hU hd.more⟩
  | arrive _ ih =>
    intro q hown hd hsrv hask hl0 hls
    have := ih q hown hd hsrv hask (hls _ (List.mem_cons_self ..))
      (fun x hx => hls x (List.mem_cons_of_mem _ hx))
    simpa [Http1ChunkLine.specBytes, List.flatten_cons, List.append_assoc] using this
  | @stop s s1 owed held segs x o hn hx hc hst =>
    intro q hown hd hsrv hask hl0 hls
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_response_head lim ch hC hka h0 S hroom h32 hHU s q hd hsrv m hask x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hc
    have hsb : sb x = Http1ChunkLine.specBytes held := by rw [sb_val, hx]
    have hnm : (ref (cltB lim) (q ++ sb x)).out ≠ .more := fun hm => by
      have := (hmo hm).2.1; simp [Http1DecoderRun.stopped, this] at hst
    obtain ⟨hshape, hiff, hcons⟩ := hset hnm
    obtain ⟨hA, hB⟩ := settled_answer_client h0 hU (sb m) _
      (Http1ChunkLine.specBytes segs.flatten) hnm q o hiff (fun he => (hcons he).1)
    simp only
    rw [← hsb]
    refine ⟨fun i y o' s' hy hpre _ => ?_, fun i y o' s' hy hpre hev => ?_,
      fun hacc => ⟨0, o, ⟨⟨_, _, rfl⟩, fun j _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, hB hacc⟩,
      fun hq => ?_⟩
    · have hi : i = 0 := by
        rcases i with _ | i
        · rfl
        · simp at hy
      subst hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact hshape
    · have hi : i = 0 := by
        rcases i with _ | i
        · rfl
        · simp at hy
      subst hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      obtain ⟨sl, fs, kind, ah, haP, ha, hlen⟩ := hA hev
      refine ⟨sl, fs, kind, _, ha, by simpa [Http1DecoderRun.took] using hlen, fun xs hxs => ?_⟩
      have e : xs = x := slice_eq (by rw [hxs, hx])
      subst e
      exact (hcons hev).2 sl fs kind ah haP
    · have := (hq 0 _ _ _ rfl).2
      simp [Http1DecoderRun.stopped, this] at hst
  | @step s s1 s' owed held segs x o outs hn hx hc hst _ ih =>
    intro q hown hd hsrv hask hl0 hls
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_response_head lim ch hC hka h0 S hroom h32 hHU s q hd hsrv m hask x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hc
    have hsb : sb x = Http1ChunkLine.specBytes held := by rw [sb_val, hx]
    simp only
    rw [← hsb]
    by_cases hq : Quiet o
    · -- the head goes on in the next segment
      have hm : (ref (cltB lim) (q ++ sb x)).out = .more := by
        apply Classical.byContradiction
        intro hnm
        rcases (hset hnm).1 with h | ⟨e, h⟩ <;> rw [hq.1] at h <;> cases h
      obtain ⟨-, -, htk, hd', hsrv', hask'⟩ := hmo hm
      have hdrop : held.drop (Http1DecoderRun.took o) = [] := by
        rw [List.drop_eq_nil_iff, Http1DecoderRun.took, htk, hx]
      have hag : Http1DecoderRun.again o = false := by simp [Http1DecoderRun.again, hq.1]
      have := ih (q ++ sb x) hag hd' (by rw [hsrv']; exact hsrv) (by rw [hask']; exact hask)
        (by rw [hdrop]; simp; omega) hls
      rw [hdrop] at this
      simp only [Http1ChunkLine.specBytes, List.map_nil, List.append_nil] at this
      obtain ⟨iS, iA, iB, iC⟩ := this
      have hlx : (sb x).length = Http1DecoderRun.took o := by
        rw [sb_length, Http1DecoderRun.took, htk]
      refine ⟨fun i y o' s'' hy hpre hnq => ?_, fun i y o' s'' hy hpre hev => ?_,
        fun hacc => ?_, fun hall => ?_⟩
      · rcases i with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨-, rfl, -⟩ := hy
          exact absurd hq hnq
        · exact iS j y o' s'' (by simpa using hy) (fun j' y' o'' s3 hj hj' =>
            hpre (j' + 1) y' o'' s3 (by omega) (by simpa using hj')) hnq
      · rcases i with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨-, rfl, -⟩ := hy
          rw [hq.1] at hev; cases hev
        · obtain ⟨sl, fs, kind, ah, ha, hlen, hrd⟩ := iA j y o' s''
            (by simpa using hy) (fun j' y' o'' s3 hj hj' =>
              hpre (j' + 1) y' o'' s3 (by omega) (by simpa using hj')) hev
          refine ⟨sl, fs, kind, ah, ha, ?_, hrd⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append] at hlen ⊢
          simp only [Http1Bridge.sb, Http1ChunkLine.specBytes, List.length_map,
            Http1DecoderRun.took] at hlen hlx ⊢
          omega
      · obtain ⟨j, o', ⟨⟨y, s'', hy⟩, hpre⟩, hev⟩ := iB hacc
        refine ⟨j + 1, o', ⟨⟨y, s'', by simpa using hy⟩, fun j' y' o'' s3 hj hj' => ?_⟩, hev⟩
        rcases j' with _ | j'
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj'
          obtain ⟨-, rfl, -⟩ := hj'
          exact hq
        · exact hpre j' y' o'' s3 (by omega) (by simpa using hj')
      · exact iC (fun j y o' s3 hj => hall (j + 1) y o' s3 (by simpa using hj))
    · -- this step settles the head
      have hnm : (ref (cltB lim) (q ++ sb x)).out ≠ .more := fun hm =>
        hq ⟨(hmo hm).1, (hmo hm).2.1⟩
      obtain ⟨hshape, hiff, hcons⟩ := hset hnm
      obtain ⟨hA, hB⟩ := settled_answer_client h0 hU (sb m) _
        (Http1ChunkLine.specBytes segs.flatten) hnm q o hiff (fun he => (hcons he).1)
      refine ⟨fun i y o' s'' hy hpre _ => ?_, fun i y o' s'' hy hpre hev => ?_,
        fun hacc => ⟨0, o, ⟨⟨_, _, rfl⟩, fun j _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, hB hacc⟩,
        fun hall => absurd (hall 0 _ _ _ rfl) hq⟩
      · rcases i with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl, rfl⟩ := hy
          exact hshape
        · exact absurd (hpre 0 _ _ _ (by omega) rfl) hq
      · rcases i with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl, rfl⟩ := hy
          obtain ⟨sl, fs, kind, ah, haP, ha, hlen⟩ := hA hev
          refine ⟨sl, fs, kind, _, ha, by simpa [Http1DecoderRun.took] using hlen,
            fun xs hxs => ?_⟩
          have e : xs = x := slice_eq (by rw [hxs, hx])
          subst e
          exact (hcons hev).2 sl fs kind ah haP
        · exact absurd (hpre 0 _ _ _ (by omega) rfl) hq

theorem ref_nil_more_client (lim : Limits) : (ref (cltB lim) []).out = .more := by
  have hf : first (cltB lim) [] = none :=
    (first_none_iff _ _).mpr (fun k h1 h2 => by simp at h2; omega)
  rw [ref_none hf]
  simp [endVerdict, split_nil, Http1BridgeLinesFacts.lineOver, clean]

/-- A response decoder after `response(asked)`: in a head, with nothing read
yet, the method `asked` kept. -/
theorem response_headAt {HEAD LINES : Usize} {lim : Limits} {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (cltB lim) bd) (d0 d : http1.decoder.Decoder HEAD LINES)
    (asked : http1.head.Asked) (hbd : d0.head_bounds = bd)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d) :
    HeadAt S d [] ∧ d.server = d0.server ∧ d.config = d0.config ∧ d.asked = asked := by
  unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at hresp
  rw [bind_ok_iff] at hresp
  obtain ⟨st, hst, hresp⟩ := hresp
  simp only [Result.ok.injEq] at hresp
  subst hresp
  exact ⟨⟨rfl, hbd, ref_nil_more_client lim, Or.inl ⟨rfl, rfl, S.fresh st _ hst⟩⟩, rfl, rfl, rfl⟩

/-- Every run of a response decoder made by `Decoder::client` after
`response(asked)`, `asked` standing for the request method `m`
(`head::asked`), over the octets of a stream cut into segments anywhere, for
the limits `lim` its configuration has (`fn bounds`, `fn fits`) and the strict
client choices `ch`:

* its first answer that reports anything reports `ResponseHead` or
  `RejectedResponse`;
* it reports `ResponseHead` only when the stream begins with a response head
  the client reads (`ClientHead`; `clientHead_iff` says it in the words of
  `readResponse`), the octets it took by then are that head's,
  `w.length - ah.length` in all, and the decoder then holds the head as the
  spec reads it (`ResponseHeadReads`, over `Decoder::octets` of that call's
  segment, one row per field);
* when the stream begins with such a head, its first answer reports
  `ResponseHead`;
* when no answer reports anything, the stream holds no complete head.

Segments are slices, shorter than `usize::MAX`, and so is `HEAD` with two
octets more. -/
theorem run_response_head_segments {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (d0 d : http1.decoder.Decoder HEAD LINES) (m : Slice U8) (asked : http1.head.Asked)
    (hask : http1.head.asked m = ok asked)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d)
    (hsrv : d0.server = false)
    (hbnd : http1.decoder.bounds d0.config.limits false true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits false HEAD.val LINES.val)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (hS : d0.config.limits.max_status_line.val = lim.maxStatusLine)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d false [] segs outs d') :
    let w := Http1ChunkLine.specBytes segs.flatten
    (∀ (i : Nat) x o s, outs[i]? = some (x, o, s) →
      (∀ (j : Nat) y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') → ¬ Quiet o →
      o.event = some .ResponseHead ∨ ∃ e, o.event = some (.RejectedResponse e)) ∧
    (∀ (i : Nat) x o s, outs[i]? = some (x, o, s) →
      (∀ (j : Nat) y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') →
      o.event = some .ResponseHead →
      ∃ sl fs kind ah, ClientHead lim ch (sb m) w sl fs kind ah ∧
        ((outs.take (i + 1)).map (fun e => Http1DecoderRun.took e.2.1)).sum = w.length - ah.length ∧
        ∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
          ResponseHeadReads ch bytes s.response (Array.to_slice s.rows) sl fs kind ∧
          s.fields.val = fs.length) ∧
    ((∃ sl fs kind ah, ClientHead lim ch (sb m) w sl fs kind ah) →
      ∃ i o, FirstAnswer outs i o ∧ o.event = some .ResponseHead) ∧
    ((∀ (j : Nat) y o s, outs[j]? = some (y, o, s) → Quiet o) →
      ∀ st fls ah, headOf ch false w ≠ .complete st fls ah) := by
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
  obtain ⟨hd, hs, -, hak⟩ := response_headAt S d0 d asked rfl hresp
  have hroom : respMax lim ≤ HEAD.val := by unfold respMax; omega
  have := run_resp_head lim ch hC hka h0 S hroom (by omega) hHU m hrun [] rfl hd
    (by rw [hs]; exact hsrv) (by rw [hak]; exact hask) (by simp; omega) hsegs
  simpa [Http1ChunkLine.specBytes] using this

end Http1Rfc

#print axioms Http1Rfc.not_complete_of_more_client
#print axioms Http1Rfc.settled_answer_client
#print axioms Http1Rfc.run_resp_head
#print axioms Http1Rfc.run_response_head_segments
