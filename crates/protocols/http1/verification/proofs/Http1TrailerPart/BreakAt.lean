import Http1DecoderChunked
import Http1DecoderHeadScan
import Http1TrailerRuled
import Http1TrailerOver
import Http1TrailerVerdict
import Http1TrailerStop
import Http1TrailerEnd
import Http1DecoderRequest
import Http1DecoderResponse

/-! # The trailer section of a chunked body, over every cut of the stream

`Http1DecoderChunked.chunked_runs` holds for any account of the trailer
section (`TrailerPart`). This file gives the one the decoder has
(`trailerPart`): in the trailer section the decoder holds the octets `T`
(`TAt`): none yet, read where they are; or all of them in its buffer, with the
lines scanner tracking them (`Tracks`) and the trailer check kept (`CheckOk`).
A call in the trailer section (`decoder.rs` `Decoder::trailers`) reads the
octets on: while the reference (`trailerRun`) reads a section that can still
end, it takes the whole segment and holds the octets; when the section ends
it reports `EndBody`, having taken the section's octets, and its fields and
`field` read the reference's trailer fields (`TDone`); otherwise it stops
with the error at the octet that first breaks the section, or for a client
over its limits gives up with no event (`StopOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts
open Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1DecoderRun Http1DecoderChunks Http1DecoderChunked
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerPart

set_option autoImplicit false

variable {HEAD LINES : Usize} (b : BodyLimits) (d0 : Decoder HEAD LINES)

/-- The bounds of `d0`'s trailer section, as the reference of the lines reads
them. -/
abbrev TB : LB := trLB d0.server d0.config.limits.max_trailer.val d0.config.limits.max_field_line.val

/-- What the decoder `d` holds of the trailer section, its octets `T` so far:
none, with a fresh scanner and check; or all of them in its buffer, the
scanner tracking them, the check kept. In both, the reference reads a section
that can still end. -/
def TAt (d : Decoder HEAD LINES) (T : List U8) : Prop :=
  (∀ c, trailerRun d0.server b c (specBytes T) = .more c) ∧
  ((T = [] ∧ d.buffered = false ∧ http1.lines.Scanner.new false = ok d.scanner ∧
      d.check = http1.decoder.TrailerCheck.NEW) ∨
    (T ≠ [] ∧ d.buffered = true ∧ d.filled.val = T.length ∧ d.buffer.val.take T.length = T ∧
      ∃ s ls t, Rel d.scanner d.rows s ∧ WF (specBytes T) LINES.val s ∧
        Ready (TB d0) (specBytes T) s ∧ split (specBytes T) = some (ls, t) ∧
        CheckOk (specBytes T) ls s.line s.pos d.check))

/-- A call that ends the body: `EndBody` and what follows the message, and the
reference reads, in the octets taken so far, a whole body with the content
reported and the trailer fields the decoder holds. -/
def TDone (P C x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  o.event = some .EndBody ∧ o.stop = some d0.after ∧
    ∃ tr, Http1DecoderRequest.TrailersRead d1 x tr ∧ chunkedRun d0.server b (specBytes (P ++ x.take (took o))) = .done (specBytes C) tr []

/-- The decoder `d0` read the chunked body's head with these limits: its trailer
bounds are `fn bounds`'s, its buffer and rows hold every section within the
limits (`fn fits`), positions up to four past its buffer fit a `usize`, and `b`
bounds the trailer section as the decoder does. -/
structure Ctx : Prop where
  bounds : http1.decoder.bounds d0.config.limits d0.server false = ok d0.trailer_bounds
  fits : Http1BridgeDecoder.Fits d0.config.limits d0.server HEAD.val LINES.val
  head : HEAD.val + 4 ≤ Usize.max
  trailer : b.maxTrailer = d0.config.limits.max_trailer.val
  line : b.maxFieldLine = d0.config.limits.max_field_line.val

/-- Reading the section needs the configured storage but no additional
space for positions beyond it. -/
structure Layout : Prop where
  bounds : http1.decoder.bounds d0.config.limits d0.server false = ok d0.trailer_bounds
  fits : Http1BridgeDecoder.Fits d0.config.limits d0.server HEAD.val LINES.val
  trailer : b.maxTrailer = d0.config.limits.max_trailer.val
  line : b.maxFieldLine = d0.config.limits.max_field_line.val

theorem Ctx.layout {b d0} (hc : Ctx (HEAD := HEAD) (LINES := LINES) b d0) : Layout b d0 :=
  ⟨hc.bounds, hc.fits, hc.trailer, hc.line⟩

/-- Only the report of which error came first needs positions past the
last byte. A stop always ends the read. -/
def Report (P C x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  HEAD.val + 4 ≤ Usize.max → TDone b d0 P C x o d1

theorem run_nil (server : Bool) (c : Bytes) : trailerRun server b c [] = .more c := by
  unfold trailerRun
  simp [scanFieldLines, readLine, trailerPart, fieldLineTooLongB, fieldLineTooLongGo,
    trailerLinesOk, trailerTailOk, startsWs, fieldHeadPrefixOk]

theorem tat_start (d : Decoder HEAD LINES) (h : TrailerStart d) : TAt b d0 d [] := by
  obtain ⟨-, hsc, hbuf, -, -, hck⟩ := h
  exact ⟨fun c => run_nil b d0.server c, Or.inl ⟨rfl, hbuf, hsc, hck⟩⟩

theorem tat_more (d : Decoder HEAD LINES) (T : List U8) (h : TAt b d0 d T) (c : Bytes) :
    trailerRun d0.server b c (specBytes T) = .more c := h.1 c

/-! ## The scanner of the trailer section -/

variable {b d0}

theorem tr_lb (hc : Layout b d0) : lbOf false d0.trailer_bounds = TB d0 :=
  lbOf_trailer d0.config.limits d0.server d0.trailer_bounds hc.bounds

/-- The decoder's buffer holds every trailer section's octets no prefix of
which settles it. -/
theorem tr_room (hc : Layout b d0) (w : Bytes) (n : Nat) (hn : n ≤ w.length)
    (hnd : NoDec (TB d0) w n) : n < HEAD.val := by
  have h1 : NoDec (TB d0) (w.take n) (w.take n).length := by
    rw [List.length_take, Nat.min_eq_left hn]
    exact (noDec_take _ w n n (Nat.le_refl _)).mpr hnd
  have := Http1TrailerVerdict.tr_unsettled_le (w.take n) h1
  rw [List.length_take, Nat.min_eq_left hn] at this
  have := hc.fits.2.2.1
  omega

/-- The lines scanner meets `ScanSpec` with the trailer bounds. -/
def trScan (hc : Layout b d0) : Http1Rfc.ScanSpec LINES (TB d0) d0.trailer_bounds where
  Inv := fun q st rows => Tracks (TB d0) q st rows
  Stop := Http1Rfc.StopAt (TB d0)
  fresh := fun st rows h => by
    have hB := bounds_shape d0.config.limits d0.server false d0.trailer_bounds hc.bounds
    have hL := bounds_capacity d0.config.limits d0.server false d0.trailer_bounds HEAD.val
      LINES.val hc.fits hc.bounds
    have h' := (Http1Rfc.scanSpec_tracks false _ hB hL).fresh st rows
    simp only [Http1Rfc.scanSpec_tracks] at h'
    rw [tr_lb hc] at h'
    exact h' h
  scan := fun q st rows bytes h hq => by
    have hB := bounds_shape d0.config.limits d0.server false d0.trailer_bounds hc.bounds
    have hL := bounds_capacity d0.config.limits d0.server false d0.trailer_bounds HEAD.val
      LINES.val hc.fits hc.bounds
    have h' := (Http1Rfc.scanSpec_tracks false _ hB hL).scan q st rows bytes
    simp only [Http1Rfc.scanSpec_tracks] at h'
    rw [tr_lb hc] at h'
    exact h' h hq

theorem advance_trailers (d : Decoder HEAD LINES) (seg : Slice U8) (out : Step)
    (hs : d.state = .Trailers) :
    http1.decoder.Decoder.advance d seg out = http1.decoder.Decoder.trailers d seg out := by
  rw [Http1DecoderBody.advance_eq, hs]

/-! ## The scan of a call -/

theorem lift_bind {α β : Type} (x : α) (f : α → Result β) : (do let s ← lift x; f s) = f x := by
  simp only [lift, Std.bind_ok]

theorem part_buffer (buffer : Std.Array U8 HEAD) (filled : Usize) (hf : filled.val ≤ HEAD.val) :
    ∃ bt, http1.class.part (Array.to_slice buffer) 0#usize filled = ok bt ∧
      bt.val = buffer.val.take filled.val := by
  obtain ⟨bt, hbt, hbtv⟩ := Http1Bridge.part_spec (Array.to_slice buffer) 0#usize filled
  refine ⟨bt, hbt, ?_⟩
  rw [hbtv]
  have hl : buffer.val.length = HEAD.val := buffer.property
  simp [Http1Bridge.range, Array.to_slice, hl, hf]


/-- `Decoder::scan` in the trailer section, on the octets `rest` of the segment
not yet taken, the decoder holding the octets `T`: with `W` all the octets of
the section so far, while the reference of the lines settles nothing in `W`
the decoder holds them all, scanner tracking; otherwise the verdict is
`ref`'s on `W`, the scanner stopped as `StopAt` says on the octets `W'` it
scanned, and the decoder reads (`bytes`, `octets`) those octets, or for a
section that ended, at least the section. -/
theorem scan_tr (hc : Layout b d0) (d : Decoder HEAD LINES) (T : List U8) (hS : Same d0 d)
    (hT : TAt b d0 d T) (x : Slice U8) (k : Usize) (rest : Slice U8)
    (hrv : rest.val = x.val.drop k.val) :
    ∃ found taken d1, http1.decoder.Decoder.scan d rest d.trailer_bounds =
        ok ((found, taken), d1) ∧ taken.val ≤ rest.val.length ∧
      ∃ d2 : Decoder HEAD LINES, d2 = (if d.buffered then d1 else { d1 with origin := k }) ∧
      (∃ sc rows buffer filled buffered origin,
        d2 = { d with scanner := sc, rows := rows, buffer := buffer, filled := filled,
                      buffered := buffered, origin := origin }) ∧
      ∃ bytes : Slice U8, (if d2.buffered then
          (do let s ← lift (Array.to_slice d2.buffer); http1.class.part s 0#usize d2.filled)
        else ok rest) = ok bytes ∧
      (∀ xs : Slice U8, xs.val = x.val → http1.decoder.Decoder.octets d2 xs = ok bytes) ∧
      ((ref (TB d0) (specBytes T ++ sb rest)).out = .more → found = .More ∧
        taken.val = rest.val.length ∧ d2.buffered = true ∧
        d2.filled.val = T.length + rest.val.length ∧
        d2.buffer.val.take (T.length + rest.val.length) = T ++ rest.val ∧
        sb bytes = specBytes T ++ sb rest ∧
        Tracks (TB d0) (specBytes T ++ sb rest) d2.scanner d2.rows) ∧
      ((ref (TB d0) (specBytes T ++ sb rest)).out ≠ .more →
        outOf found = (ref (TB d0) (specBytes T ++ sb rest)).out ∧
        ∃ W', W' <+: specBytes T ++ sb rest ∧ specBytes T <+: W' ∧
          ref (TB d0) W' = ref (TB d0) (specBytes T ++ sb rest) ∧
          Http1Rfc.StopAt (TB d0) (specBytes T) W' found d2.scanner d2.rows ∧
          ((∀ n, found ≠ .End n ∧ found ≠ .EndOver n) → sb bytes = W') ∧
          (∀ n, found = .End n → taken.val + T.length = n.val ∧
            (specBytes T ++ sb rest).take n.val <+: sb bytes ∧
            sb bytes <+: specBytes T ++ sb rest ∧
            (d2.buffered = true → d2.filled.val = n.val ∧ (sb bytes).length = n.val))) := by
  have hTB : d.trailer_bounds = d0.trailer_bounds := hS.2.2.2
  let S := trScan hc
  rcases hT.2 with ⟨rfl, hbuf, hsc, -⟩ | ⟨hTne, hbuf, hfill, hbufT, s0, ls0, t0, hrel0, hwf0,
    hready0, hsplit0, -⟩
  · -- nothing held: the scanner reads the octets where they are
    have hinv : S.Inv [] d.scanner d.rows := S.fresh d.scanner d.rows hsc
    obtain ⟨found, taken, d', hscan, count, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      Http1Rfc.scan_in_place S d rest hbuf hinv (tr_room hc)
    have small : taken.val ≤ rest.val.length := by
      by_cases hm : (ref (TB d0) (sb rest)).out = .more
      · exact (hmore hm).2.1.le
      · exact Http1Rfc.StopAt.within (hset hm).2.2.2.2 count
    refine ⟨found, taken, _, by rw [hTB]; exact hscan, small, _, rfl, ?_⟩
    simp only [hbuf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨sc, rows, buffer, filled, buffered, k, rfl⟩, ?_⟩
    simp only [List.nil_append, List.length_nil, Nat.zero_add, specBytes] at hmore hset ⊢
    have hoct_rest : ∀ xs : Slice U8, xs.val = x.val → http1.class.tail xs k = ok rest := by
      intro xs hxs
      obtain ⟨tl, htl, htlv⟩ := Http1Bridge.tail_spec xs k
      rw [htl]
      congr 1
      exact Slice.ext tl rest (by rw [htlv, hxs, hrv])
    by_cases hm : (ref (TB d0) (sb rest)).out = .more
    · obtain ⟨rfl, htk, hb1, hf1, hbuf1, hinv1⟩ := hmore hm
      obtain ⟨bt, hbt, hbtv⟩ := part_buffer buffer filled (by
        have := buffer.property; have : rest.val.length ≤ buffer.val.length := by
          rw [← hbuf1]; simp
        omega)
      have hbtv' : bt.val = rest.val := by rw [hbtv, hf1, hbuf1]
      have hbe : (if buffered = true then
          (do let s ← lift (Array.to_slice buffer); http1.class.part s 0#usize filled)
          else ok rest) = ok bt := by
        rw [ite_t hb1, lift_bind]; exact hbt
      refine ⟨bt, hbe, fun xs _ => ?_, fun _ => ⟨rfl, htk, hb1, hf1, ?_,
        Http1Rfc.sb_eq hbtv', hinv1⟩, fun h => absurd hm h⟩
      · rw [Http1DecoderBody.octets_eq]
        dsimp only
        rw [ite_t hb1, lift_bind]; exact hbt
      · simpa using hbuf1
    · obtain ⟨hout, -, hb1, hat, hstop⟩ := hset hm
      refine ⟨rest, by rw [ite_f (by simp [hb1])], fun xs hxs => ?_, fun h => absurd h hm, fun _ =>
        ⟨hout, sb rest, List.prefix_refl _, List.nil_prefix, rfl, hstop, fun _ => rfl,
          fun n hn => ⟨?_, List.take_prefix _ _, List.prefix_refl _,
            fun h => by simp [hb1] at h⟩⟩⟩
      · rw [Http1DecoderBody.octets_eq]
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        exact hoct_rest xs hxs
      · subst hn
        simpa using hat n (Or.inl rfl)
  · -- the section's first octets are held: the scanner goes on in the buffer
    have hinv : S.Inv (specBytes T) d.scanner d.rows := ⟨s0, hrel0, hwf0, hready0⟩
    have hqd : NoDec (TB d0) (specBytes T) (specBytes T).length := hready0.2.1
    have hqH : (specBytes T).length ≤ HEAD.val := by
      have := tr_room hc (specBytes T) _ le_rfl hqd; omega
    have hqH' : T.length ≤ HEAD.val := by rw [← Http1DecoderChunks.sb_length]; exact hqH
    have hq : specBytes (d.buffer.val.take (specBytes T).length) = specBytes T := by
      rw [Http1DecoderChunks.sb_length, hbufT]
    obtain ⟨found, taken, d', hscan, count, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      Http1Rfc.scan_buffered S d rest (specBytes T) hbuf 
        (by rw [Http1DecoderChunks.sb_length, hfill]) hq hinv
        hqd (tr_room hc) hqH
    refine ⟨found, taken, _, by rw [hTB]; exact hscan, count, _, rfl, ?_⟩
    simp only [hbuf, ↓reduceIte]
    refine ⟨⟨sc, rows, buffer, filled, true, d.origin, by simp [← hbuf]⟩, ?_⟩
    simp only [Http1DecoderChunks.sb_length] at hmore hset ⊢
    have hfl : ∀ m, filled.val = m → m ≤ HEAD.val →
        ∃ bt, http1.class.part (Array.to_slice buffer) 0#usize filled = ok bt ∧
          bt.val = buffer.val.take m := by
      intro m hm hmH
      obtain ⟨bt, hbt, hbtv⟩ := part_buffer buffer filled (by omega)
      exact ⟨bt, hbt, by rw [hbtv, hm]⟩
    by_cases hm : (ref (TB d0) (specBytes T ++ sb rest)).out = .more
    · obtain ⟨rfl, htk, hf1, hbuf1, hinv1⟩ := hmore hm
      have hWH : (specBytes T ++ sb rest).length ≤ HEAD.val := by
        have := tr_room hc _ _ le_rfl (Http1Rfc.ref_more_noDec _ _ hm); omega
      rw [List.length_append, Http1DecoderChunks.sb_length, Http1BridgeLines.sb_length] at hWH
      obtain ⟨bt, hbt, hbtv⟩ := hfl _ hf1 hWH
      have hbuf2 : buffer.val.take (T.length + rest.val.length) = T ++ rest.val :=
        Http1ChunkLine.specBytes_inj (by rw [hbuf1]; simp [sb])
      have hbe : (if true = true then
          (do let s ← lift (Array.to_slice buffer); http1.class.part s 0#usize filled)
          else ok rest) = ok bt := by
        rw [ite_t rfl, lift_bind]; exact hbt
      refine ⟨bt, hbe, fun xs _ => ?_, fun _ => ⟨rfl, htk, trivial, hf1, hbuf2,
        ?_, hinv1⟩, fun h => absurd hm h⟩
      · rw [Http1DecoderBody.octets_eq]
        exact hbe
      · rw [show sb bt = specBytes bt.val from rfl, hbtv, hbuf2]; simp [sb]
    · obtain ⟨hout, ⟨bt, hbt, -, -⟩, hend, hstop, hnend⟩ := hset hm
      have hbe : (if true = true then
          (do let s ← lift (Array.to_slice buffer); http1.class.part s 0#usize filled)
          else ok rest) = ok bt := by
        rw [ite_t rfl, lift_bind]; exact hbt
      refine ⟨bt, hbe, fun xs _ => ?_, fun h => absurd h hm, fun _ => ⟨hout,
        _, List.take_prefix _ _, ?_, ?_, hstop, fun hne => ?_, fun n hn => ?_⟩⟩
      · rw [Http1DecoderBody.octets_eq]
        exact hbe
      · rw [List.take_append, List.take_of_length_le (by rw [Http1DecoderChunks.sb_length]; omega)]
        exact List.prefix_append _ _
      · exact (Http1Rfc.ref_room (TB d0) HEAD.val (tr_room hc) _ _ (by
          rw [List.length_append, Http1DecoderChunks.sb_length, Http1BridgeLines.sb_length]; omega)).1
      · obtain ⟨hf2, hb2⟩ := hnend hne
        obtain ⟨bt', hbt', hbtv'⟩ := part_buffer buffer filled (by omega)
        rw [hbt] at hbt'
        obtain rfl : bt = bt' := by simpa using hbt'
        rw [show sb bt = specBytes bt.val from rfl, hbtv', ← hb2, hf2]
      · obtain ⟨htk, hf2, hb2, -⟩ := hend ⟨n, Or.inl hn⟩
        have hsn : Http1Rfc.Lines.settledAt (TB d0) (specBytes T ++ sb rest) = n.val := by
          have hr : (ref (TB d0) (specBytes T ++ sb rest)).out = .done n.val := by
            rw [← hout, hn]; rfl
          obtain ⟨kk, v, hf⟩ := Http1Rfc.first_of_done _ _ n.val (Or.inl hr)
          rw [Http1Rfc.Lines.settledAt_some hf]
          obtain ⟨h1, h2, h3, -⟩ := (first_some_iff _ _ kk v).mp hf
          rw [Http1Rfc.Lines.ref_some hf] at hr
          simp only at hr
          rw [hr] at h3
          have := Http1Rfc.verdictAt_done_len _ _ _ (Or.inl h3)
          rw [List.length_take] at this; omega
        obtain ⟨bt', hbt', hbtv'⟩ := part_buffer buffer filled (by
          rw [hf2, hsn]
          have hr : (ref (TB d0) (specBytes T ++ sb rest)).out = .done n.val := by
            rw [← hout, hn]; rfl
          obtain ⟨kk, v, hf⟩ := Http1Rfc.first_of_done _ _ n.val (Or.inl hr)
          obtain ⟨h1, h2, -, h4⟩ := (first_some_iff _ _ kk v).mp hf
          have := tr_room hc _ (kk - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
          have : kk = n.val := by
            rw [← hsn, Http1Rfc.Lines.settledAt_some hf]
          omega)
        rw [hbt] at hbt'
        obtain rfl : bt = bt' := by simpa using hbt'
        have hsb : sb bt = (specBytes T ++ sb rest).take n.val := by
          rw [show sb bt = specBytes bt.val from rfl, hbtv', hb2, hsn]
        have hnW : n.val ≤ (specBytes T ++ sb rest).length := by
          rw [← hsn]; exact Http1Rfc.Lines.srv_settledAt_le _ _
        refine ⟨by rw [← hsn]; omega, by rw [hsb], by rw [hsb]; exact List.take_prefix _ _,
          fun _ => ⟨by rw [hf2, hsn], by rw [← Http1BridgeLines.sb_length, hsb, List.length_take]; omega⟩⟩

/-! ## Facts the call uses -/

/-- The check kept stays true of more octets, more lines, a later unfinished
line and more octets read. -/
theorem checkOk_grow {W W' : Bytes} {ls ls' : List Bytes} {line line' pos pos' : Nat}
    {c : http1.decoder.TrailerCheck} (h : CheckOk W ls line pos c) (hW : W <+: W')
    (hls : ls <+: ls') (hl : line ≤ line') (hlm : line' < Usize.max) (hp : pos ≤ pos')
    (hpW : pos ≤ W.length) :
    CheckOk W' ls' line' pos' c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨le_trans h1 hls.length_le, fun i hi hic => ?_, ?_, fun he => ?_⟩
  · have hi' : i < ls.length := by omega
    have := h2 i hi' hic
    rwa [List.IsPrefix.getElem hls hi'] at this
  · rcases h3 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · have hel : c.line.val = line := by
      rcases h3 with h | h
      · omega
      · omega
    obtain ⟨k1, k2, k3, k4⟩ := h4 hel
    have hl' : line = line' := by omega
    subst hl'
    have hWt : ∀ m, m ≤ W.length → W'.take m = W.take m := by
      intro m hm
      obtain ⟨u, rfl⟩ := hW
      rw [List.take_append_of_le_length hm]
    refine ⟨k1, by omega, by rw [hWt _ (by omega)]; exact k3, fun hn => ?_⟩
    obtain ⟨n1, n2, n3⟩ := k4 hn
    refine ⟨n1, by omega, ?_⟩
    obtain ⟨u, rfl⟩ := hW
    rw [List.getElem?_append_left (by omega)]
    exact n3

/-- A scanner ready after octets with a bare CR in the unfinished line: the
octets are no trailer section's start. -/
theorem bare_ready {W : Bytes} {s : MS} {ls : List Bytes} {t : Bytes}
    (hsplit : split W = some (ls, t)) (hph : PhaseOk t s)
    (hnb : s.phase = .bare → W.getLast? ≠ some bCR) (hb : s.bare = true) (prev : Bool) :
    trailerTailOk prev t = false := by
  have ht := split_shape W ls t hsplit
  unfold PhaseOk at hph
  cases hp : s.phase <;> rw [hp] at hph
  · rw [hph.2.2] at hb; cases hb
  · rw [hph.2.2.2] at hb; cases hb
  · -- a CR before the last octet, which is a CR
    obtain ⟨hl, -, -, hba⟩ := hph
    rw [hb] at hba
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have hcu : bCR ∈ u := by simpa using hba.symm
    rw [Http1Spec.Ref.ChunkedFacts.tailOk_cr]
    have hne : u.isEmpty = false := by
      cases u with
      | nil => simp at hcu
      | cons _ _ => rfl
    rw [hne, Bool.false_or]
    exact (Http1TrailerScanner.bad_octet hcu (by decide) prev).2.1
  · obtain ⟨-, hcr, -, -⟩ := hph
    have hlast : t.getLast? ≠ some bCR := by
      intro h
      apply hnb hp
      rw [ht.1, List.getLast?_append_of_ne_nil _ (List.ne_nil_of_mem hcr)]
      exact h
    exact Http1TrailerScanner.tail_bad hcr (by decide) (fun h => absurd h hlast) prev

/-- The line the scanner is in only moves on as octets come. -/
theorem line_mono {P u : Bytes} {ls1 ls2 : List Bytes} {t1 t2 : Bytes}
    (h1 : split P = some (ls1, t1)) (h2 : split (P ++ u) = some (ls2, t2)) :
    P.length - t1.length ≤ (P ++ u).length - t2.length := by
  have e1 := split_length _ _ _ h1
  have e2 := split_length _ _ _ h2
  have hpre := Http1Rfc.Lines.split_prefix_lines h1 h2
  have ho : off ls2 ls1.length = off ls1 ls1.length := by
    unfold off
    obtain ⟨v, rfl⟩ := hpre
    rw [List.take_left, List.take_length]
  have hm := off_mono ls2 ls1.length ls2.length hpre.length_le
  omega

/-- A section's octets that are not over the limits have no prefix that is. -/
theorem tlq_take_false {W : Bytes} (h : tlq b W = false) (j : Nat) : tlq b (W.take j) = false := by
  cases ht : tlq b (W.take j)
  · rfl
  · have := tlq_mono b ht (W.drop j)
    rw [List.take_append_drop] at this
    rw [this] at h; cases h

/-- The reference of the lines never finds a start-line flaw in a trailer
section: it has no start-line. -/
theorem ref_not_start (server : Bool) (mt ml : Nat) (W : Bytes) (f : Flaw) :
    (ref (trLB server mt ml) W).out ≠ .start f := by
  have hv : ∀ q, verdictAt (trLB server mt ml) q ≠ some (.start f) := by
    intro q
    unfold verdictAt
    split
    · split
      · unfold bareVerdict; simp; split_ifs <;> simp
      · simp
    · split
      · unfold closeVerdict
        simp only [tr_started, ↓reduceIte]
        split_ifs <;> simp
      · unfold openVerdict
        simp only [tr_started, Bool.true_or, ↓reduceIte]
        split_ifs <;> simp
  unfold ref
  split
  · rename_i k v hf
    simp only
    intro hv'
    subst hv'
    obtain ⟨-, -, h3, -⟩ := (first_some_iff _ _ k _).mp hf
    exact hv _ h3
  · simp only
    unfold endVerdict
    split
    · split_ifs <;> simp
    · simp

/-- `trailer_flaw` where the section ended: the scanner at the start of the
line after the empty line, its rows the lines `ls` before it, the rows
already checked passed: a flaw exactly when a line fails the trailer check. -/
theorem trailer_flaw_end {L : Usize} (server : Bool) (mt ml : Nat)
    (check : http1.decoder.TrailerCheck) (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (bytes : Slice U8) (h32 : s.pos < 4294967296)
    (hpos : s.pos ≤ bytes.val.length) (ls : List Bytes)
    (hq : (sb bytes).take s.pos = joinLines ls ++ [bCR, bLF])
    (hrows : s.rows = (placed (trLB server mt ml) ls).2.map (fun p => rowM p.1 p.2))
    (hline : s.line = s.pos) (hph : s.phase = .plain) (hdirty : s.dirty = false)
    (hbare : s.bare = false) (hck1 : check.rows.val ≤ ls.length)
    (hck2 : ∀ i (h : i < ls.length), i < check.rows.val → trailerLineOk (i ≠ 0) ls[i] = true) :
    ∃ flaw check', http1.decoder.trailer_flaw check st (Array.to_slice rows) bytes =
        ok (flaw, check') ∧ flaw = !trailerLinesOk false ls := by
  have hrel' := hrel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt, -⟩ := hrel'
  have hlenq : ((sb bytes).take s.pos).length = s.pos := by
    rw [List.length_take, Http1BridgeLines.sb_length]; omega
  have hcntls : st.count.val = ls.length := by
    rw [hcnt, hrows, tr_placed, List.length_map, Http1Rfc.Lines.fieldsFrom_length]; simp
  let okLine : Nat → Bool := fun i => if h : i < ls.length then trailerLineOk (i ≠ 0) ls[i] else true
  have hlineok : ∀ i : Usize, i.val < st.count.val →
      http1.decoder.trailer_line_ok bytes (Array.to_slice rows) i = ok (okLine i.val) := by
    intro i hi
    rw [hcntls] at hi
    obtain ⟨row, hr, h1, h2, h3, h4, h5⟩ :=
      row_line (server := server) (mt := mt) (ml := ml) st rows s hrel bytes h32 ls _ hq hpos
        hrows i.val hi
    have hle := (Http1Rfc.Lines.line_at ls [bCR, bLF] i.val hi).1
    rw [← hq, hlenq] at hle
    rw [trailer_line_ok_spec bytes _ i row hr (by omega) (by omega) (by rw [h3]; exact h4)
      (by rw [h3]; exact h5), h3]
    simp [okLine, hi]
  obtain ⟨r, f, hloop, hr1, hr2, hf, hfr⟩ :=
    flaw_loop st (Array.to_slice rows) bytes okLine hlineok _ check le_rfl
      (by rw [hcntls]; exact hck1)
  have hlinesOk : f = false ↔ trailerLinesOk false ls = true := by
    rw [hf, linesOk_iff]
    constructor
    · intro h i hi
      by_cases hc : i < check.rows.val
      · simpa using hck2 i hi hc
      · have := h i (by omega) (by rw [hcntls]; exact hi)
        simpa [okLine, hi] using this
    · intro h i _ hi
      rw [hcntls] at hi
      simpa [okLine, hi] using h i hi
  rw [Http1TrailerScanner.trailer_flaw_eq]
  rw [hloop]
  simp only [bind_ok]
  cases f with
  | true =>
    have hno : trailerLinesOk false ls = false := by
      cases h : trailerLinesOk false ls with
      | false => rfl
      | true => have := hlinesOk.mpr h; cases this
    refine ⟨true, _, rfl, ?_⟩
    simp [hno]
  | false =>
    have hyes : trailerLinesOk false ls = true := hlinesOk.mp rfl
    have heta : (⟨st.«at», st.line, st.phase, st.dirty, st.bare, st.first_cr, st.empties,
        st.started, st.section, st.proper, st.words_at, st.spaces, st.first_sp, st.second_sp,
        st.start, st.count⟩ : http1.lines.Scanner) = st := rfl
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [heta]
    obtain ⟨tl, htl, hts, -, hte, htf⟩ := tail_spec st rows s hrel (fun hp => by
      rw [hph] at hp; cases hp)
    rw [htl]
    simp only [bind_ok]
    have hf0 : tl.flawed = false := by rw [htf, hdirty, hbare]; rfl
    have hse : tl.«end» = tl.start := by
      have : tl.«end».val = tl.start.val := by
        rw [hte, hts, hph]; simp; omega
      exact UScalar.eq_of_val_eq this
    rw [hf0, hse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, _, rfl, ?_⟩
    simp [hyes]

/-- The trailer check the decoder keeps holds of the octets a scan looked at
after the section's held octets `T`. -/
theorem check_at {d : Decoder HEAD LINES} {T : List U8} (hT : TAt b d0 d T) {W : Bytes}
    (hTW : specBytes T <+: W) {s : MS} {ls : List Bytes} {t : Bytes}
    (hsp : split (W.take s.pos) = some (ls, t)) (hline : s.line = s.pos - t.length)
    (hTp : T.length ≤ s.pos) (hpW : s.pos ≤ W.length) (hlm : s.line < Usize.max) :
    CheckOk W ls s.line s.pos d.check := by
  rcases hT.2 with ⟨rfl, -, -, hckN⟩ | ⟨-, -, -, -, s0, ls0, t0, -, -, hready0, hsplit0, hck0⟩
  · rw [hckN]; exact checkOk_new _ _ _ _ hlm
  · obtain ⟨ls0', t0', hsp0, hpos0, hline0, -⟩ := (abs_iff (TB d0) (specBytes T) s0).mp hready0.1
    rw [hsplit0] at hsp0
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
    obtain ⟨rfl, rfl⟩ := hsp0
    have hTl := Http1DecoderChunks.sb_length T
    have hpre : specBytes T <+: W.take s.pos := by
      obtain ⟨u, rfl⟩ := hTW
      rw [List.take_append, List.take_of_length_le (by omega)]
      exact List.prefix_append _ _
    obtain ⟨u, hu⟩ := hpre
    rw [← hu] at hsp
    have hlm' := line_mono hsplit0 hsp
    have hWl : (W.take s.pos).length = s.pos := by rw [List.length_take]; omega
    rw [← hu] at hWl
    simp only [List.length_append] at hlm' hWl
    exact checkOk_grow hck0 hTW (Http1Rfc.Lines.split_prefix_lines hsplit0 hsp) (by omega) hlm
      (by omega) (by omega)

/-- `Scanner::over_at` at an LF with no CR before it is past every count, or
at most the octets read. -/
theorem over_le (B : LB) (w : Bytes) (s : MS) (hlp : s.line ≤ s.pos)
    (hlen : length s ≤ s.pos - s.line)
    (hcr1 : B.countsEnd = false → s.line + 1 = s.sect + B.maxSection + 1 → octet w s.line = 13 →
      s.line + 2 ≤ s.pos)
    (h : overAt B w s ≠ Usize.max) : overAt B w s ≤ s.pos := by
  unfold overAt secAt at *
  unfold Http1BridgeLinesModel.lineOver at *
  split_ifs at h ⊢ <;> simp_all <;> omega

/-- An unfinished line holding a bare CR, not right after the CR: no trailer
line can start so. -/
theorem bare_tail {t : Bytes} {s : MS} (hph : PhaseOk t s) (hb : s.bare = true)
    (hnc : s.phase ≠ .cr)
    (hlast : s.phase = .bare → t.getLast? = some bCR → s.firstCr + 1 < t.length) (prev : Bool) :
    trailerTailOk prev t = false := by
  unfold PhaseOk at hph
  cases hp : s.phase <;> rw [hp] at hph
  · rw [hph.2.2] at hb; cases hb
  · rw [hph.2.2.2] at hb; cases hb
  · exact absurd hp hnc
  · obtain ⟨-, hcr, hfc, -⟩ := hph
    refine Http1TrailerScanner.tail_bad hcr Http1BridgeLinesModel.fieldByte_cr (fun hl => ?_) prev
    have h1 := hlast hp hl
    rw [hfc] at h1
    have hat := Http1BridgeLinesModel.beforeCr_at t hcr
    have hlt : (beforeCr t).length < t.dropLast.length := by simp; omega
    have hat' : t.dropLast[(beforeCr t).length]? = some bCR := by
      rw [List.getElem?_dropLast, ite_t (by simp at hlt ⊢; omega)]; exact hat
    exact List.mem_of_getElem? hat'

/-- At an LF with no CR before it, a CR that starts the line is not the line's
only octet. -/
theorem lone_cr {W : Bytes} {s : MS} {ls : List Bytes} {t : Bytes}
    (hsp : split (W.take s.pos) = some (ls, t)) (hpos : s.pos ≤ W.length)
    (hline : s.line = s.pos - t.length) (hph : PhaseOk t s) (hphc : s.phase ≠ .cr)
    (hlf : W[s.pos]? = some bLF)
    (hbcl : s.phase = .bare → (W.take s.pos).getLast? = some bCR →
      s.line + s.firstCr + 1 < s.pos ∨ ∃ x, W[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR)
    (ho : octet W s.line = 13) : s.line + 2 ≤ s.pos := by
  have hW := (split_shape _ _ _ hsp).1
  have hlen := congrArg List.length hW
  rw [List.length_take, Nat.min_eq_left hpos, List.length_append] at hlen
  have hW13 : W[s.line]? = some bCR := (Http1BridgeLinesModel.octet_13_iff W s.line).mp ho
  by_contra hc
  have ht1 : t.length ≤ 1 := by omega
  rcases Nat.lt_or_ge t.length 1 with h0 | h1
  · have : s.line = s.pos := by omega
    rw [this, hlf] at hW13
    exact absurd (Option.some.inj hW13) (by decide)
  · have hlt : t.length = 1 := by omega
    have hjl : (joinLines ls).length = s.line := by omega
    have ht0 : t[0]? = some bCR := by
      have := congrArg (fun l => l[s.line]?) hW
      rw [List.getElem?_take, ite_t (by omega), hW13, List.getElem?_append_right (by omega),
        hjl, Nat.sub_self] at this
      exact this.symm
    have htc : t = [bCR] := by
      match t, hlt, ht0 with
      | [y], _, h => simp at h; rw [h]
    subst htc
    have hlast : (W.take s.pos).getLast? = some bCR := by rw [hW]; simp
    unfold PhaseOk at hph
    cases hp : s.phase <;> rw [hp] at hph
    · have := hph.1; simp [Http1BridgeLinesModel.fieldByte_cr] at this
    · exact hph.1 (by simp)
    · exact hphc hp
    · rcases hbcl hp hlast with h | ⟨x, hx, hxl, -⟩
      · have hfc : s.firstCr = 0 := by
          rw [hph.2.2.1]; rfl
        omega
      · rw [hlf] at hx; exact hxl (Option.some.inj hx).symm

/-- At the end of the section, the rows the trailer check passed are lines
of the section before its empty line. -/
theorem check_end {d : Decoder HEAD LINES} {T : List U8} (hT : TAt b d0 d T) {W : Bytes}
    (hTW : specBytes T <+: W) {n : Nat} {ls : List Bytes}
    (hsp : split (W.take n) = some (ls ++ [[]], [])) (hTn : T.length ≤ n) :
    d.check.rows.val ≤ ls.length ∧ ∀ i (h : i < ls.length), i < d.check.rows.val →
      trailerLineOk (i ≠ 0) ls[i] = true := by
  rcases hT.2 with ⟨rfl, -, -, hckN⟩ | ⟨-, -, -, -, s0, ls0, t0, -, -, hready0, hsplit0, hck0⟩
  · rw [hckN]; simp [Http1DecoderBody.trailer_check_NEW_eq]
  · have hTl := Http1DecoderChunks.sb_length T
    have hpre : specBytes T <+: W.take n := by
      obtain ⟨u, rfl⟩ := hTW
      rw [List.take_append, List.take_of_length_le (by omega)]
      exact List.prefix_append _ _
    obtain ⟨u, hu⟩ := hpre
    rw [← hu] at hsp
    have hp0 := Http1Rfc.Lines.split_prefix_lines hsplit0 hsp
    obtain ⟨ls1, t1, hs1, hne1, -⟩ := Http1TrailerStop.lines_of_noDec (server := d0.server)
      (mt := d0.config.limits.max_trailer.val) (ml := d0.config.limits.max_field_line.val)
      hready0.2.1
    rw [hsplit0] at hs1
    simp only [Option.some.injEq, Prod.mk.injEq] at hs1
    obtain ⟨rfl, rfl⟩ := hs1
    have hp1 : ls0 <+: ls := by
      obtain ⟨v, hv⟩ := hp0
      rcases List.eq_nil_or_concat v with rfl | ⟨v', z, rfl⟩
      · exfalso
        rw [List.append_nil] at hv
        exact hne1 [] (by rw [hv]; simp) rfl
      · rw [List.concat_eq_append, ← List.append_assoc] at hv
        have := List.append_inj' hv rfl
        exact ⟨v', this.1⟩
    obtain ⟨h1, h2, -⟩ := hck0
    refine ⟨le_trans h1 hp1.length_le, fun i hi hic => ?_⟩
    have hi' : i < ls0.length := by omega
    have := h2 i hi' hic
    rwa [List.IsPrefix.getElem hp1 hi'] at this

/-- The rows of the lines before the empty line, as the scanner keeps them. -/
theorem rows_end {L : Usize} (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (server : Bool) (mt ml : Nat) (ls : List Bytes)
    (hrows : s.rows = (placed (trLB server mt ml) ls).2.map (fun p => rowM p.1 p.2)) :
    st.count.val = ls.length ∧ ∀ i (h : i < ls.length), ∃ row, rows.val[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt, hrr⟩ := hrel
  have hfl : (Http1Rfc.Lines.fieldsFrom ls 0).length = ls.length := by
    rw [Http1Rfc.Lines.fieldsFrom_length]; simp
  refine ⟨by rw [hcnt, hrows, tr_placed, List.length_map, hfl], fun i hi => ?_⟩
  have hri : i < s.rows.length := by rw [hrows, tr_placed, List.length_map, hfl]; exact hi
  obtain ⟨hix, hR⟩ := hrr i hri
  obtain ⟨hii, hfi⟩ := Http1Rfc.Lines.fieldsFrom_get ls 0 i (by rw [hfl]; exact hi)
  have hsr : s.rows[i] = rowM (off ls i) ls[i] := by
    simp only [hrows, tr_placed, List.getElem_map, hfi, Nat.zero_add]
  rw [hsr] at hR
  exact ⟨_, List.getElem?_eq_getElem hix, hR⟩

/-- The octets counted at the CR of the empty line are the lines before it. -/
theorem tlq_end (ls : List Bytes) (hne : ∀ l ∈ ls, l ≠ []) (hlf : ∀ l ∈ ls, bLF ∉ l) :
    tlq b (joinLines ls ++ [bCR]) = tooLarge b (joinLines ls) := by
  have hL := Http1Rfc.TrailerRef.lines_join ls (fun l h => ⟨hne l h, hlf l h⟩)
  unfold tlq
  rw [Http1Rfc.TrailerRef.part_unfinished hL (by decide)]
  simp [unfPart]

/-! ## A call in the trailer section -/

/-- The trailer section's octets read through `fr`: the reference reads the
chunked body, from its start, as the trailer section after the content. -/
theorem chunked_tr {P C T : List U8} {x : List U8} {k : Nat}
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.take k) ++ y) =
      .trailer (specBytes C) (specBytes T ++ y)) (u : List U8) :
    chunkedRun d0.server b (specBytes (P ++ x.take k ++ u)) =
      trailerRun d0.server b (specBytes C) (specBytes (T ++ u)) := by
  rw [chunkedRun_frame, sb_append, hfr, sb_append]
  rfl

/-! ## Where the reference first breaks the section -/

/-- Before the empty line, with thresholds `r` (lines ruled out) and `p`
(limits passed) over the prefixes up to `K`, unbroken at `n0` and broken by
`K`: the reference first breaks the section at an octet after `n0`, with
`errOf`. -/
theorem break_at (server : Bool) (c W : Bytes) (n0 K r p : Nat) (ho : Open W K) (hn0K : n0 ≤ K)
    (hm : trailerRun server b c (W.take n0) = .more c)
    (hr : ∀ j, j ≤ K → okq (W.take j) = decide (j < r))
    (hp : ∀ j, j ≤ K → tlq b (W.take j) = decide (p ≤ j)) (hbr : r ≤ K ∨ p ≤ K) :
    ∃ m, n0 < m ∧ m ≤ K ∧ trailerRun server b c (W.take (m - 1)) = .more c ∧
      trailerRun server b c (W.take m) = .broken c (errOf server r p) := by
  have hrun : ∀ j, n0 ≤ j → j ≤ K →
      trailerRun server b c (W.take j) = runOf server (decide (j < r)) (decide (p ≤ j)) c := by
    intro j _ hj
    obtain ⟨ls, t, hs, hne⟩ := ho j hj
    rw [tr_open server b c _ hs hne, hr j hj, hp j hj]
  have hn0 : n0 < r ∧ n0 < p := by
    have := hrun n0 (Nat.le_refl _) hn0K
    rw [hm] at this
    unfold runOf at this
    cases h1 : decide (n0 < r) <;> cases h2 : decide (p ≤ n0) <;> rw [h1, h2] at this <;>
      cases server <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, reduceCtorEq] at this <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
      omega
  obtain ⟨h1, h2, h3, h4⟩ := first_break server b c W n0 K r p hrun hn0 hbr
  exact ⟨min r p, h1, h2, h3, h4⟩

/-- At an LF with no CR before it, after `m` octets before the empty line
with thresholds `r` and `p` over them: the reference first breaks the section
by the LF, with `errOf` of the thresholds over the octets with the LF. -/
theorem break_lf (server : Bool) (c W : Bytes) (n0 m r p : Nat) (ho : Open W m)
    (hlf : W[m]? = some bLF) {ls : List Bytes} {t : Bytes} (hsp : split (W.take m) = some (ls, t))
    (hcr : t.getLast? ≠ some bCR) (hn0m : n0 ≤ m)
    (hm : trailerRun server b c (W.take n0) = .more c)
    (hr : ∀ j, j ≤ m → okq (W.take j) = decide (j < r))
    (hp : ∀ j, j ≤ m → tlq b (W.take j) = decide (p ≤ j)) :
    ∃ mm, n0 < mm ∧ mm ≤ m + 1 ∧ trailerRun server b c (W.take (mm - 1)) = .more c ∧
      trailerRun server b c (W.take mm) = .broken c (errOf server (min r (m + 1))
        (if p ≤ m then p else if tlq b (W.take (m + 1)) then m + 1 else m + 2)) := by
  have hne := (ho m (Nat.le_refl _))
  obtain ⟨ls', t', hs', hne'⟩ := hne
  rw [hsp] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  have hml : m < W.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hlf; cases hlf
  have htk : W.take (m + 1) = W.take m ++ [bLF] := by
    rw [List.take_add_one, hlf]; rfl
  generalize hp' : (if p ≤ m then p else if tlq b (W.take (m + 1)) then m + 1 else m + 2) = p'
  have hrun : ∀ j, n0 ≤ j → j ≤ m + 1 →
      trailerRun server b c (W.take j) =
        runOf server (decide (j < min r (m + 1))) (decide (p' ≤ j)) c := by
    intro j _ hj
    by_cases hjm : j ≤ m
    · obtain ⟨ls2, t2, hs2, hne2⟩ := ho j hjm
      rw [tr_open server b c _ hs2 hne2, hr j hjm, hp j hjm]
      congr 1
      · simp only [decide_eq_decide]; omega
      · rw [← hp']; simp only [decide_eq_decide]; split_ifs <;> omega
    · have hj : j = m + 1 := by omega
      subst hj
      rw [htk, tr_bare server b c _ hsp hne' hcr, ← htk]
      have h1 : decide (m + 1 < min r (m + 1)) = false := by simp
      rw [h1]
      congr 1
      rw [← hp']
      by_cases hpm : p ≤ m
      · rw [ite_t hpm]
        have : tlq b (W.take m) = true := by rw [hp m le_rfl]; simp; omega
        rw [htk, tlq_mono b this]; simp; omega
      · rw [ite_f hpm]
        cases htl : tlq b (W.take (m + 1)) <;> simp
  have hn0 : n0 < min r (m + 1) ∧ n0 < p' := by
    have := hrun n0 (Nat.le_refl _) (by omega)
    rw [hm] at this
    unfold runOf at this
    cases h1 : decide (n0 < min r (m + 1)) <;> cases h2 : decide (p' ≤ n0) <;> rw [h1, h2] at this <;>
      cases server <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, reduceCtorEq] at this <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
      omega
  obtain ⟨h1, h2, h3, h4⟩ := first_break server b c W n0 (m + 1) (min r (m + 1)) p' hrun hn0
    (Or.inl (by omega))
  exact ⟨min (min r (m + 1)) p', h1, h2, h3, h4⟩

/-- The reference breaks the section after the octets `P` before the call, all
of `x` before `k` and `mm - |T|` octets of the rest: it settles the body
within the call. -/
theorem settles_tr {P C T : List U8} {x : Slice U8} {k : Nat} {rest : Slice U8}
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take k) ++ y) =
      .trailer (specBytes C) (specBytes T ++ y))
    (hrv : rest.val = x.val.drop k) (mm : Nat) (hT : T.length < mm)
    (hmm : mm ≤ T.length + rest.val.length) {c' : Bytes} {e : RequestError}
    (h1 : trailerRun d0.server b (specBytes C) ((specBytes T ++ sb rest).take (mm - 1)) = .more c')
    (h2 : trailerRun d0.server b (specBytes C) ((specBytes T ++ sb rest).take mm) =
      .broken (specBytes C) e) :
    Settles b d0.server P x.val C e := by
  have hsr : sb rest = specBytes rest.val := rfl
  have htake : ∀ j, (specBytes T ++ sb rest).take (T.length + j) = specBytes (T ++ rest.val.take j) := by
    intro j
    rw [List.take_append, Http1DecoderChunks.sb_length, Nat.add_sub_cancel_left,
      List.take_of_length_le (by rw [Http1DecoderChunks.sb_length]; omega), hsr, sb_append]
    simp [specBytes, List.map_take]
  have hj : mm - 1 - T.length < rest.val.length := by omega
  refine ⟨P ++ x.val.take k ++ rest.val.take (mm - 1 - T.length), rest.val[mm - 1 - T.length],
    rest.val.drop (mm - 1 - T.length + 1), ?_, ⟨c', ?_⟩, ?_⟩
  · have hx : x.val = x.val.take k ++ rest.val := by rw [hrv, List.take_append_drop]
    conv_lhs => rw [hx]
    simp only [List.append_assoc]
    congr 2
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  · rw [chunked_tr hfr, ← htake, show T.length + (mm - 1 - T.length) = mm - 1 by omega]
    exact h1
  · rw [List.append_assoc, ← List.take_succ_eq_append_getElem hj, chunked_tr hfr, ← htake,
      show T.length + (mm - 1 - T.length + 1) = mm by omega]
    exact h2

/-- A call that stops with a broken body, settled where the reference first
breaks it. -/
theorem stop_broken {d1 : Decoder HEAD LINES} {P C : List U8} {x : Slice U8} {o : Step}
    (e : http1.head.RequestError) (hev : o.event = some (.BrokenBody e))
    (hst : o.stop = some .Close)
    (hS : Settles b d0.server P x.val C (Http1Bridge.Head.requestErr e)) :
    StopOk b d0.server (Report b d0) P C x.val o d1 :=
  ⟨by rw [hst]; rfl, Or.inl ⟨e, hev, hS⟩⟩

/-- A client's call that gives up on a trailer section over its limits. -/
theorem stop_give_up {d1 : Decoder HEAD LINES} {P C : List U8} {x : Slice U8} {o : Step}
    (hsv : d0.server = false) (hev : o.event = none) (hst : o.stop = some .Close)
    (hS : Settles b d0.server P x.val C .trailerTooLarge) :
    StopOk b d0.server (Report b d0) P C x.val o d1 :=
  ⟨by rw [hst]; rfl, Or.inr (Or.inl ⟨hsv, hev, _, Or.inr rfl, hS⟩)⟩

/-- Where the reference first breaks the section, the decoder's error: the
limits first for a server when they are passed no later than the lines are
ruled out, the lines first for a client unless the limits were passed
strictly before. -/
theorem errOf_server (r p : Nat) :
    errOf true r p = (if decide (r < p) then .badChunked else .trailerTooLarge) := by
  unfold errOf; by_cases h : r < p <;> simp [h]

theorem errOf_client (r p : Nat) :
    errOf false r p = (if decide (r ≤ p) then .badChunked else .trailerTooLarge) := by
  unfold errOf; simp


end Http1TrailerPart
