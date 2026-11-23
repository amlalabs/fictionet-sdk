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

theorem tr_lb (hc : Ctx b d0) : lbOf false d0.trailer_bounds = TB d0 :=
  lbOf_trailer d0.config.limits d0.server d0.trailer_bounds hc.bounds

/-- The decoder's buffer holds every trailer section's octets no prefix of
which settles it. -/
theorem tr_room (hc : Ctx b d0) (w : Bytes) (n : Nat) (hn : n ≤ w.length)
    (hnd : NoDec (TB d0) w n) : n < HEAD.val := by
  have h1 : NoDec (TB d0) (w.take n) (w.take n).length := by
    rw [List.length_take, Nat.min_eq_left hn]
    exact (noDec_take _ w n n (Nat.le_refl _)).mpr hnd
  have := Http1TrailerVerdict.tr_unsettled_le (w.take n) h1
  rw [List.length_take, Nat.min_eq_left hn] at this
  have := hc.fits.2.2.1
  omega

/-- The lines scanner meets `ScanSpec` with the trailer bounds. -/
def trScan (hc : Ctx b d0) : Http1Rfc.ScanSpec LINES (TB d0) d0.trailer_bounds where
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
  scan := fun q st rows bytes h hq hw => by
    have hB := bounds_shape d0.config.limits d0.server false d0.trailer_bounds hc.bounds
    have hL := bounds_capacity d0.config.limits d0.server false d0.trailer_bounds HEAD.val
      LINES.val hc.fits hc.bounds
    have h' := (Http1Rfc.scanSpec_tracks false _ hB hL).scan q st rows bytes
    simp only [Http1Rfc.scanSpec_tracks] at h'
    rw [tr_lb hc] at h'
    exact h' h hq hw

theorem advance_trailers (d : Decoder HEAD LINES) (seg : Slice U8) (out : Step)
    (hs : d.state = .Trailers) :
    http1.decoder.Decoder.advance d seg out = http1.decoder.Decoder.trailers d seg out := by
  unfold http1.decoder.Decoder.advance
  rw [hs]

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
theorem scan_tr (hc : Ctx b d0) (d : Decoder HEAD LINES) (T : List U8) (hS : Same d0 d)
    (hT : TAt b d0 d T) (x : Slice U8) (k : Usize) (rest : Slice U8)
    (hrv : rest.val = x.val.drop k.val) (hx : x.val.length < Usize.max) :
    ∃ found taken d1, http1.decoder.Decoder.scan d rest d.trailer_bounds =
        ok ((found, taken), d1) ∧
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
  have hrl : rest.val.length < Usize.max := by
    rw [hrv, List.length_drop]; omega
  rcases hT.2 with ⟨rfl, hbuf, hsc, -⟩ | ⟨hTne, hbuf, hfill, hbufT, s0, ls0, t0, hrel0, hwf0,
    hready0, hsplit0, -⟩
  · -- nothing held: the scanner reads the octets where they are
    have hinv : S.Inv [] d.scanner d.rows := S.fresh d.scanner d.rows hsc
    obtain ⟨found, taken, d', hscan, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      Http1Rfc.scan_in_place S d rest hbuf hinv (tr_room hc) hrl
    refine ⟨found, taken, _, by rw [hTB]; exact hscan, _, rfl, ?_⟩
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
      · unfold http1.decoder.Decoder.octets
        dsimp only
        rw [ite_t hb1, lift_bind]; exact hbt
      · simpa using hbuf1
    · obtain ⟨hout, -, hb1, hat, hstop⟩ := hset hm
      refine ⟨rest, by rw [ite_f (by simp [hb1])], fun xs hxs => ?_, fun h => absurd h hm, fun _ =>
        ⟨hout, sb rest, List.prefix_refl _, List.nil_prefix, rfl, hstop, fun _ => rfl,
          fun n hn => ⟨?_, List.take_prefix _ _, List.prefix_refl _,
            fun h => by simp [hb1] at h⟩⟩⟩
      · unfold http1.decoder.Decoder.octets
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
    obtain ⟨found, taken, d', hscan, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      Http1Rfc.scan_buffered S d rest (specBytes T) hbuf 
        (by rw [Http1DecoderChunks.sb_length, hfill]) hq hinv
        hqd (tr_room hc) hqH (by have := hc.head; omega)
    refine ⟨found, taken, _, by rw [hTB]; exact hscan, _, rfl, ?_⟩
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
      · unfold http1.decoder.Decoder.octets
        exact hbe
      · rw [show sb bt = specBytes bt.val from rfl, hbtv, hbuf2]; simp [sb]
    · obtain ⟨hout, ⟨bt, hbt, -, -⟩, hend, hstop, hnend⟩ := hset hm
      have hbe : (if true = true then
          (do let s ← lift (Array.to_slice buffer); http1.class.part s 0#usize filled)
          else ok rest) = ok bt := by
        rw [ite_t rfl, lift_bind]; exact hbt
      refine ⟨bt, hbe, fun xs _ => ?_, fun h => absurd h hm, fun _ => ⟨hout,
        _, List.take_prefix _ _, ?_, ?_, hstop, fun hne => ?_, fun n hn => ?_⟩⟩
      · unfold http1.decoder.Decoder.octets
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
  unfold http1.decoder.trailer_flaw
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
  · rw [hckN]; simp [http1.decoder.TrailerCheck.NEW]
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
    StopOk b d0.server (TDone b d0) P C x.val o d1 :=
  ⟨by rw [hst]; rfl, Or.inl ⟨e, hev, hS⟩⟩

/-- A client's call that gives up on a trailer section over its limits. -/
theorem stop_give_up {d1 : Decoder HEAD LINES} {P C : List U8} {x : Slice U8} {o : Step}
    (hsv : d0.server = false) (hev : o.event = none) (hst : o.stop = some .Close)
    (hS : Settles b d0.server P x.val C .trailerTooLarge) :
    StopOk b d0.server (TDone b d0) P C x.val o d1 :=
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

/-- A call in the trailer section: what `TrailerPart.move` asks. -/
theorem move (hc : Ctx b d0) (d : Decoder HEAD LINES) (T P C : List U8) (x : Slice U8)
    (out : Step) (hS : Same d0 d) (hs : d.state = .Trailers) (hT : TAt b d0 d T)
    (hx : x.val.length < Usize.max)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      .trailer (specBytes C) (specBytes T ++ y)) :
    ∃ d1 o1, http1.decoder.Decoder.advance d x out = ok (false, d1, o1) ∧ Same d d1 ∧
      (stopped o1 = true → StopOk b d0.server (TDone b d0) P C x.val o1 d1) ∧
      (stopped o1 = false → o1.event = none ∧ took o1 = x.length ∧ d1.state = .Trailers ∧
        ∃ T', TAt b d0 d1 T' ∧ ∀ y, fr (some b) [] (specBytes (P ++ x.val) ++ y) =
          .trailer (specBytes C) (specBytes T' ++ y)) := by
  rw [advance_trailers d x out hs]
  unfold http1.decoder.Decoder.trailers
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec x out.consumed
  rw [hrest, bind_ok]
  by_cases hemp : rest.val = []
  · -- nothing of the segment is left: the call takes nothing more
    have he : core.slice.Slice.is_empty rest = ok true := by
      simp [core.slice.Slice.is_empty, hemp]
    rw [he, bind_ok]
    simp only [↓reduceIte]
    have hkx : out.consumed.val = x.length := by
      have := congrArg List.length hrv
      rw [hemp] at this
      simp at this
      simp only [Slice.length] at hk ⊢; omega
    refine ⟨d, out, rfl, Same.refl d, fun h => by simp [stopped, hstop] at h, fun _ =>
      ⟨hev, hkx, hs, T, hT, fun y => ?_⟩⟩
    rw [← hfr y, hkx, List.take_of_length_le (by simp [Slice.length])]
  · have he : core.slice.Slice.is_empty rest = ok false := by
      simp [core.slice.Slice.is_empty, hemp]
    rw [he, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨found, taken, d1, hscan, d2, hd2, ⟨sc, rows, buffer, filled, buffered, origin, hd2e⟩,
      bytes, hbytes, hoct, hmore, hset⟩ := scan_tr hc d T hS hT x out.consumed rest hrv hx
    have h2 : (if d.buffered then ok d1 else ok { d1 with origin := out.consumed } :
        Result (Decoder HEAD LINES)) = ok d2 := by
      rw [hd2]; split <;> rfl
    rw [hscan]
    simp only [bind_ok, Std.uncurry_apply_pair]
    rw [h2, bind_ok]
    simp only [lift, bind_ok]
    have hbytes' : (if d2.buffered = true then http1.class.part d2.buffer.to_slice 0#usize d2.filled
        else ok rest) = ok bytes := by simpa [lift] using hbytes
    rw [hbytes', bind_ok]
    have hTB : d.trailer_bounds = d0.trailer_bounds := hS.2.2.2
    have hS2 : Same d d2 := by rw [hd2e]; exact Same.refl d
    have hsrv : d2.server = d0.server := hS2.2.1.trans hS.2.1
    have hcfg : d2.config = d0.config := hS2.1.trans hS.1
    have hck2 : d2.check = d.check := by rw [hd2e]
    have hst2 : d2.state = d.state := by rw [hd2e]
    have hTrun : trailerRun d0.server b (specBytes C) (specBytes T) = .more (specBytes C) :=
      hT.1 _
    have hTW : (specBytes T ++ sb rest).take T.length = specBytes T := by
      rw [List.take_append_of_le_length (by rw [Http1DecoderChunks.sb_length])]
      rw [List.take_of_length_le (by rw [Http1DecoderChunks.sb_length])]
    have hrl : rest.val.length + out.consumed.val = x.val.length := by
      rw [hrv, List.length_drop]; simp only [Slice.length] at hk; omega
    have hHD : HEAD.val ≤ 4294967295 := hc.fits.2.2.2.1
    have hmx : 4294967295 ≤ Usize.max := Http1BridgeLines.max_ge
    have hHm := hc.head
    by_cases hm : (ref (TB d0) (specBytes T ++ sb rest)).out = .more
    · -- the section goes on past the segment
      obtain ⟨rfl, htk, hbuf2, hfill2, hbuf2v, hsbW, htr⟩ := hmore hm
      obtain ⟨s, hrel, hwf, hready⟩ := htr
      obtain ⟨ls, t, hsp, hpos, hline, hph, hls, -⟩ :=
        (abs_iff (TB d0) (specBytes T ++ sb rest) s).mp hready.1
      have hWl : (specBytes T ++ sb rest).length = T.length + rest.val.length := by
        simp
      have hnd : NoDec (TB d0) (specBytes T ++ sb rest) (specBytes T ++ sb rest).length :=
        hready.2.1
      have hWH := tr_room hc _ _ le_rfl hnd
      have hbl : bytes.val.length = (specBytes T ++ sb rest).length := by
        rw [← Http1BridgeLines.sb_length, hsbW]
      have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by
        rw [hsbW, hpos, List.take_length]; exact hsp
      have hline' : s.line = s.pos - t.length := by rw [hline, hpos]
      obtain ⟨v, hv, -⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
        (by omega) (by omega) (Http1TrailerStop.ready_cr _ _ _ hready)
      have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
        rw [hck2, hsbW]
        rcases hT.2 with ⟨rfl, -, -, hckN⟩ | ⟨-, -, -, -, s0, ls0, t0, hrel0, hwf0, hready0, hsplit0,
          hck0⟩
        · rw [hckN]; exact checkOk_new _ _ _ _ (by omega)
        · obtain ⟨ls0', t0', hsp0, hpos0, hline0, -⟩ :=
            (abs_iff (TB d0) (specBytes T) s0).mp hready0.1
          rw [hsplit0] at hsp0
          simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
          obtain ⟨rfl, rfl⟩ := hsp0
          have hlm := line_mono hsplit0 hsp
          have hTl := Http1DecoderChunks.sb_length T
          have hrl' := Http1BridgeLines.sb_length rest
          simp only [List.length_append] at hlm
          exact checkOk_grow hck0 (List.prefix_append _ _)
            (Http1Rfc.Lines.split_prefix_lines hsplit0 hsp) (by omega) (by omega) (by omega)
            (by omega)
      obtain ⟨flaw, check', hfl, hflv, hck'⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
        hrel bytes (by omega) (by omega) ls t hsplitb hline' hph hls hck
      have hokW : okq (specBytes T ++ sb rest) =
          (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) := by
        simp only [okq, hsp]
      have hflaw : flaw = !okq (specBytes T ++ sb rest) := by
        rw [hflv, hokW]
        cases hb : s.bare
        · simp
        · have := bare_ready hsp hph hready.2.2.2.1 hb (!ls.isEmpty)
          simp [this]
      obtain ⟨htl, hopen⟩ := Http1TrailerStop.stop_more b hc.trailer hc.line _ hm
      have hi : (core.num.Usize.wrapping_add out.consumed taken).val = x.val.length := by
        have h1 : taken.val = rest.val.length := htk
        have h2 : out.consumed.val + taken.val = x.val.length := by omega
        rw [Http1BridgeLines.wadd _ _ (by omega), h2]
      simp only [hv, hfl, bind_ok, Bool.false_and, Bool.or_true, Bool.and_false,
        Bool.or_false, ↓reduceIte, Std.uncurry_apply_pair]
      cases hok : okq (specBytes T ++ sb rest)
      · -- the lines are ruled out: a broken body
        have hf1 : flaw = true := by rw [hflaw, hok]; rfl
        rw [hf1]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop,
          Std.uncurry_apply_pair]
        refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, Or.inl ⟨_, rfl, ?_⟩⟩,
          fun h => by simp [stopped] at h⟩
        obtain ⟨r, p, hr, -⟩ := thresholds b _ _ hopen
        have hp : ∀ j, j ≤ (specBytes T ++ sb rest).length →
            tlq b ((specBytes T ++ sb rest).take j) =
              decide ((specBytes T ++ sb rest).length + 1 ≤ j) := by
          intro j hj
          rw [tlq_take_false htl j]; simp; omega
        have hrK : r ≤ (specBytes T ++ sb rest).length := by
          have := hr _ le_rfl
          rw [List.take_length, hok] at this
          simpa using this
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) _ T.length _ r _ hopen
          (by omega) (by rw [hTW]; exact hTrun) hr hp (Or.inl hrK)
        have he : errOf d0.server r ((specBytes T ++ sb rest).length + 1) = .badChunked := by
          unfold errOf; cases d0.server <;> simp <;> omega
        rw [he] at hm4
        exact settles_tr hfr hrv m hm1 (by omega) hm3 hm4
      · -- the section can still end: the call takes the segment and holds it
        have hf0 : flaw = false := by rw [hflaw, hok]; rfl
        rw [hf0]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, fun h => by simp [stopped, hstop] at h,
          fun _ => ⟨hev, ?_, by rw [hst2]; exact hs, T ++ rest.val, ⟨fun c => ?_, Or.inr ⟨?_, hbuf2,
            ?_, ?_, s, ls, t, hrel, ?_, ?_, ?_, ?_⟩⟩, fun y => ?_⟩⟩
        · simp only [took]; rw [hi]
        · have hW' : specBytes (T ++ rest.val) = specBytes T ++ sb rest := by
            rw [sb_append]
          obtain ⟨ls', t', hs', hne'⟩ := hopen _ le_rfl
          rw [List.take_length] at hs'
          rw [hW', tr_open d0.server b c _ hs' hne', hok, htl]
          cases d0.server <;> rfl
        · intro h
          exact hemp (List.append_eq_nil_iff.mp h).2
        · simp only [List.length_append]; omega
        · simpa using hbuf2v
        · rw [sb_append]; exact hwf
        · rw [sb_append]; exact hready
        · rw [sb_append]; exact hsp
        · rw [sb_append, ← hsbW]; exact (hck' hf0).1
        · have hx' : x.val = x.val.take out.consumed.val ++ rest.val := by
            rw [hrv, List.take_append_drop]
          conv_lhs => rw [hx']
          rw [← List.append_assoc, sb_append, List.append_assoc, hfr, sb_append,
            List.append_assoc]
    · obtain ⟨hout, W', hW'1, hW'2, hrefW, hstopat, hnonEnd, hEnd⟩ := hset hm
      obtain ⟨s, hrel, hfo, hqs, hposW, hhalt, hstd, hdone⟩ := hstopat
      have hst' : s.started = true := hstd rfl
      have hout' : (ref (TB d0) W').out = outOf found := by rw [hrefW, hout]
      have hTl := Http1DecoderChunks.sb_length T
      have hTW' : W'.take T.length = specBytes T := by
        obtain ⟨u, hu⟩ := hW'2
        rw [← hu, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hW'W : ∀ j, j ≤ W'.length → (specBytes T ++ sb rest).take j = W'.take j := by
        intro j hj
        obtain ⟨u, hu⟩ := hW'1
        rw [← hu, List.take_append_of_le_length hj]
      have hW'l : W'.length ≤ T.length + rest.val.length := by
        have := hW'1.length_le
        simp only [List.length_append, Http1BridgeLines.sb_length] at this
        omega
      have hqs' : T.length ≤ s.pos := by simpa using hqs
      have hrunT : trailerRun d0.server b (specBytes C) (W'.take T.length) = .more (specBytes C) := by
        rw [hTW']; exact hTrun
      have hlb : lbOf false d.trailer_bounds = TB d0 := by rw [hTB]; exact tr_lb hc
      -- the reference breaks the section inside the call where it breaks `W'`
      have hset' : ∀ (m : Nat) (e : RequestError), T.length < m → m ≤ W'.length →
          trailerRun d0.server b (specBytes C) (W'.take (m - 1)) = .more (specBytes C) →
          trailerRun d0.server b (specBytes C) (W'.take m) = .broken (specBytes C) e →
          Settles b d0.server P x.val C e := by
        intro m e h1 h2 h3 h4
        rw [← hW'W _ (by omega)] at h3
        rw [← hW'W _ h2] at h4
        exact settles_tr hfr hrv m h1 (by omega) h3 h4
      cases found with
      | More => exact absurd (by rw [← hout]; rfl) hm
      | Start f => exact absurd hout' (fun h => ref_not_start _ _ _ W' (flawOf f) h)
      | EndOver n => exact absurd hout' (fun h => Http1TrailerStop.no_doneOver W' n.val h)
      | End n =>
        obtain ⟨htk, hpre1, hpre2, hbufn⟩ := hEnd n rfl
        have hob : (ref (TB d0) W').out = .done n.val := hout'
        obtain ⟨hn2, hnW, ls, hspn, hne, hfields, hWn1, hopen1, htl1⟩ :=
          Http1TrailerStop.stop_done b hc.trailer hc.line W' n.val hob
        obtain ⟨hl1, hph1, hd1, hb1⟩ := hhalt.1 n.val (Or.inl rfl)
        dsimp only at hl1 hph1 hd1 hb1
        have hpn : s.pos = n.val := hdone n.val (Or.inl rfl)
        have hWn : (specBytes T ++ sb rest).take n.val = W'.take n.val := hW'W _ hnW
        have hWl' : n.val ≤ (specBytes T ++ sb rest).length := le_trans hnW hW'1.length_le
        have hbn : (sb bytes).take n.val = W'.take n.val := by
          obtain ⟨u, hu⟩ := hpre1
          rw [← hu, List.take_left' (by rw [List.length_take]; omega), hWn]
        have hbl : n.val ≤ bytes.val.length := by
          have := hpre1.length_le
          rw [Http1BridgeLines.sb_length, List.length_take] at this; omega
        have hjn : W'.take n.val = joinLines ls ++ [bCR, bLF] := by
          rw [(split_shape _ _ _ hspn).1, joinLines_app]
          simp [joinLines, CRLF]
        have hlfl : ∀ l ∈ ls, bLF ∉ l := fun l hl =>
          (split_shape _ _ _ hspn).2.2 l (List.mem_append_left _ hl)
        -- one octet before: the lines and the CR of the empty line
        have hq1 : split (W'.take (n.val - 1)) = some (ls, [bCR]) := by
          rw [hWn1, split_snoc, Http1Rfc.Lines.split_joinLines ls hlfl,
            splitStep_other _ _ _ (by decide)]
          rfl
        have hok1 : okq (W'.take (n.val - 1)) = trailerLinesOk false ls := by
          simp only [okq, hq1, trailerTailOk]
          simp
        have hrun1 : ∀ c, trailerRun d0.server b c (W'.take (n.val - 1)) =
            runOf d0.server (trailerLinesOk false ls) false c := by
          intro c
          rw [tr_open d0.server b c _ hq1 hne, hok1, htl1]
        have htlj : tooLarge b (joinLines ls) = false := by
          rw [← tlq_end ls hne hlfl, ← hWn1]; exact htl1
        have hrunn : ∀ c, trailerRun d0.server b c (W'.take n.val) =
            trailerRun d0.server b c (W'.take n.val ++ []) := fun c => by rw [List.append_nil]
        have hTn : T.length < n.val := by
          by_contra hcn
          have hTn' : T.length = n.val := by omega
          have h1 := hrunT
          rw [hTn', hrunn, Http1Rfc.TrailerRef.trailerRun_split_end d0.server b _ _ hspn hne []]
            at h1
          revert h1
          cases d0.server <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
            (try split) <;> (try split) <;> simp
        have hnd : NoDec (TB d0) W' (n.val - 1) := by
          obtain ⟨kk, v, hf⟩ := Http1Rfc.first_of_done _ _ n.val (Or.inl hob)
          obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ _ kk v).mp hf
          have hv : v = .done n.val := by
            have := hob; rw [Http1Rfc.Lines.ref_some hf] at this; exact this
          rw [hv] at h3
          have := Http1Rfc.verdictAt_done_len _ _ _ (Or.inl h3)
          rw [List.length_take] at this
          intro i hi1 hi2; exact h4 i hi1 (by omega)
        have hnH : n.val ≤ HEAD.val := by
          have := tr_room hc W' (n.val - 1) (by omega) hnd; omega
        have hrowsS : s.rows = (placed (TB d0) ls).2.map (fun p => rowM p.1 p.2) := by
          have := congrArg (fun r => r.2.2) hfo
          simp only [foundOf, refRows] at this
          rw [this, hfields]
        obtain ⟨hcount, hrows⟩ := rows_end d2.scanner d2.rows s hrel d0.server _ _ ls hrowsS
        obtain ⟨hc1, hc2⟩ := check_end hT hW'2 hspn (by omega)
        rw [← hck2] at hc1 hc2
        obtain ⟨flaw, check', hfl, hflv⟩ := trailer_flaw_end d0.server _ _ d2.check d2.scanner
          d2.rows s hrel bytes (by omega) (by omega) ls (by rw [hpn, hbn, hjn]) hrowsS
          (by omega) hph1 hd1 hb1 hc1 hc2
        obtain ⟨v, hv, -⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) (fun h => by rw [hph1] at h; simp at h)
        simp only [hv, hfl, Bool.or_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair,
          Bool.false_or]
        cases hlo : trailerLinesOk false ls
        · -- a line is no field line or continuation: a broken body
          rw [hflv, hlo]
          simp only [Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok, http1.decoder.Decoder.stop, Std.uncurry_apply_pair]
          obtain ⟨r, -, hr, -⟩ := thresholds b W' (n.val - 1) hopen1
          have hrK : r ≤ n.val - 1 := by
            have := hr (n.val - 1) le_rfl
            rw [hok1, hlo] at this; simpa using this
          have hp : ∀ j, j ≤ n.val - 1 → tlq b (W'.take j) = decide (n.val ≤ j) := by
            intro j hj
            have := tlq_take_false htl1 j
            rw [List.take_take, Nat.min_eq_left hj] at this
            rw [this]; simp; omega
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length
            (n.val - 1) r n.val hopen1 (by omega) hrunT hr hp (Or.inl hrK)
          have he : errOf d0.server r n.val = .badChunked := by
            cases d0.server
            · rw [errOf_client, decide_eq_true (by omega)]; rfl
            · rw [errOf_server, decide_eq_true (by omega)]; rfl
          rw [he] at hm4
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩,
            fun _ => stop_broken .BadChunked rfl rfl (hset' m _ hm1 (by omega) hm3 hm4),
            fun h => by simp [stopped] at h⟩
        · -- the section ends: its fields
          rw [hflv, hlo]
          simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok]
          have hfill : d2.buffered = true → d2.filled = n := fun h =>
            UScalar.eq_of_val_eq (hbufn h).1
          obtain ⟨b4, i2, a, a1, count, a2, sect, he1, he2, hb4, hcont, hread⟩ :=
            Http1TrailerEnd.end_branch d2 rest bytes n ls hbytes hfill hbl hnH (by omega) (by omega)
              (by rw [hbn]; exact hspn) hne hlo hcount hrows
          simp only [lift, bind_ok] at he1 he2
          rw [hbytes', bind_ok] at he1
          rw [he1, bind_ok]
          simp only [Std.uncurry_apply_pair]
          rw [he2, bind_ok]
          simp only [Std.uncurry_apply_pair]
          have hm1 : trailerRun d0.server b (specBytes C) (W'.take (n.val - 1)) =
              .more (specBytes C) := by
            rw [hrun1, hlo]; cases d0.server <;> rfl
          have hrn : trailerRun d0.server b (specBytes C) (W'.take n.val) =
              (if d0.server then
                (if hasFoldB ls then .broken (specBytes C) .obsFold
                else if tooLarge b (joinLines ls) then .broken (specBytes C) .trailerTooLarge
                else match parseFieldsStrict ls with
                  | some ts => .done (specBytes C) ts []
                  | none => .broken (specBytes C) .badChunked)
              else
                (match parseFieldsFold ls with
                | some ts => if tooLarge b (joinLines ls) then .broken (specBytes C) .trailerTooLarge
                    else .done (specBytes C) ts []
                | none => .broken (specBytes C) .badChunked)) := by
            rw [hrunn, Http1Rfc.TrailerRef.trailerRun_split_end d0.server b _ _ hspn hne []]
            rfl
          have hS2a : d2.after = d0.after := hS2.2.2.1.trans hS.2.2.1
          cases hcs : sect.continuation
          · -- the end of the body
            obtain ⟨tr, hparse, hcnt, bytes', hb', hrr⟩ := hread hcs
            have hsv' : d2.server = d0.server := hsrv
            have hdone : trailerRun d0.server b (specBytes C) (W'.take n.val) =
                .done (specBytes C) tr [] := by
              rw [hrn]
              rw [hcs, hsv'] at hcont
              rw [hsv'] at hparse
              cases hsv : d0.server
              · rw [hsv] at hparse
                simp only [Bool.false_eq_true, ↓reduceIte] at hparse ⊢
                rw [hparse, htlj]; rfl
              · rw [hsv] at hparse hcont
                simp only [↓reduceIte, Bool.true_and] at hparse hcont ⊢
                rw [← hcont, htlj, hparse]; rfl
            have htkx : taken.val ≤ rest.val.length := by omega
            have hi' : (core.num.Usize.wrapping_add out.consumed taken).val =
                out.consumed.val + taken.val := by
              rw [Http1BridgeLines.wadd _ _ (by omega)]
            simp only [↓reduceIte, http1.decoder.Decoder.stop, bind_ok, Std.uncurry_apply_pair,
              Bool.false_eq_true]
            refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, Or.inr (Or.inr
              ⟨rfl, by rw [hS2a], tr, ⟨hcnt, fun xs hxs k hk => ?_⟩, ?_⟩)⟩,
              fun h => by simp [stopped] at h⟩
            · unfold http1.decoder.Decoder.octets
              dsimp only
              cases hb4v : b4
              · have hd2b := hb4 hb4v
                have ho := hoct xs hxs
                unfold http1.decoder.Decoder.octets at ho
                rw [hd2b] at ho hbytes'
                simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at ho hbytes'
                rw [hb4v] at hb'
                simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb'
                subst hbytes' hb'
                exact ⟨_, ho, hrr k hk⟩
              · rw [hb4v] at hb'
                simp only [↓reduceIte] at hb' ⊢
                exact ⟨bytes', hb', hrr k hk⟩
            · simp only [took]
              rw [hi', List.take_add, ← hrv, ← List.append_assoc, chunked_tr hfr, sb_append]
              have : specBytes (rest.val.take taken.val) = (sb rest).take taken.val := by
                simp [sb, specBytes, List.map_take]
              rw [this]
              rw [show specBytes T ++ (sb rest).take taken.val =
                  (specBytes T ++ sb rest).take n.val by
                have hTl' := Http1DecoderChunks.sb_length T
                rw [List.take_append,
                  List.take_of_length_le (show (specBytes T).length ≤ n.val by omega), hTl']
                congr 2; omega]
              rw [hWn]
              exact hdone
          · -- an obs-fold: a server refuses it
            have hfo' : d0.server = true ∧ hasFoldB ls = true := by
              rw [hcs, hsrv] at hcont
              simpa using hcont.symm
            have hbr : trailerRun d0.server b (specBytes C) (W'.take n.val) =
                .broken (specBytes C) .obsFold := by
              rw [hrn, hfo'.1, hfo'.2]; rfl
            simp only [↓reduceIte, http1.decoder.Decoder.stop, bind_ok, Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩,
              fun _ => stop_broken .ObsFold rfl rfl
                (hset' n.val _ hTn hnW (by rw [show n.val - 1 = n.val - 1 from rfl]; exact hm1) hbr),
              fun h => by simp [stopped] at h⟩

      | TooLarge =>
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨K, hK, hKW, hopenK, htlK, hndp, hendok, hcrlt⟩ :=
          Http1TrailerStop.stop_tooLarge b hc.trailer hc.line W' s hout' hhalt hst' hposW
        obtain ⟨hinv0, hbcl, -, -⟩ := hhalt.2 hst' (Or.inl rfl)
        dsimp only [outOf] at hinv0 hbcl
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpH : s.pos ≤ HEAD.val := by
          have := tr_room hc W' (s.pos - 1) (by omega) hndp; omega
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls hndp hendok b
          hc.trailer hc.line K hK (by omega)
        rw [← hvv] at hp
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
          hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
        have hvK : v.val ≤ K := by
          have := hp K le_rfl; rw [htlK] at this; simpa using this
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopenK s.pos (by omega)
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        simp only [hv, hfl, bind_ok, Bool.true_or, Bool.or_false, Bool.and_true, ↓reduceIte,
          Std.uncurry_apply_pair]
        have hKp : K ≤ s.pos + 1 := by rcases hK with h | ⟨h, -⟩ <;> omega
        cases hfw : flaw
        · -- the lines can still be a section's: the limits are passed first
          have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
              false := by rw [← hflv, hfw]
          have hok : okq (W'.take s.pos) = true := by
            simp only [okq, hsp]
            revert h0
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          have hb0 : s.bare = false := by
            revert h0; cases s.bare <;> simp
          have hKp' : K = s.pos := by
            rcases hK with h | ⟨h, hbph, -⟩
            · exact h
            · exfalso
              unfold PhaseOk at hph; rw [hbph] at hph
              rw [hph.1] at hb0; cases hb0
          subst hKp'
          obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopenK
          have hrK : s.pos < r := by
            have := hr s.pos le_rfl; rw [hok] at this; simpa using this
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length s.pos r
            v.val hopenK hqs' hrunT hr hp (Or.inr hvK)
          have he : errOf d0.server r v.val = .trailerTooLarge := by
            unfold errOf; cases d0.server <;> simp <;> omega
          rw [he] at hm4
          have hS' := hset' m _ hm1 (by omega) hm3 hm4
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          cases hsv2 : d2.server
          · have hsv : d0.server = false := hsrv.symm.trans hsv2
            simp only [Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.give_up, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
              fun _ => stop_give_up hsv hev rfl hS', fun h => by simp [stopped] at h⟩
          · simp only [↓reduceIte, http1.decoder.Decoder.stop, bind_ok, Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
              fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
        · -- the lines are ruled out too: which came first decides
          have hKx : K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧
              ((sb bytes).take s.pos).getLast? = some bCR ∧
              ∃ x, (sb bytes)[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR) := by
            rw [hsb]
            rcases hK with h | ⟨h1, h2, h3, -, h5⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2, h3, h5⟩
          obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
            bytes (by omega) (by omega) ls t hsplitb hline hph hls hne K hKx (by omega)
          rw [hsb] at hrr'
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length K r'.val
            v.val hopenK (by omega) hrunT hrr' hp (Or.inr hvK)
          have hS' := hset' m _ hm1 (by omega) hm3 hm4
          simp only [hr', bind_ok]
          cases hsv2 : d2.server
          · have hsv : d0.server = false := hsrv.symm.trans hsv2
            rw [hsv, errOf_client] at hS'
            have hdv' : decide (r' ≤ v) = decide (r'.val ≤ v.val) := by simp
            rw [hdv']
            cases hdv : decide (r'.val ≤ v.val)
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.give_up,
                bind_ok, Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_give_up hsv hev rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
          · have hsv : d0.server = true := hsrv.symm.trans hsv2
            rw [hsv, errOf_server] at hS'
            have hdv' : decide (r' < v) = decide (r'.val < v.val) := by simp
            rw [hdv']
            cases hdv : decide (r'.val < v.val)
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_broken .TrailerTooLarge rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
            · simp only [hdv, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
      | BareLf =>
        have hob : (ref (TB d0) W').out = .bareLF := hout'
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨hlf, hopen, hndp, hendok, ⟨ls0, t0, hsp0, hcrl⟩, hcrlt, hsrvb, hclib⟩ :=
          Http1TrailerStop.stop_bare b hc.trailer hc.line W' s (Or.inl hob)
            (by rw [hob]; exact hhalt) hst' hposW (by rw [hob]; exact hfo)
        obtain ⟨hinv0, hbcl, hlfc, -⟩ := hhalt.2 hst' (Or.inr (Or.inl rfl))
        dsimp only [outOf] at hinv0 hbcl hlfc
        have hphc : s.phase ≠ .cr := (hlfc (Or.inl rfl)).2
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        rw [hsp] at hsp0
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
        obtain ⟨rfl, rfl⟩ := hsp0
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpl : s.pos < W'.length := (List.getElem?_eq_some_iff.mp hlf).1
        have hpH : s.pos < HEAD.val := tr_room hc W' s.pos (by omega) hndp
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls
          (Http1TrailerStop.noDec_mono _ hndp (by omega)) hendok b hc.trailer hc.line s.pos
          (Or.inl rfl) (by omega)
        rw [← hvv] at hp
        have hvle : v.val ≠ Usize.max → v.val ≤ s.pos := by
          intro hvm
          rw [hvv] at hvm ⊢
          exact over_le _ W' s (by omega) (Http1TrailerScanner.length_le s (by omega) hcrlt)
            (fun _ _ ho => lone_cr hsp hposW hline hph hphc hlf hbcl ho) hvm
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopen s.pos le_rfl
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        have hvmx : (v = core.num.Usize.MAX) ↔ v.val = Usize.max := by
          rw [Http1BridgeLines.usize_eq, Http1BridgeLines.max_val]
        -- with the flaw found, where the lines are ruled out
        have hruled : ∀ flaw, (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) ||
            s.bare) = flaw → flaw = true → okq (W'.take s.pos) = false := by
          intro flaw hflv hft
          rw [hft] at hflv
          simp only [okq, hsp]
          cases hb : s.bare
          · rw [hb] at hflv; revert hflv
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          · rw [bare_tail hph hb hphc (fun hpb hl => by
              have hl' : (W'.take s.pos).getLast? = some bCR := by
                rw [(split_shape _ _ _ hsp).1,
                  List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hl)]
                exact hl
              rcases hbcl hpb hl' with h | ⟨x, hx, hxl, -⟩
              · omega
              · rw [hlf] at hx; exact absurd (Option.some.inj hx).symm hxl) (!ls.isEmpty)]
            simp
        have htl1 : d0.server = true → tlq b (W'.take (s.pos + 1)) = false := by
          intro hsv
          cases h : tlq b (W'.take (s.pos + 1))
          · rfl
          · have := (hsrvb hsv).mpr h; rw [hob] at this; cases this
        obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopen
        by_cases hvm : v = core.num.Usize.MAX
        · -- no limit passed before the LF: the LF rules the lines out
          have hvm' : v.val = Usize.max := hvmx.mp hvm
          simp only [hv, hvm, bne_self_eq_false, Bool.and_false, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair,
            http1.decoder.Decoder.stop]
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
            v.val hopen hlf hsp hcrl hqs' hrunT hr hp
          have he : errOf d0.server (min r (s.pos + 1))
              (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                else s.pos + 2) = .badChunked := by
            rw [ite_f (by omega)]
            cases hsv : d0.server
            · have hle : min r (s.pos + 1) ≤
                  (if tlq b (W'.take (s.pos + 1)) = true then s.pos + 1 else s.pos + 2) := by
                split <;> omega
              rw [errOf_client, decide_eq_true hle]; rfl
            · rw [errOf_server, htl1 hsv]; simp
          rw [he] at hm4
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩,
            fun _ => stop_broken .BadChunked rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
            fun h => by simp [stopped] at h⟩
        · have hvm' : v.val ≠ Usize.max := fun h => hvm (hvmx.mpr h)
          have hvp := hvle hvm'
          have hbne : (v != core.num.Usize.MAX) = true := by simpa using hvm
          obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
            hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
          simp only [hv, hbne, hfl, Bool.and_true, Bool.or_false, Bool.false_or, ↓reduceIte,
            bind_ok, Std.uncurry_apply_pair]
          cases hfw : flaw
          · -- the lines can still be a section's: the limits were passed first
            have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
                false := by rw [← hflv, hfw]
            have hok : okq (W'.take s.pos) = true := by
              simp only [okq, hsp]
              revert h0
              cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
            have hrK : s.pos < r := by
              have := hr s.pos le_rfl; rw [hok] at this; simpa using this
            obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
              v.val hopen hlf hsp hcrl hqs' hrunT hr hp
            have he : errOf d0.server (min r (s.pos + 1))
                (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                  else s.pos + 2) = .trailerTooLarge := by
              rw [ite_t hvp]
              cases d0.server
              · rw [errOf_client]; simp; omega
              · rw [errOf_server]; simp; omega
            rw [he] at hm4
            have hS' := hset' mm _ hm1 (by omega) hm3 hm4
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            cases hsv2 : d2.server
            · have hsv : d0.server = false := hsrv.symm.trans hsv2
              simp only [Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.give_up, bind_ok,
                Std.uncurry_apply_pair]
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_give_up hsv hev rfl hS', fun h => by simp [stopped] at h⟩
            · simp only [↓reduceIte, http1.decoder.Decoder.stop, bind_ok, Std.uncurry_apply_pair]
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
          · -- both: which came first decides
            obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
              bytes (by omega) (by omega) ls t hsplitb hline hph hls hne s.pos (Or.inl rfl)
              (by omega)
            rw [hsb] at hrr'
            obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos
              r'.val v.val hopen hlf hsp hcrl hqs' hrunT hrr' hp
            rw [ite_t hvp] at hm4
            have hS' := hset' mm _ hm1 (by omega) hm3 hm4
            simp only [hr', bind_ok]
            cases hsv2 : d2.server
            · have hsv : d0.server = false := hsrv.symm.trans hsv2
              rw [hsv, errOf_client] at hS'
              have hdv' : decide (r' ≤ v) = decide (min r'.val (s.pos + 1) ≤ v.val) := by
                simp only [decide_eq_decide, UScalar.le_equiv]; omega
              rw [hdv']
              cases hdv : decide (min r'.val (s.pos + 1) ≤ v.val)
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.give_up,
                  bind_ok, Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                  fun _ => stop_give_up hsv hev rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                  fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
            · have hsv : d0.server = true := hsrv.symm.trans hsv2
              rw [hsv, errOf_server] at hS'
              have hdv' : decide (r' < v) = decide (min r'.val (s.pos + 1) < v.val) := by
                simp only [decide_eq_decide, UScalar.lt_equiv]; omega
              rw [hdv']
              cases hdv : decide (min r'.val (s.pos + 1) < v.val)
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                  fun _ => stop_broken .TrailerTooLarge rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
              · simp only [hdv, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
                  fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
      | BareLfOver =>
        have hob : (ref (TB d0) W').out = .bareLFOver := hout'
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨hlf, hopen, hndp, hendok, ⟨ls0, t0, hsp0, hcrl⟩, hcrlt, hsrvb, hclib⟩ :=
          Http1TrailerStop.stop_bare b hc.trailer hc.line W' s (Or.inr hob)
            (by rw [hob]; exact hhalt) hst' hposW (by rw [hob]; exact hfo)
        obtain ⟨hinv0, hbcl, hlfc, -⟩ := hhalt.2 hst' (Or.inr (Or.inr rfl))
        dsimp only [outOf] at hinv0 hbcl hlfc
        have hphc : s.phase ≠ .cr := (hlfc (Or.inr rfl)).2
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        rw [hsp] at hsp0
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
        obtain ⟨rfl, rfl⟩ := hsp0
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpl : s.pos < W'.length := (List.getElem?_eq_some_iff.mp hlf).1
        have hpH : s.pos < HEAD.val := tr_room hc W' s.pos (by omega) hndp
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls
          (Http1TrailerStop.noDec_mono _ hndp (by omega)) hendok b hc.trailer hc.line s.pos
          (Or.inl rfl) (by omega)
        rw [← hvv] at hp
        have hvle : v.val ≠ Usize.max → v.val ≤ s.pos := by
          intro hvm
          rw [hvv] at hvm ⊢
          exact over_le _ W' s (by omega) (Http1TrailerScanner.length_le s (by omega) hcrlt)
            (fun _ _ ho => lone_cr hsp hposW hline hph hphc hlf hbcl ho) hvm
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopen s.pos le_rfl
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        have hvmx : (v = core.num.Usize.MAX) ↔ v.val = Usize.max := by
          rw [Http1BridgeLines.usize_eq, Http1BridgeLines.max_val]
        -- with the flaw found, where the lines are ruled out
        have hruled : ∀ flaw, (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) ||
            s.bare) = flaw → flaw = true → okq (W'.take s.pos) = false := by
          intro flaw hflv hft
          rw [hft] at hflv
          simp only [okq, hsp]
          cases hb : s.bare
          · rw [hb] at hflv; revert hflv
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          · rw [bare_tail hph hb hphc (fun hpb hl => by
              have hl' : (W'.take s.pos).getLast? = some bCR := by
                rw [(split_shape _ _ _ hsp).1,
                  List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hl)]
                exact hl
              rcases hbcl hpb hl' with h | ⟨x, hx, hxl, -⟩
              · omega
              · rw [hlf] at hx; exact absurd (Option.some.inj hx).symm hxl) (!ls.isEmpty)]
            simp
        have hsv : d0.server = true := by
          cases h : d0.server
          · have := hclib h; rw [hob] at this; cases this
          · rfl
        have hsv2 : d2.server = true := hsrv.trans hsv
        have htl1 : tlq b (W'.take (s.pos + 1)) = true := (hsrvb hsv).mp hob
        obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
          hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
        simp only [hv, hfl, Bool.true_or, Bool.and_true, ↓reduceIte, bind_ok,
          Std.uncurry_apply_pair, hsv2]
        cases hfw : flaw
        · -- the lines can still be a section's: the limits are passed first
          have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
              false := by rw [← hflv, hfw]
          have hok : okq (W'.take s.pos) = true := by
            simp only [okq, hsp]
            revert h0
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopen
          have hrK : s.pos < r := by
            have := hr s.pos le_rfl; rw [hok] at this; simpa using this
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
            v.val hopen hlf hsp hcrl hqs' hrunT hr hp
          have he : errOf d0.server (min r (s.pos + 1))
              (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                else s.pos + 2) = .trailerTooLarge := by
            rw [hsv, htl1, errOf_server]
            have hrm : min r (s.pos + 1) = s.pos + 1 := by omega
            rw [hrm]
            by_cases hvp : v.val ≤ s.pos
            · rw [ite_t hvp, decide_eq_false (by omega)]; rfl
            · rw [ite_f hvp]; simp
          rw [he] at hm4
          have hS' := hset' mm _ hm1 (by omega) hm3 hm4
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, http1.decoder.Decoder.stop,
            Std.uncurry_apply_pair]
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
            fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
        · -- both: which came first decides
          have hno := hruled _ hflv.symm hfw
          obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
            bytes (by omega) (by omega) ls t hsplitb hline hph hls hne s.pos (Or.inl rfl)
            (by omega)
          rw [hsb] at hrr'
          have hrp : r'.val ≤ s.pos := by
            have := hrr' s.pos le_rfl; rw [hno] at this; simpa using this
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos
            r'.val v.val hopen hlf hsp hcrl hqs' hrunT hrr' hp
          rw [htl1, Nat.min_eq_left (by omega)] at hm4
          simp only [hr', bind_ok]
          have hp'' : (if v.val ≤ s.pos then v.val else
              if true = true then s.pos + 1 else s.pos + 2) =
              (if v.val ≤ s.pos then v.val else s.pos + 1) := by simp
          rw [hp''] at hm4
          by_cases hdv : r'.val < (if v.val ≤ s.pos then v.val else s.pos + 1)
          · have hrv : decide (r' < v) = true := by
              simp only [decide_eq_true_eq, UScalar.lt_equiv]
              by_cases hvp : v.val ≤ s.pos
              · rw [ite_t hvp] at hdv; exact hdv
              · omega
            have he : errOf d0.server r'.val (if v.val ≤ s.pos then v.val else s.pos + 1) =
                .badChunked := by
              rw [hsv, errOf_server, decide_eq_true hdv]; rfl
            rw [he] at hm4
            simp only [hrv, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
              fun _ => stop_broken .BadChunked rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
              fun h => by simp [stopped] at h⟩
          · have hrv : decide (r' < v) = false := by
              simp only [decide_eq_false_iff_not, UScalar.lt_equiv]
              by_cases hvp : v.val ≤ s.pos
              · rw [ite_t hvp] at hdv; exact hdv
              · rw [ite_f hvp] at hdv; omega
            have he : errOf d0.server r'.val (if v.val ≤ s.pos then v.val else s.pos + 1) =
                .trailerTooLarge := by
              rw [hsv, errOf_server, decide_eq_false hdv]; rfl
            rw [he] at hm4
            simp only [hrv, Bool.false_eq_true, ↓reduceIte, http1.decoder.Decoder.stop, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩,
              fun _ => stop_broken .TrailerTooLarge rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
              fun h => by simp [stopped] at h⟩


/-! ## The decoder's account of the trailer section -/

/-- The account `TrailerPart` the decoder has of a chunked body's trailer
section (`decoder.rs` `Decoder::trailers`), for the decoder `d0` that read the
chunked head with these limits. -/
def trailerPart (hc : Ctx b d0) : TrailerPart b d0 where
  At := TAt b d0
  Done := TDone b d0
  start := fun d _ h => tat_start b d0 d h
  more := fun d T _ h c => tat_more b d0 d T h c
  move := fun d T P C x out hS hs hT hx hk hev hstop hfr =>
    move hc d T P C x out hS hs hT hx hk hev hstop hfr

/-- A server's call that ends the body ends it as the request reading asks
(`Http1DecoderRequest.ChunkDone`). -/
theorem trailer_done (hc : Ctx b d0) (hsrv : d0.server = true) (P C x : List U8) (o : Step)
    (d1 : Decoder HEAD LINES) (h : (trailerPart hc).Done P C x o d1) :
    Http1DecoderRequest.ChunkDone b P C x o d1 := by
  obtain ⟨hev, -, tr, hR, hrun⟩ := h
  exact ⟨hev, tr, hR, by rw [← hsrv]; exact hrun⟩

/-- A client's call that ends the body ends it as the response reading asks
(`Http1DecoderResponse.RespChunkDone`), with the stop the decoder keeps. -/
theorem trailer_done_client (hc : Ctx b d0) (hsrv : d0.server = false) (P C x : List U8)
    (o : Step) (d1 : Decoder HEAD LINES) (h : (trailerPart hc).Done P C x o d1) :
    Http1DecoderResponse.RespChunkDone b d0.after P C x o d1 := by
  obtain ⟨hev, hst, tr, hR, hrun⟩ := h
  exact ⟨hev, hst, tr, hR, by rw [← hsrv]; exact hrun⟩

/-- Every run of the decoder over a chunked body, from the state `enter`
leaves after a chunked head, the octets after the head cut into segments
anyhow (each shorter than `usize::MAX`): `Http1DecoderChunked.chunked_runs`
with the decoder's own account of the trailer section. A run that does not
stop has taken every octet and the reference reads a body that can still go
on, with the content reported; a run that stops reports a broken body where
the reference first rules it out, with its error, or (a client) gives up on a
body over its limits where the reference first finds it so, or ends the body
with `EndBody` where the reference reads a whole body, the trailer fields
read through `Decoder::fields`. -/
theorem decoder_chunked_runs (d : Decoder HEAD LINES) (hc : Ctx b d) (hs : d.state = .ChunkSize)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length < Usize.max) (hsg : ∀ seg ∈ segs, seg.length < Usize.max) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      ((∀ a ∈ outs, a.2.1.stop = none) ∧ Feed.taken took outs = held ++ segs.flatten ∧
        chunkedRun d.server b (specBytes (held ++ segs.flatten)) =
          .more (specBytes (Feed.gathered contentOf outs))) ∨
      (∃ pre x o y, outs = pre ++ [(x, o, d')] ∧
        Feed.taken took pre ++ x ++ y = held ++ segs.flatten ∧ o.stop.isSome = true ∧
        ((∃ e, o.event = some (.BrokenBody e) ∧ Settles b d.server [] (held ++ segs.flatten)
            (Feed.gathered contentOf outs) (Http1Bridge.Head.requestErr e)) ∨
          (d.server = false ∧ o.event = none ∧ ∃ e, (e = .contentTooLarge ∨ e = .trailerTooLarge) ∧
            Settles b d.server [] (held ++ segs.flatten) (Feed.gathered contentOf outs) e) ∨
          TDone b d (Feed.taken took pre) (Feed.gathered contentOf pre) x o d')) :=
  chunked_runs b d (trailerPart hc) hs hline hb owed held segs hh hsg

end Http1TrailerPart

#print axioms Http1TrailerPart.trailerPart
#print axioms Http1TrailerPart.trailer_done
#print axioms Http1TrailerPart.trailer_done_client
#print axioms Http1TrailerPart.decoder_chunked_runs
