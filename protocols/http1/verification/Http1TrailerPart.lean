import Http1DecoderChunked
import Http1DecoderHeadScan
-- import Http1TrailerRuled
-- import Http1TrailerOver
import Http1TrailerVerdict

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

/-- The trailer fields a decoder holds, over the segment `z` of the call that
reported `EndBody`: one row per field, its name and value in `octets`. -/
def TrailersRead (s : Decoder HEAD LINES) (z : List U8) (tr : List Field) : Prop :=
  s.fields.val = tr.length ∧ ∀ xs : Slice U8, xs.val = z → ∀ k (hk : k < tr.length),
    ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧ ∃ row, s.rows.val[k]? = some row ∧
      (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
        (bytes.val.take row.name_end.val).drop row.start.val else []).map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].name ∧
      (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
        (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].value

/-- A call that ends the body: `EndBody` and what follows the message, and the
reference reads, in the octets taken so far, a whole body with the content
reported and the trailer fields the decoder holds. -/
def TDone (P C x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  o.event = some .EndBody ∧ o.stop = some d0.after ∧ ∃ tr, TrailersRead d1 x tr ∧
    chunkedRun d0.server b (specBytes (P ++ x.take (took o))) = .done (specBytes C) tr []

/-- The decoder `d0` read the chunked body's head with these limits: its trailer
bounds are `fn bounds`'s, its buffer and rows hold every section within the
limits (`fn fits`), and `b` bounds the trailer section as the decoder does. -/
structure Ctx : Prop where
  bounds : http1.decoder.bounds d0.config.limits d0.server false = ok d0.trailer_bounds
  fits : Http1BridgeDecoder.Fits d0.config.limits HEAD.val LINES.val
  head : HEAD.val < Usize.max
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
  have := hc.fits.2.1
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
          Http1Rfc.StopAt (TB d0) W' found d2.scanner d2.rows ∧
          ((∀ n, found ≠ .End n ∧ found ≠ .EndOver n) → sb bytes = W') ∧
          (∀ n, found = .End n → taken.val + T.length = n.val ∧
            (specBytes T ++ sb rest).take n.val <+: sb bytes ∧
            sb bytes <+: specBytes T ++ sb rest)) := by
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
          fun n hn => ⟨?_, List.take_prefix _ _, List.prefix_refl _⟩⟩⟩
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
        hqd (tr_room hc) hqH hc.head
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
        refine ⟨by rw [← hsn]; omega, by rw [hsb], by rw [hsb]; exact List.take_prefix _ _⟩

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

/-- A call in the trailer section: what `TrailerPart.move` asks. -/
theorem move (hc : Ctx b d0) (d : Decoder HEAD LINES) (T P C : List U8) (x : Slice U8)
    (out : Step) (hS : Same d0 d) (hs : d.state = .Trailers) (hT : TAt b d0 d T)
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
    sorry

end Http1TrailerPart
