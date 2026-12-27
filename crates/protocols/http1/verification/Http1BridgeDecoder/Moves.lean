import FictionetProtoHttp1
import Http1BridgeClass
import Http1ChunkLine
import Http1BridgeLines
import Http1DecoderBody.DecoderSpecs
import Http1DecoderBody.DecoderHeadSpecs
import Http1DecoderBody.DecoderScanSpecs

/-! # Bridge: `decoder.rs`, the decoder's own moves

`crates/protocols/http1/src/http1/decoder.rs` steps one side of a connection over
the octets of the stream, a segment at a time. This file proves, for the
decoder's own functions, that the translated function returns `ok` and what
it returns, in the spec's terms (`Http1Spec`, `Http1Spec.Ref`):

- `max_start_spec`, `fits_spec`: the sizes the decoder checks when it is
  made, as natural numbers.
- `content_spec`: content of a known extent is the next
  `min (octets left in the segment) left` octets of the segment, as one
  event, as `requestBody` and `responseBody` take `ah.take n`.
- `chunk_end_cr`, `chunk_end_lf`: the CRLF after chunk data, octet by octet, as
  `chunksGo` reads it: a CR, then an LF; any other octet is `badChunked`.
- the moves `begin`, `request`, `response`, `stop`, `give_up`, `finish`,
  `chunk_line` and `enter`, and the arms of `advance` that read content or
  end a body.
- `chunk_size_spec`: a chunk-size line, read through `chunk_line.rs`'s
  reader (`Http1ChunkLine`): the reader's abstract state after the octets
  taken is `Http1ChunkLineFacts.afeed` of them, and the step is `SizeStep`
  of that state (zero starts the trailer section, a size within the budget
  starts the chunk's data, a larger one is refused, a line that cannot be
  one is `badChunked`).

The head and the trailer section are read through `lines.rs`, `head.rs` and
`field.rs`, whose bridges are in their own files. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte)
open CodecMeaning CodecInputProofs
open Http1Bridge (wadd_val wsub_val at_lt at_ge cast16_eq_iff cast16_ne_256)

namespace Http1BridgeDecoder

abbrev Decoder := http1.decoder.Decoder
abbrev Step := http1.decoder.Step
abbrev Limits := http1.head.Limits

/-! ## Casts between `usize` and `u64` -/

/-- A `usize` fits a `u64` on both platform widths. -/
theorem usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

/-- A `u64` no larger than the `usize` maximum casts exactly. -/
theorem u64_usize_val (x : U64) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  have hc := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hc

theorem u64_wsub_val (a b : U64) (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq]
  generalize hS : UScalar.size UScalarTy.U64 = S
  have ha : a.val < S := by rw [← hS]; exact a.hSize
  have : a.val + (S - b.val) = (a.val - b.val) + S := by omega
  rw [this, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Sizes checked when the decoder is made -/

/-- `max_start`: the longest start-line read to its end, a method and a
target at their limits, two SP and an HTTP-version with its CR; none when
that does not fit a `usize`. -/
theorem max_start_spec (l : Limits) :
    ∃ r, http1.decoder.max_start l = ok r ∧
      (∀ s, r = some s → s.val = l.max_method.val + l.max_target.val + 10) ∧
      (r = none → Usize.max < l.max_method.val + l.max_target.val + 10) := by
  have hten : (10#usize : Usize).val = 10 := by simp
  unfold http1.decoder.max_start
  simp only [lift, bind_ok]
  have h1 := Usize.checked_add_bv_spec l.max_method l.max_target
  cases e1 : Usize.checked_add l.max_method l.max_target with
  | none =>
    rw [e1] at h1
    simp only at h1
    exact ⟨none, rfl, by simp, fun _ => by omega⟩
  | some sum =>
    rw [e1] at h1
    simp only at h1
    dsimp only
    have h2 := Usize.checked_add_bv_spec sum 10#usize
    cases e2 : Usize.checked_add sum 10#usize with
    | none =>
      rw [e2] at h2
      simp only at h2
      exact ⟨none, rfl, by simp, fun _ => by omega⟩
    | some s =>
      rw [e2] at h2
      simp only at h2
      refine ⟨some s, rfl, ?_, by simp⟩
      intro s' hs'
      cases hs'
      omega

/-- The limit a client reads a response head within (`max_response`): a
status-line of `max_status_line` octets, its CRLF, a header section of
`max_header` octets, less one. -/
def respLimit (l : Limits) : Nat := l.max_status_line.val + l.max_header.val + 1

/-- The limit on the octets a head's field lines can take: its field section
on a server, the whole head on a client. -/
def headLimit (l : Limits) (server : Bool) : Nat := if server then l.max_header.val else respLimit l

/-- The head buffer a side needs beside the request head (`client_head`): none
on a server; on a client a response head within `respLimit` and the octets
the scanner reads past it. -/
def respNeed (l : Limits) (server : Bool) : Nat :=
  if server then 0 else l.max_status_line.val + l.max_header.val + 9

/-- What `fits` checks, as natural numbers: a head buffer of `head` octets
holds the longest head a server reads to its end (an ignored empty line, a
start-line at its limits with its CRLF, one octet past it, the field
section and two octets past its limit), on a client the longest response head
it reads (`respNeed`), and a trailer section with two octets past its limit;
offsets into it fit a `u32`; and a table of `lines` rows holds every line of
either section of this side, a line being at least three octets. -/
def Fits (l : Limits) (server : Bool) (head lines : Nat) : Prop :=
  l.max_method.val + l.max_target.val + l.max_header.val + 19 ≤ head ∧
  respNeed l server ≤ head ∧
  l.max_trailer.val + 2 ≤ head ∧ head ≤ 4294967295 ∧
  headLimit l server < 3 * lines ∧ l.max_trailer.val < 3 * lines ∧ 3 * lines ≤ Usize.max

instance (l : Limits) (server : Bool) (head lines : Nat) : Decidable (Fits l server head lines) := by
  unfold Fits; infer_instance

/-- `max_response`: `respLimit`, when it fits a `usize`. -/
theorem max_response_spec (l : Limits) :
    ∃ r, http1.decoder.max_response l = ok r ∧ (respLimit l ≤ Usize.max → r.val = respLimit l) := by
  unfold http1.decoder.max_response respLimit
  simp only [lift, bind_ok]
  refine ⟨_, rfl, fun h => ?_⟩
  have h1 : (1#usize : Usize).val = 1 := by simp
  have e1 := Http1Bridge.wadd_val l.max_status_line l.max_header (by omega)
  have e2 := Http1Bridge.wadd_val (core.num.Usize.wrapping_add l.max_status_line l.max_header)
    1#usize (by rw [e1, h1]; omega)
  rw [e2, e1, h1]

/-- `client_head`: the head buffer a client needs, none when it does not fit
a `usize`. -/
theorem client_head_spec (l : Limits) :
    ∃ r, http1.decoder.client_head l = ok r ∧
      (∀ s, r = some s → s.val = l.max_status_line.val + l.max_header.val + 9) ∧
      (r = none → Usize.max < l.max_status_line.val + l.max_header.val + 9) := by
  have hnine : (9#usize : Usize).val = 9 := by simp
  unfold http1.decoder.client_head
  simp only [lift, bind_ok]
  have h1 := Usize.checked_add_bv_spec l.max_status_line l.max_header
  cases e1 : Usize.checked_add l.max_status_line l.max_header with
  | none =>
    rw [e1] at h1
    simp only at h1
    exact ⟨none, rfl, by simp, fun _ => by omega⟩
  | some sum =>
    rw [e1] at h1
    simp only at h1
    dsimp only
    have h2 := Usize.checked_add_bv_spec sum 9#usize
    cases e2 : Usize.checked_add sum 9#usize with
    | none =>
      rw [e2] at h2
      simp only at h2
      exact ⟨none, rfl, by simp, fun _ => by omega⟩
    | some s =>
      rw [e2] at h2
      simp only at h2
      refine ⟨some s, rfl, ?_, by simp⟩
      intro s' hs'
      cases hs'
      omega

theorem u32_max_usize : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
  have h : (core.num.U32.MAX : U32).val = 4294967295 := by
    simp [core.num.U32.MAX, U32.rMax]
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all), h]

/-- `fits` is `Fits`. -/
theorem fits_spec (l : Limits) (server : Bool) (head lines : Usize) :
    http1.decoder.fits l head lines server = ok (decide (Fits l server head.val lines.val)) := by
  have hhead : head.val ≤ Usize.max := by scalar_tac
  have hnine : (9#usize : Usize).val = 9 := by simp
  have htwo : (2#usize : Usize).val = 2 := by simp
  have hthree : (3#usize : Usize).val = 3 := by simp
  have hu := u32_max_usize
  obtain ⟨r, hr, hsome, hnone⟩ := max_start_spec l
  obtain ⟨sec, hsec, hsecv⟩ : ∃ sec : Usize, (if server then ok (l, l.max_header) else do
      let section1 ← http1.decoder.max_response l
      ok (l, section1)) = ok (l, sec) ∧
      (respNeed l server ≤ Usize.max → sec.val = headLimit l server) := by
    cases server
    · obtain ⟨x, hx, hxv⟩ := max_response_spec l
      refine ⟨x, by simp [hx], fun h => ?_⟩
      simp only [headLimit, respNeed, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact hxv (by unfold respLimit; omega)
    · exact ⟨l.max_header, by simp, fun _ => by simp [headLimit]⟩
  obtain ⟨resp, hresp, hrsome, hrnone⟩ : ∃ resp : Option Usize,
      (if server then ok (some 0#usize) else http1.decoder.client_head l) = ok resp ∧
      (∀ s, resp = some s → s.val = respNeed l server) ∧
      (resp = none → Usize.max < respNeed l server) := by
    cases server
    · obtain ⟨x, hx, hxs, hxn⟩ := client_head_spec l
      exact ⟨x, by simp [hx], fun s hs => by simpa [respNeed] using hxs s hs,
        fun hn => by simpa [respNeed] using hxn hn⟩
    · exact ⟨some 0#usize, by simp, fun s hs => by cases hs; simp [respNeed], by simp⟩
  unfold http1.decoder.fits
  rw [hr]
  simp only [lift, bind_ok]
  have ht := Usize.checked_add_bv_spec l.max_trailer 2#usize
  have hm := Usize.checked_mul_bv_spec lines 3#usize
  rw [hthree] at hm
  cases r with
  | none =>
    have := hnone rfl
    simp only
    congr 1
    symm
    simp only [decide_eq_false_iff_not, Fits]
    omega
  | some start =>
    have hs := hsome start rfl
    simp only
    rw [hsec]
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [hresp]
    simp only [bind_ok]
    have ha := Usize.checked_add_bv_spec start l.max_header
    cases ea : Usize.checked_add start l.max_header with
    | none =>
      rw [ea] at ha
      simp only at ha
      simp only [bind_ok]
      congr 1
      symm
      simp only [decide_eq_false_iff_not, Fits]
      omega
    | some sum =>
      rw [ea] at ha
      simp only at ha
      have hw := Usize.checked_add_bv_spec sum 9#usize
      simp only [bind_ok]
      cases ew : Usize.checked_add sum 9#usize with
      | none =>
        rw [ew] at hw
        simp only at hw
        simp only
        congr 1
        symm
        simp only [decide_eq_false_iff_not, Fits]
        omega
      | some whole =>
        rw [ew] at hw
        simp only at hw
        cases resp with
        | none =>
          have := hrnone rfl
          simp only
          congr 1
          symm
          simp only [decide_eq_false_iff_not, Fits]
          omega
        | some need =>
          have hneed := hrsome need rfl
          cases et : Usize.checked_add l.max_trailer 2#usize with
          | none =>
            rw [et] at ht
            simp only at ht
            simp only
            congr 1
            symm
            simp only [decide_eq_false_iff_not, Fits]
            omega
          | some trailer =>
            rw [et] at ht
            simp only at ht
            cases em : Usize.checked_mul lines 3#usize with
            | none =>
              rw [em] at hm
              simp only at hm
              simp only
              congr 1
              symm
              simp only [decide_eq_false_iff_not, Fits]
              omega
            | some rows =>
              rw [em] at hm
              simp only at hm
              obtain ⟨ha1, ha2, -⟩ := ha
              obtain ⟨hw1, hw2, -⟩ := hw
              obtain ⟨ht1, ht2, -⟩ := ht
              obtain ⟨hm1, hm2, -⟩ := hm
              simp only
              congr 1
              have e1 : (whole ≤ head) ↔ whole.val ≤ head.val := Iff.rfl
              have e0 : (need ≤ head) ↔ need.val ≤ head.val := Iff.rfl
              have e2 : (trailer ≤ head) ↔ trailer.val ≤ head.val := Iff.rfl
              have e3 : (head ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize)) ↔
                  head.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize).val := Iff.rfl
              have e4 : (sec < rows) ↔ sec.val < rows.val := Iff.rfl
              have e5 : (l.max_trailer < rows) ↔ l.max_trailer.val < rows.val := Iff.rfl
              have hsv := hsecv (by rw [← hneed]; scalar_tac)
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e0, e2, e3, e4,
                e5, Fits, hsv]
              omega

/-! ## Moves between states -/

theorem stop_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (event : http1.decoder.Event) (after : http1.head.After) :
    http1.decoder.Decoder.stop self out event after =
      ok ({ self with state := .Stopped after },
        { out with event := some event, stop := some after }) :=
  Http1DecoderBody.stop_eq self out event after

theorem give_up_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) :
    http1.decoder.Decoder.give_up self out =
      ok ({ self with state := .Stopped .Close }, { out with stop := some .Close }) :=
  Http1DecoderBody.give_up_eq self out

/-- `finish`: the end of a body with no trailer section. -/
theorem finish_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) :
    http1.decoder.Decoder.finish self out =
      ok ({ self with fields := 0#usize, state := .Stopped self.after },
        { out with event := some .EndBody, stop := some self.after }) := by
  rw [Http1DecoderBody.finish_eq, Http1DecoderBody.stop_eq]

/-- `chunk_line`: a fresh chunk-size line reader, against the content still
taken. -/
theorem chunk_line_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) :
    ∃ cl, http1.chunk_line.ChunkLine.new self.budget false = ok cl ∧
      http1.decoder.Decoder.chunk_line self =
        ok { self with state := .ChunkSize, line := cl } := by
  rw [Http1DecoderBody.chunk_line_eq, Http1DecoderBody.chunk_line_new_eq]
  simp only [bind_ok]
  exact ⟨_, rfl, rfl⟩

/-- The reader `chunk_line` starts is the reference's chunk-size line reader
at its start (`Http1ChunkLine.Rel` with `init`), for a recipient that rejects
a bare CR (the strict profile, RFC 9112 2.2). -/
theorem chunk_line_rel {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (ch : Http1Spec.Choices) (hc : Http1ChunkLine.F.isReplace ch = false) :
    ∃ cl, http1.decoder.Decoder.chunk_line self =
        ok { self with state := .ChunkSize, line := cl } ∧
      Http1ChunkLine.Rel ch self.budget cl Http1ChunkLine.F.init := by
  obtain ⟨cl, hn, hcl⟩ := chunk_line_spec self
  obtain ⟨cl', hn', hrel⟩ := Http1ChunkLine.new_spec ch self.budget false hc
  rw [hn] at hn'
  have he : cl = cl' := by simpa using hn'
  subst he
  exact ⟨cl, hcl, hrel⟩

/-- `begin`: the head of a new message, read from the next octet given. -/
theorem begin_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) :
    ∃ s, http1.lines.Scanner.new true = ok s ∧
      http1.decoder.Decoder.begin self = ok { self with
        state := .Head, scanner := s, buffered := false, filled := 0#usize,
        origin := 0#usize, fields := 0#usize } := by
  rw [Http1DecoderBody.begin_eq, Http1BridgeLines.scanner_new_eq]
  simp only [bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem request_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) :
    http1.decoder.Decoder.impl.request self = http1.decoder.Decoder.begin self :=
  Http1DecoderBody.request_eq self

theorem response_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (asked : http1.head.Asked) :
    http1.decoder.Decoder.impl.response self asked =
      http1.decoder.Decoder.begin { self with asked } :=
  Http1DecoderBody.response_eq self asked

/-- `enter`: after a head of `kind`, the state its body starts in; a body that
frames no octets stops the message (`requestBody` and `responseBody` with
`.length 0`, `.none`, `.tunnel`, `.switched`). -/
theorem enter_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : Step) :
    ∃ r, http1.decoder.Decoder.enter self kind out = ok r ∧
      (match kind with
        | .None | .Tunnel | .Switched =>
          r = ({ self with state := .Stopped self.after }, { out with stop := some self.after })
        | .Length n =>
          if n.val = 0 then
            r = ({ self with state := .Stopped self.after }, { out with stop := some self.after })
          else r = ({ self with state := .Length n }, out)
        | .Chunked => r.2 = out ∧ ∃ cl, http1.chunk_line.ChunkLine.new self.budget false = ok cl ∧
            r.1 = { self with state := .ChunkSize, line := cl }
        | .UntilClose => r = ({ self with state := .UntilClose }, out)) := by
  rw [Http1DecoderBody.enter_eq]
  cases kind with
  | None => exact ⟨_, rfl, rfl⟩
  | Tunnel => exact ⟨_, rfl, rfl⟩
  | Switched => exact ⟨_, rfl, rfl⟩
  | UntilClose => exact ⟨_, rfl, rfl⟩
  | Chunked =>
    obtain ⟨cl, hn, hcl⟩ := chunk_line_spec self
    dsimp only
    rw [hcl]
    simp only [bind_ok]
    exact ⟨_, rfl, rfl, cl, hn, rfl⟩
  | Length n =>
    by_cases h0 : n.val = 0
    · have hn : n = 0#u64 := UScalar.eq_of_val_eq (by simp [h0])
      subst hn
      exact ⟨_, rfl, by simp⟩
    · have hn : n ≠ 0#u64 := fun e => h0 (by rw [e]; simp)
      refine ⟨({ self with state := .Length n }, out), ?_, by simp [h0]⟩
      dsimp only
      split
      · rename_i h'; exact absurd h' hn
      · rfl

/-! ## Content of a known extent -/

/-- How many content octets a step takes: all the segment holds past what is
taken, up to `left`. -/
def takes (len consumed left : Nat) : Nat := min (len - consumed) left

/-- `content`: the next `takes` octets of the segment are one content event,
the range of the segment from `out.consumed`; none when there are none. So
the content the decoder reports over any segmentation of `ah` is
`ah.take n` for a body of `n` octets, as `requestBody` and `responseBody`
have it. -/
theorem content_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (left : U64) (hc : out.consumed.val ≤ segment.length) :
    ∃ left' out',
      http1.decoder.Decoder.content self segment out left = ok (left', self, out') ∧
      left'.val = left.val - takes segment.length out.consumed.val left.val ∧
      (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
      (takes segment.length out.consumed.val left.val ≠ 0 →
        out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  have hmax : segment.length ≤ Usize.max := segment.property
  have hlen : (Slice.len segment).val = segment.length := Slice.len_val segment
  have hhave : (core.num.Usize.wrapping_sub (Slice.len segment) out.consumed).val =
      segment.length - out.consumed.val := by
    rw [wsub_val _ _ (by rw [hlen]; exact hc), hlen]
  rw [Http1DecoderBody.content_eq]
  simp only [lift, bind_ok]
  -- what is left once `count` octets are taken
  have tail : ∀ count : Usize, count.val = takes segment.length out.consumed.val left.val →
      ∃ left' out', (if count = 0#usize then ok (left, self, out) else
        ok (core.num.U64.wrapping_sub left (UScalar.cast .U64 count), self,
          { out with
            consumed := core.num.Usize.wrapping_add out.consumed count,
            event := some (http1.decoder.Event.Content
              { start := out.consumed,
                «end» := core.num.Usize.wrapping_add out.consumed count }) })) =
          ok (left', self, out') ∧
        left'.val = left.val - takes segment.length out.consumed.val left.val ∧
        (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
        (takes segment.length out.consumed.val left.val ≠ 0 →
          out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
          out' = { out with
            consumed := out'.consumed,
            event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
    intro count hcv
    have ht : takes segment.length out.consumed.val left.val ≤
        segment.length - out.consumed.val := Nat.min_le_left _ _
    have ht' : takes segment.length out.consumed.val left.val ≤ left.val :=
      Nat.min_le_right _ _
    by_cases hz : count = 0#usize
    · have h0 : takes segment.length out.consumed.val left.val = 0 := by
        rw [← hcv, hz]; simp
      rw [ite_eq_left hz]
      exact ⟨left, out, rfl, by omega, fun _ => rfl, fun h => absurd h0 h⟩
    · have h0 : takes segment.length out.consumed.val left.val ≠ 0 := by
        intro h
        apply hz
        apply UScalar.eq_of_val_eq
        rw [hcv, h]
        simp
      rw [ite_eq_right hz]
      refine ⟨_, _, rfl, ?_, fun h => absurd h h0, fun _ => ⟨?_, rfl⟩⟩
      · rw [u64_wsub_val _ _ (by rw [usize_u64_val]; omega), usize_u64_val]
        omega
      · show (core.num.Usize.wrapping_add out.consumed count).val = _
        rw [wadd_val _ _ (by omega)]
        omega
  by_cases hlt : (UScalar.cast .U64 (core.num.Usize.wrapping_sub (Slice.len segment)
      out.consumed) : U64) < left
  · rw [ite_eq_left hlt]
    simp only [bind_ok]
    apply tail
    have hv : (UScalar.cast .U64 (core.num.Usize.wrapping_sub (Slice.len segment)
        out.consumed) : U64).val < left.val := hlt
    rw [usize_u64_val, hhave] at hv
    rw [hhave]
    unfold takes
    omega
  · rw [ite_eq_right hlt]
    simp only [bind_ok]
    apply tail
    have hv : ¬ (UScalar.cast .U64 (core.num.Usize.wrapping_sub (Slice.len segment)
        out.consumed) : U64).val < left.val := hlt
    rw [usize_u64_val, hhave] at hv
    rw [u64_usize_val _ (by omega)]
    unfold takes
    omega

/-! ## The CRLF after chunk data -/

/-- The result of `stop` with a broken chunked body (`badChunked`). -/
def brokenChunked {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) :
    Bool × Decoder HEAD LINES × Step :=
  (false, { self with state := .Stopped .Close },
    { out with event := some (.BrokenBody .BadChunked), stop := some .Close })

theorem cast_bne (a b : U8) :
    (UScalar.cast .U16 a != (UScalar.cast .U16 b : U16)) = !decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have h' : UScalar.cast .U16 a ≠ (UScalar.cast .U16 b : U16) :=
      fun e => h ((cast16_eq_iff a b).mp e)
    simp [h, h']

/-- `chunk_end` with no octet left: the step needs the next segment. -/
theorem chunk_end_past {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (after_cr : Bool) (h : segment.length ≤ out.consumed.val) :
    http1.decoder.Decoder.chunk_end self segment out after_cr = ok (false, self, out) := by
  rw [Http1DecoderBody.chunk_end_eq]
  rw [at_ge segment out.consumed h]
  simp only [bind_ok]
  exact ite_eq_left trivial

/-- `chunk_end` before the CR that ends chunk data (RFC 9112 7.1): a CR is
taken, any other octet makes the body `badChunked`, as `chunksGo` reads the
octets after a chunk's data. -/
theorem chunk_end_cr {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hin : out.consumed.val < segment.length) :
    http1.decoder.Decoder.chunk_end self segment out false =
      if specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bCR then
        ok (true, { self with state := .ChunkEnd true },
          { out with consumed := core.num.Usize.wrapping_add out.consumed 1#usize })
      else ok (brokenChunked self out) := by
  rw [Http1DecoderBody.chunk_end_eq]
  rw [at_lt segment out.consumed hin]
  simp only [bind_ok]
  rw [ite_eq_right (cast16_ne_256 _)]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, cast_bne]
  by_cases hx : segment.val[out.consumed.val]'hin = 13#u8
  · have hs : specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bCR := by
      rw [hx]; rfl
    rw [ite_eq_left hs]
    simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · have hs : ¬ specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bCR := by
      intro e
      apply hx
      exact (Http1ChunkLine.specByte_eq_iff _ 13#u8).mpr e
    rw [ite_eq_right hs]
    simp only [hx, decide_false, Bool.not_false, ↓reduceIte, stop_spec, bind_ok]
    rfl

/-- `chunk_end` after that CR: an LF is taken and the next chunk-size line
starts; any other octet makes the body `badChunked` (RFC 9112 7.1). -/
theorem chunk_end_lf {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hin : out.consumed.val < segment.length) :
    ∃ cl, http1.chunk_line.ChunkLine.new self.budget false = ok cl ∧
      http1.decoder.Decoder.chunk_end self segment out true =
        if specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bLF then
          ok (true, { self with state := .ChunkSize, line := cl },
            { out with consumed := core.num.Usize.wrapping_add out.consumed 1#usize })
        else ok (brokenChunked self out) := by
  obtain ⟨cl, hn, hcl⟩ := chunk_line_spec self
  refine ⟨cl, hn, ?_⟩
  rw [Http1DecoderBody.chunk_end_eq]
  rw [at_lt segment out.consumed hin]
  simp only [bind_ok]
  rw [ite_eq_right (cast16_ne_256 _)]
  simp only [↓reduceIte, lift, bind_ok, cast_bne]
  by_cases hx : segment.val[out.consumed.val]'hin = 10#u8
  · have hs : specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bLF := by
      rw [hx]; rfl
    rw [ite_eq_left hs]
    simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcl, bind_ok]
  · have hs : ¬ specByte (segment.val[out.consumed.val]'hin) = Http1Spec.bLF := by
      intro e
      apply hx
      exact (Http1ChunkLine.specByte_eq_iff _ 10#u8).mpr e
    rw [ite_eq_right hs]
    simp only [hx, decide_false, Bool.not_false, ↓reduceIte, stop_spec, bind_ok]
    rfl

/-- The octet taken advances the position by one. -/
theorem consumed_succ (segment : Slice U8) (out : Step)
    (hin : out.consumed.val < segment.length) :
    (core.num.Usize.wrapping_add out.consumed 1#usize).val = out.consumed.val + 1 := by
  have hmax : segment.length ≤ Usize.max := segment.property
  rw [wadd_val _ _ (by simp; omega)]
  simp


end Http1BridgeDecoder
