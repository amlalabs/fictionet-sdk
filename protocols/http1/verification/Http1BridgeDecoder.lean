import FictionetProtoHttp1
import Http1BridgeClass
import Http1ChunkLine

/-! # Bridge: `decoder.rs`, the decoder's own moves

`protocols/http1/src/http1/decoder.rs` steps one side of a connection over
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
        { out with event := some event, stop := some after }) := rfl

theorem give_up_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) :
    http1.decoder.Decoder.give_up self out =
      ok ({ self with state := .Stopped .Close }, { out with stop := some .Close }) := rfl

/-- `finish`: the end of a body with no trailer section. -/
theorem finish_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) :
    http1.decoder.Decoder.finish self out =
      ok ({ self with fields := 0#usize, state := .Stopped self.after },
        { out with event := some .EndBody, stop := some self.after }) := rfl

/-- `chunk_line`: a fresh chunk-size line reader, against the content still
taken. -/
theorem chunk_line_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) :
    ∃ cl, http1.chunk_line.ChunkLine.new self.budget false = ok cl ∧
      http1.decoder.Decoder.chunk_line self =
        ok { self with state := .ChunkSize, line := cl } := by
  unfold http1.decoder.Decoder.chunk_line http1.chunk_line.ChunkLine.new
    http1.numeral.Numeral.new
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
  unfold http1.decoder.Decoder.begin http1.lines.Scanner.new
  simp only [bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem request_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) :
    http1.decoder.Decoder.impl.request self = http1.decoder.Decoder.begin self := rfl

theorem response_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (asked : http1.head.Asked) :
    http1.decoder.Decoder.impl.response self asked =
      http1.decoder.Decoder.begin { self with asked } := rfl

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
  unfold http1.decoder.Decoder.enter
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
      · exact absurd rfl hn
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
  unfold http1.decoder.Decoder.content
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
  unfold http1.decoder.Decoder.chunk_end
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
  unfold http1.decoder.Decoder.chunk_end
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
  unfold http1.decoder.Decoder.chunk_end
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

/-! ## The arms of `advance` that read content or end a body -/

/-- In a body of a known length: the content the segment holds, then
`Finish` once none is left. -/
theorem advance_length {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (left : U64) (hs : self.state = .Length left)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ left' out', http1.decoder.Decoder.advance self segment out =
        ok (false, { self with state := if left'.val = 0 then .Finish else .Length left' },
          out') ∧
      left'.val = left.val - takes segment.length out.consumed.val left.val ∧
      (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
      (takes segment.length out.consumed.val left.val ≠ 0 →
        out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, h1, h2, h3⟩ := content_spec self segment out left hc
  refine ⟨left', out', ?_, h1, h2, h3⟩
  unfold http1.decoder.Decoder.advance
  rw [hs]
  dsimp only
  rw [hcall]
  simp only [bind_ok]
  by_cases hz : left' = 0#u64
  · have hv : left'.val = 0 := by rw [hz]; simp
    rw [ite_eq_left hv]
    simp [hz]
  · have hv : left'.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; simp))
    rw [ite_eq_right hv]
    simp [hz]

/-- In chunk data: the content the segment holds, then the CRLF after the
chunk once none is left. -/
theorem advance_chunk_data {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (segment : Slice U8) (out : Step) (left : U64) (hs : self.state = .ChunkData left)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ left' out', http1.decoder.Decoder.advance self segment out =
        ok (false, { self with
          state := if left'.val = 0 then .ChunkEnd false else .ChunkData left' }, out') ∧
      left'.val = left.val - takes segment.length out.consumed.val left.val ∧
      (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
      (takes segment.length out.consumed.val left.val ≠ 0 →
        out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, h1, h2, h3⟩ := content_spec self segment out left hc
  refine ⟨left', out', ?_, h1, h2, h3⟩
  unfold http1.decoder.Decoder.advance
  rw [hs]
  dsimp only
  rw [hcall]
  simp only [bind_ok]
  by_cases hz : left' = 0#u64
  · have hv : left'.val = 0 := by rw [hz]; simp
    rw [ite_eq_left hv]
    simp [hz]
  · have hv : left'.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; simp))
    rw [ite_eq_right hv]
    simp [hz]

/-- In a body that runs to the close: everything the segment holds past
what is taken, as one event (`untilClose`: `contentEvents ah`). -/
theorem advance_until_close {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (segment : Slice U8) (out : Step) (hs : self.state = .UntilClose)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ out', http1.decoder.Decoder.advance self segment out = ok (false, self, out') ∧
      (segment.length = out.consumed.val → out' = out) ∧
      (out.consumed.val < segment.length →
        out'.consumed.val = segment.length ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, _, h2, h3⟩ := content_spec self segment out core.num.U64.MAX hc
  have hmax : segment.length ≤ Usize.max := segment.property
  have hU : (core.num.U64.MAX : U64).val = U64.max := by
    simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hu : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with e | e
    · rw [e]; simp [U32.max_eq, U64.max_eq]
    · rw [e]
  have htk : takes segment.length out.consumed.val (core.num.U64.MAX : U64).val =
      segment.length - out.consumed.val := by
    unfold takes; rw [hU]; omega
  refine ⟨out', ?_, fun h => h2 (by rw [htk]; omega), fun h => ?_⟩
  · unfold http1.decoder.Decoder.advance
    rw [hs]
    dsimp only
    rw [hcall]
    simp only [bind_ok]
    rfl
  · obtain ⟨h4, h5⟩ := h3 (by rw [htk]; omega)
    exact ⟨by rw [h4, htk]; omega, h5⟩

/-- At the end of a body: `EndBody`, and the message stops with what follows
it. -/
theorem advance_finish {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hs : self.state = .Finish) :
    http1.decoder.Decoder.advance self segment out =
      ok (false, { self with fields := 0#usize, state := .Stopped self.after },
        { out with event := some .EndBody, stop := some self.after }) := by
  unfold http1.decoder.Decoder.advance
  rw [hs]
  simp [finish_spec]

/-- Once the message is over: nothing more is read, and the step says what
follows it. -/
theorem advance_stopped {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (after : http1.head.After) (hs : self.state = .Stopped after) :
    http1.decoder.Decoder.advance self segment out =
      ok (false, self, { out with stop := some after }) := by
  unfold http1.decoder.Decoder.advance
  rw [hs]

/-- In the CRLF after chunk data: `chunk_end`. -/
theorem advance_chunk_end {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (after_cr : Bool) (hs : self.state = .ChunkEnd after_cr) :
    http1.decoder.Decoder.advance self segment out =
      http1.decoder.Decoder.chunk_end self segment out after_cr := by
  unfold http1.decoder.Decoder.advance
  rw [hs]

/-! ## The chunk-size line

`chunk_size` gives the octets of the segment to the chunk-size line reader
of `chunk_line.rs` (a run, then one octet), and once the reader is full it
reads what the reader gives. The reader is `Http1ChunkLine`'s, whose
abstract states (`Http1ChunkLineFacts.afeed`) read the spec's first chunk
size line (`Http1ChunkLineFacts.afeed_outcome`). -/

abbrev CL := http1.chunk_line.ChunkLine

/-- The middle of `chunk_size`, as the translation has it: one more octet
for a reader that is not full. -/
def sizeMid (rest : Slice U8) (cl : CL) (taken : Usize) (b1 : Bool) : Result (CL × Usize) :=
  if b1
  then ok (cl, taken)
  else
    do
    let byte ← http1.class.at rest taken
    if byte < 256#u16
    then
      let i ← lift (UScalar.cast .U8 byte)
      let cl2 ←
        http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte
          cl i
      let taken2 ← lift (core.num.Usize.wrapping_add taken 1#usize)
      ok (cl2, taken2)
    else ok (cl, taken)

/-- A chunk-size line with an exact size, as the translation reads it: zero
starts the trailer section, any other size the chunk's data. -/
def sizeExact {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (i : Usize)
    (cl2 : CL) (size : U64) : Result (Bool × Decoder HEAD LINES × Step) :=
  match size with
  | 0#uscalar =>
    do
    let s ← http1.lines.Scanner.new false
    ok (true,
      {
        self
          with
          state := http1.decoder.State.Trailers,
          scanner := s,
          buffered := false,
          filled := 0#usize,
          fields := 0#usize,
          check := http1.decoder.TrailerCheck.NEW,
          line := cl2
      }, { out with consumed := i })
  | _ =>
    do
    let i1 ← lift (core.num.U64.wrapping_sub self.budget size)
    ok (true,
      {
        self
          with
          state := (http1.decoder.State.ChunkData size),
          budget := i1,
          line := cl2
      }, { out with consumed := i })

/-- A chunk larger than the content still taken, as the translation reads
it: a server refuses it, a client gives up. -/
def sizeTooLarge {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (i : Usize)
    (cl2 : CL) : Result (Bool × Decoder HEAD LINES × Step) :=
  if self.server
  then
    do
    let (self1, out1) ←
      http1.decoder.Decoder.stop { self with line := cl2 }
        { out with consumed := i } (http1.decoder.Event.BrokenBody
        http1.head.RequestError.ContentTooLarge)
        http1.head.After.Close
    ok (false, self1, out1)
  else
    do
    let (self1, out1) ←
      http1.decoder.Decoder.give_up { self with line := cl2 }
        { out with consumed := i }
    ok (false, self1, out1)

/-- The end of `chunk_size`, as the translation has it, with its two
repeated parts named: what the reader gives once it is full. -/
def sizeTail {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl1 : CL)
    (taken1 : Usize) : Result (Bool × Decoder HEAD LINES × Step) := do
  let i ← lift (core.num.Usize.wrapping_add out.consumed taken1)
  let b2 ←
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl1
  if b2
  then
    let (o, cl2) ←
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next
        cl1
    match o with
    | none =>
      let (self1, out1) ←
        http1.decoder.Decoder.stop { self with line := cl2 }
          { out with consumed := i } (http1.decoder.Event.BrokenBody
          http1.head.RequestError.BadChunked) http1.head.After.Close
      ok (false, self1, out1)
    | some r =>
      match r with
      | core.result.Result.Ok f =>
        match f with
        | fictionet_codec.parse.Fed.More _ => sizeTooLarge self out i cl2
        | fictionet_codec.parse.Fed.Last cs =>
          match cs with
          | http1.chunk_line.ChunkSize.Exact size => sizeExact self out i cl2 size
          | http1.chunk_line.ChunkSize.TooLarge => sizeTooLarge self out i cl2
      | core.result.Result.Err _ =>
        let (self1, out1) ←
          http1.decoder.Decoder.stop { self with line := cl2 }
            { out with consumed := i } (http1.decoder.Event.BrokenBody
            http1.head.RequestError.BadChunked) http1.head.After.Close
        ok (false, self1, out1)
  else ok (true, { self with line := cl1 }, { out with consumed := i })

theorem sizeExact_zero {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (S : http1.lines.Scanner) (hS : http1.lines.Scanner.new false = ok S) :
    sizeExact self out i cl2 0#u64 = ok (true, { self with
      state := .Trailers, scanner := S, buffered := false, filled := 0#usize,
      fields := 0#usize, check := http1.decoder.TrailerCheck.NEW, line := cl2 },
      { out with consumed := i }) := by
  unfold sizeExact
  simp only [hS, bind_ok]
  rfl

theorem sizeExact_ne {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (size : U64) (h : size ≠ 0#u64) :
    sizeExact self out i cl2 size = ok (true, { self with
      state := .ChunkData size, budget := core.num.U64.wrapping_sub self.budget size,
      line := cl2 }, { out with consumed := i }) := by
  unfold sizeExact
  split
  · contradiction
  · simp only [lift, bind_ok]

theorem sizeTooLarge_server {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (h : self.server = true) :
    sizeTooLarge self out i cl2 = ok (false, { self with line := cl2, state := .Stopped .Close },
      { out with consumed := i, event := some (.BrokenBody .ContentTooLarge),
                 stop := some .Close }) := by
  unfold sizeTooLarge
  rw [ite_eq_left h]
  simp only [stop_spec, bind_ok]
  rfl

theorem sizeTooLarge_client {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (h : ¬ self.server = true) :
    sizeTooLarge self out i cl2 = ok (false, { self with line := cl2, state := .Stopped .Close },
      { out with consumed := i, stop := some .Close }) := by
  unfold sizeTooLarge
  rw [ite_eq_right h]
  simp only [give_up_spec, bind_ok]
  rfl

/-- `chunk_size` is its three parts. -/
theorem chunk_size_eq {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) :
    http1.decoder.Decoder.chunk_size self segment out = (do
      let rest ← http1.class.tail segment out.consumed
      let b ← core.slice.Slice.is_empty rest
      if b
      then ok (false, self, out)
      else
        let (taken, cl) ←
          http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run
            self.line rest
        let b1 ←
          http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl
        let (cl1, taken1) ← sizeMid rest cl taken b1
        sizeTail self out cl1 taken1) := rfl

/-- `sizeMid`: a reader that is not full takes the next octet, when there is
one. What it takes is fed to the reader. -/
theorem sizeMid_spec (rest : Slice U8) (cl : CL) (taken : Usize) {ch : Http1Spec.Choices}
    {most : U64} {a : Http1ChunkLine.F.St} (hrel : Http1ChunkLine.Rel ch most cl a)
    (ht : taken.val ≤ rest.length) :
    ∃ cl1 taken1, sizeMid rest cl taken cl.given = ok (cl1, taken1) ∧
      taken.val ≤ taken1.val ∧ taken1.val ≤ rest.length ∧
      Http1ChunkLine.chunkLineParser.feed cl
          ((rest.val.drop taken.val).take (taken1.val - taken.val)) = (cl1, []) ∧
      (cl.given = false → taken.val < rest.length → taken1.val = taken.val + 1) := by
  have hmax : rest.length ≤ Usize.max := rest.property
  unfold sizeMid
  cases hg : cl.given with
  | true =>
    refine ⟨cl, taken, by simp, le_refl _, ht, ?_, fun h => by cases h⟩
    simp [Parser.feed, CodecInputProofs.feed]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hin : taken.val < rest.length
    · rw [at_lt rest taken hin]
      simp only [bind_ok]
      rw [ite_eq_left (Http1Bridge.cast16_lt _)]
      simp only [lift, bind_ok, Http1Bridge.cast8_cast16]
      obtain ⟨cl2, hb, -⟩ := Http1ChunkLine.byte_spec hrel (rest.val[taken.val]'hin)
      rw [hb]
      simp only [bind_ok]
      have hv : (core.num.Usize.wrapping_add taken 1#usize).val = taken.val + 1 := by
        rw [wadd_val _ _ (by simp; omega)]
        simp
      refine ⟨cl2, _, rfl, by omega, by omega, ?_, fun _ _ => hv⟩
      rw [hv, Nat.add_sub_cancel_left]
      have hd : (rest.val.drop taken.val).take 1 = [rest.val[taken.val]'hin] := by
        rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hin]
        rfl
      rw [hd]
      have hfull : Http1ChunkLine.chunkLineParser.full cl = false := by
        rw [Http1ChunkLine.parser_full]; exact hg
      have hbyte : Http1ChunkLine.chunkLineParser.byte cl (rest.val[taken.val]'hin) = cl2 :=
        byteMeaning_of_eq _ _ _ _ hb
      simp [Parser.feed, CodecInputProofs.feed, hfull, hbyte]
    · rw [at_ge rest taken (by simp only [Slice.length] at hin ⊢; omega)]
      simp only [bind_ok]
      rw [ite_eq_right (by scalar_tac)]
      refine ⟨cl, taken, rfl, le_refl _, ht, ?_, fun _ h => absurd h hin⟩
      simp [Parser.feed, CodecInputProofs.feed]

/-- What `sizeTail` does, by the reader's abstract state: a reader still
running needs more octets and the step goes on; a size of zero starts the
trailer section; a size within the content still taken starts the chunk's
data and takes the size from the budget; a larger one is refused (a server
answers `ContentTooLarge`, RFC 9110 15.5.14; a client gives up and closes,
RFC 9112 9.5); a line that cannot be a chunk-size line is `badChunked`. -/
def SizeStep {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl : CL)
    (i : Usize) : Http1ChunkLine.F.St → Bool × Decoder HEAD LINES × Step → Prop
  | .running _ _ _, r => r = (true, { self with line := cl }, { out with consumed := i })
  | .done v, r =>
    (v = 0 → ∃ s, http1.lines.Scanner.new false = ok s ∧
      r = (true, { self with
        state := .Trailers, scanner := s, buffered := false, filled := 0#usize,
        fields := 0#usize, check := http1.decoder.TrailerCheck.NEW,
        line := { cl with out := none } }, { out with consumed := i })) ∧
    (0 < v → v ≤ self.budget.val → ∃ size : U64, size.val = v ∧
      r = (true, { self with
        state := .ChunkData size, budget := core.num.U64.wrapping_sub self.budget size,
        line := { cl with out := none } }, { out with consumed := i })) ∧
    (self.budget.val < v →
      (self.server = true → r = (false, { self with
        line := { cl with out := none }, state := .Stopped .Close },
        { out with
          consumed := i, event := some (.BrokenBody .ContentTooLarge),
          stop := some .Close })) ∧
      (self.server = false → r = (false, { self with
        line := { cl with out := none }, state := .Stopped .Close },
        { out with consumed := i, stop := some .Close })))
  | .failed, r => r = (false, { self with
      line := { cl with out := none }, state := .Stopped .Close },
      { out with consumed := i, event := some (.BrokenBody .BadChunked), stop := some .Close })

theorem sizeTail_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl : CL)
    (taken : Usize) (ch : Http1Spec.Choices) (a : Http1ChunkLine.F.St)
    (hrel : Http1ChunkLine.Rel ch self.budget cl a) :
    ∃ r, sizeTail self out cl taken = ok r ∧
      SizeStep self out cl (core.num.Usize.wrapping_add out.consumed taken) a r := by
  unfold sizeTail
  simp only [lift, bind_ok, Http1ChunkLine.full_eq]
  match a, hrel with
  | .running g cr v, hrel =>
    rw [hrel.2.2.1]
    exact ⟨_, rfl, rfl⟩
  | .failed, hrel =>
    obtain ⟨hg, ho⟩ := hrel
    rw [hg]
    simp only [↓reduceIte, Http1ChunkLine.next_eq, bind_ok, ho]
    refine ⟨(false, { self with line := { cl with out := none }, state := .Stopped .Close },
      { out with
        consumed := core.num.Usize.wrapping_add out.consumed taken,
        event := some (.BrokenBody .BadChunked), stop := some .Close }), ?_, rfl⟩
    simp only [stop_spec, bind_ok]
    rfl
  | .done v, hrel =>
    obtain ⟨hg, ho⟩ := hrel
    rw [hg]
    simp only [↓reduceIte, Http1ChunkLine.next_eq, bind_ok, ho]
    by_cases hle : v ≤ self.budget.val
    · have hs : Http1ChunkLine.sizeOf self.budget v = .Exact ⟨BitVec.ofNat 64 v⟩ := by
        simp [Http1ChunkLine.sizeOf, hle]
      have hval : (⟨BitVec.ofNat 64 v⟩ : U64).val = v := by
        show (BitVec.ofNat 64 v).toNat = v
        rw [BitVec.toNat_ofNat]
        have := self.budget.hmax
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at this ⊢; omega)
      rw [hs]
      generalize hsz : (⟨BitVec.ofNat 64 v⟩ : U64) = size at hval ⊢
      obtain ⟨S, hS⟩ : ∃ S, http1.lines.Scanner.new false = ok S := ⟨_, rfl⟩
      by_cases h0 : v = 0
      · have hz : size = 0#u64 := UScalar.eq_of_val_eq (by rw [hval, h0]; rfl)
        subst hz
        refine ⟨_, sizeExact_zero self out _ _ S hS, ?_⟩
        simp only [SizeStep]
        exact ⟨fun _ => ⟨S, hS, rfl⟩, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · have hne : size ≠ 0#u64 := by
          intro e
          apply h0
          have h1 := congrArg UScalar.val e
          have h2 : (0#u64 : U64).val = 0 := by simp
          omega
        refine ⟨_, sizeExact_ne self out _ _ size hne, ?_⟩
        simp only [SizeStep]
        exact ⟨fun h => absurd h h0, fun _ _ => ⟨size, hval, rfl⟩,
          fun h => absurd h (by omega)⟩
    · have hs : Http1ChunkLine.sizeOf self.budget v = .TooLarge := by
        simp [Http1ChunkLine.sizeOf, hle]
      rw [hs]
      by_cases hsv : self.server = true
      · refine ⟨_, sizeTooLarge_server self out _ _ hsv, ?_⟩
        unfold SizeStep
        refine ⟨fun h => absurd h (by omega), fun _ h => absurd h hle,
          fun _ => ⟨fun _ => rfl, fun h => ?_⟩⟩
        rw [hsv] at h
        cases h
      · refine ⟨_, sizeTooLarge_client self out _ _ hsv, ?_⟩
        unfold SizeStep
        exact ⟨fun h => absurd h (by omega), fun _ h => absurd h hle,
          fun _ => ⟨fun h => absurd h hsv, fun _ => rfl⟩⟩

/-- `chunk_size`: with octets left in the segment, the reader takes `k ≥ 1`
of them, and its abstract state is `afeed` of the spec octets taken; what
the step gives is `SizeStep` for that state. With none left, the step needs
the next segment. -/
theorem chunk_size_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (ch : Http1Spec.Choices) (g : Http1ChunkLine.F.Spot) (cr : Bool) (v : Nat)
    (hrel : Http1ChunkLine.Rel ch self.budget self.line (.running g cr v)) :
    (segment.length = out.consumed.val →
      http1.decoder.Decoder.chunk_size self segment out = ok (false, self, out)) ∧
    (out.consumed.val < segment.length → ∃ k a cl i r,
      http1.decoder.Decoder.chunk_size self segment out = ok r ∧
      0 < k ∧ k ≤ segment.length - out.consumed.val ∧ i.val = out.consumed.val + k ∧
      Http1ChunkLineFacts.afeed ch (.running g cr v)
          (Http1ChunkLine.specBytes ((segment.val.drop out.consumed.val).take k)) = (a, []) ∧
      Http1ChunkLine.Rel ch self.budget cl a ∧ SizeStep self out cl i a r) := by
  obtain ⟨rest, htail, hrv⟩ := Http1Bridge.tail_spec segment out.consumed
  have hlen : rest.length = segment.length - out.consumed.val := by
    simp only [Slice.length, hrv, List.length_drop]
  have hmax : segment.length ≤ Usize.max := segment.property
  rw [chunk_size_eq, htail]
  simp only [bind_ok, core.slice.Slice.is_empty]
  refine ⟨fun he => ?_, fun hin => ?_⟩
  · have h0 : rest.length = 0 := by omega
    simp only [h0, decide_true, ↓reduceIte]
  · have h0 : ¬ rest.length = 0 := by omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hf : Http1ChunkLine.chunkLineParser.full self.line = false := by
      rw [Http1ChunkLine.parser_full]; exact hrel.2.2.1
    obtain ⟨n, t1, hrun, hnl, hfeed⟩ := Http1ChunkLine.run_eq_feed hrel hf rest
    rw [hrun]
    simp only [bind_ok, Http1ChunkLine.full_eq]
    have hR1 := (Http1ChunkLine.feed_rel (rest.val.take n.val) self.line _ hrel).1
    rw [hfeed] at hR1
    obtain ⟨cl1, taken1, hmid, hle1, hle2, hfeed2, hstep⟩ := sizeMid_spec rest t1 n hR1 hnl
    -- the reader took the run's octets, then `sizeMid`'s
    have htake : rest.val.take taken1.val =
        rest.val.take n.val ++ (rest.val.drop n.val).take (taken1.val - n.val) := by
      have e := List.take_add (l := rest.val) (i := n.val) (j := taken1.val - n.val)
      rwa [Nat.add_sub_of_le hle1] at e
    have hfeed3 : Http1ChunkLine.chunkLineParser.feed self.line (rest.val.take taken1.val) =
        (cl1, []) := by
      rw [htake]
      unfold Parser.feed
      rw [CodecInputProofs.feed_cut]
      have hf1 : CodecInputProofs.feed Http1ChunkLine.chunkLineParser.full
          Http1ChunkLine.chunkLineParser.byte self.line (rest.val.take n.val) = (t1, []) := hfeed
      rw [hf1]
      simp only [↓reduceIte]
      exact hfeed2
    obtain ⟨hR, hS⟩ := Http1ChunkLine.feed_rel (rest.val.take taken1.val) self.line _ hrel
    rw [hfeed3] at hR hS
    have hS' : (Http1ChunkLineFacts.afeed ch (.running g cr v)
        (Http1ChunkLine.specBytes (rest.val.take taken1.val))).2 = [] := by
      rw [← hS]; rfl
    -- at least one octet is taken
    have hk : 0 < taken1.val := by
      by_contra hz
      have hz' : taken1.val = 0 := by omega
      have hn0 : n.val = 0 := by omega
      cases hg1 : t1.given
      · have := hstep hg1 (by omega)
        omega
      · have ht1 : self.line = t1 := by
          rw [hn0] at hfeed
          simp only [List.take_zero, Parser.feed, CodecInputProofs.feed, Prod.mk.injEq,
            and_true] at hfeed
          exact hfeed
        rw [← ht1, hrel.2.2.1] at hg1
        cases hg1
    obtain ⟨r, hst, hss⟩ := sizeTail_spec self out cl1 taken1 ch _ hR
    have heq : (do
        let (cl1, taken1) ← sizeMid rest t1 n t1.given
        sizeTail self out cl1 taken1) = ok r := by
      rw [hmid]
      simp only [bind_ok]
      exact hst
    refine ⟨taken1.val, _, cl1, _, r, heq, hk, by omega, ?_, ?_, hR, hss⟩
    · rw [wadd_val _ _ (by omega)]
    · rw [← hrv]
      exact Prod.ext rfl hS'

/-- In a chunk-size line: `chunk_size`. -/
theorem advance_chunk_size {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hs : self.state = .ChunkSize) :
    http1.decoder.Decoder.advance self segment out =
      http1.decoder.Decoder.chunk_size self segment out := by
  unfold http1.decoder.Decoder.advance
  rw [hs]

#print axioms max_start_spec
#print axioms fits_spec
#print axioms chunk_line_rel
#print axioms begin_spec
#print axioms enter_spec
#print axioms content_spec
#print axioms chunk_end_past
#print axioms chunk_end_cr
#print axioms chunk_end_lf
#print axioms consumed_succ
#print axioms advance_length
#print axioms advance_chunk_data
#print axioms advance_until_close
#print axioms advance_finish
#print axioms advance_stopped
#print axioms advance_chunk_end

#print axioms sizeExact_zero
#print axioms sizeExact_ne
#print axioms sizeTooLarge_server
#print axioms sizeTooLarge_client
#print axioms sizeMid_spec
#print axioms sizeTail_spec
#print axioms chunk_size_spec
#print axioms advance_chunk_size

end Http1BridgeDecoder
