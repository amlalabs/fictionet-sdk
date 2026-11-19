import FictionetProtoHttp1
import Http1BridgeClass
import Http1ChunkLine
import Http1Reference.Bounds

/-! # Bridge: `decoder.rs`, the decoder's own moves

`protocols/http1/src/http1/decoder.rs` steps one side of a connection over
the octets of the stream, a segment at a time. This file proves, for the
decoder's own functions, that the translated function returns `ok` and what
it returns, in the terms the reference decoder (`Http1Spec.Ref.refDec`) uses:

- `max_start_spec`, `fits_spec`: the sizes the decoder checks when it is
  made, as natural numbers. `fits_request_wait` and `fits_response_wait`
  join them to the reference: a buffer that fits holds every unfinished head
  the reference waits on (`requestOpen_head_bound`,
  `responseOpen_head_bound`).
- `content_spec`: content of a known extent is the next
  `min (octets left in the segment) left` octets of the segment, as one
  event, as `requestBody` and `responseBody` take `ah.take n`.
- `chunk_end_cr`, `chunk_end_lf`: the CRLF after chunk data, octet by octet, as
  `chunksGo` reads it: a CR, then an LF; any other octet is `badChunked`.
- the moves `begin`, `request`, `response`, `stop`, `give_up`, `finish`,
  `chunk_line` and `enter`, and the arms of `advance` that read content or
  end a body.

The head, the trailer section and the chunk-size line are read through
`lines.rs`, `head.rs`, `field.rs` and `chunk_line.rs`; their arms of
`advance` are joined to the reference in a later file over those files'
theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte)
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

/-- What `fits` checks, as natural numbers: a head buffer of `head` octets
holds the longest head a server reads to its end (an ignored empty line, a
start-line at its limits with its CRLF, one octet past it, the field
section and two octets past its limit) and a trailer section with two octets
past its limit; offsets into it fit a `u32`; and a table of `lines` rows
holds every line of either section, a line being at least three octets. -/
def Fits (l : Limits) (head lines : Nat) : Prop :=
  l.max_method.val + l.max_target.val + l.max_header.val + 19 ≤ head ∧
  l.max_trailer.val + 2 ≤ head ∧ head ≤ 4294967295 ∧
  l.max_header.val < 3 * lines ∧ l.max_trailer.val < 3 * lines ∧ 3 * lines ≤ Usize.max

instance (l : Limits) (head lines : Nat) : Decidable (Fits l head lines) := by
  unfold Fits; infer_instance

theorem u32_max_usize : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
  have h : (core.num.U32.MAX : U32).val = 4294967295 := by
    simp [core.num.U32.MAX, U32.rMax]
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all), h]

/-- `fits` is `Fits`. -/
theorem fits_spec (l : Limits) (head lines : Usize) :
    http1.decoder.fits l head lines = ok (decide (Fits l head.val lines.val)) := by
  have hhead : head.val ≤ Usize.max := by scalar_tac
  have hnine : (9#usize : Usize).val = 9 := by simp
  have htwo : (2#usize : Usize).val = 2 := by simp
  have hthree : (3#usize : Usize).val = 3 := by simp
  have hu := u32_max_usize
  obtain ⟨r, hr, hsome, hnone⟩ := max_start_spec l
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
            have e2 : (trailer ≤ head) ↔ trailer.val ≤ head.val := Iff.rfl
            have e3 : (head ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize)) ↔
                head.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize).val := Iff.rfl
            have e4 : (l.max_header < rows) ↔ l.max_header.val < rows.val := Iff.rfl
            have e5 : (l.max_trailer < rows) ↔ l.max_trailer.val < rows.val := Iff.rfl
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e2, e3, e4,
              e5, Fits]
            omega

/-- A server decoder that fits holds, in its head buffer, every unfinished
request head the reference waits on: one the reference has not stopped at
for any prefix (`requestOpen_head_bound`). -/
theorem fits_request_wait (l : Limits) (head lines : Nat) (h : Fits l head lines)
    (cfg : Http1Spec.Interface.DecoderConfig)
    (hm : cfg.limits.maxMethod = l.max_method.val) (ht : cfg.limits.maxTarget = l.max_target.val)
    (hh : cfg.limits.maxHeader = l.max_header.val)
    (hs : Http1Spec.Ref.StrictServer cfg.choices) (p : Http1Spec.Bytes)
    (hw : ∀ q, q <+: p → (Http1Spec.Ref.requestOpen cfg q).stop = none)
    (hu : ∀ start fls rest, Http1Spec.Ref.headOf cfg.choices true p ≠ .complete start fls rest) :
    p.length ≤ head := by
  have := Http1Spec.Ref.requestOpen_head_bound cfg hs p hw hu
  obtain ⟨h1, _⟩ := h
  omega

/-- A client decoder that fits holds every unfinished response head the
reference waits on (`responseOpen_head_bound`). -/
theorem fits_response_wait (l : Limits) (head lines : Nat) (h : Fits l head lines)
    (cfg : Http1Spec.Interface.DecoderConfig) (hh : cfg.limits.maxHeader = l.max_header.val)
    (method p : Http1Spec.Bytes)
    (hw : (Http1Spec.Ref.responseOpen cfg method p).stop = none)
    (hu : ∀ start fls rest, Http1Spec.Ref.headOf cfg.choices false p ≠ .complete start fls rest) :
    p.length ≤ head := by
  have := Http1Spec.Ref.responseOpen_head_bound cfg method p hw hu
  obtain ⟨h1, _⟩ := h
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

#print axioms max_start_spec
#print axioms fits_spec
#print axioms fits_request_wait
#print axioms fits_response_wait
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

end Http1BridgeDecoder
