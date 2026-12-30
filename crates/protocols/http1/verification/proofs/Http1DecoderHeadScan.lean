import Http1RfcHeadDecode
import Http1BridgeLinesScan

/-! # The lines scanner meets `ScanSpec`; the request head over any segments

`Http1BridgeLinesScan.scan_step` (the translated `Scanner::scan` resumed on
octets that extend what it looked at gives `ref` of `Http1BridgeLinesFacts`)
is what `ScanSpec` asks of the scanner (`scanSpec_tracks`). With the server's
head bounds `fn bounds` gives (`srvLB`), `run_request_head_segments` is
`run_request_head` with nothing taken on trust about the scanner. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- The rows the scanner keeps, as the model states them, are the lines the
reference finds. -/
theorem rowsOf_rel {L : Usize} (B : LB) (w : Bytes) (o : Out)
    (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (hf : foundOf B (o, s) = refRows B w) :
    RowsOf (ref B w) st (Array.to_slice rows) := by
  obtain ⟨-, -, -, -, -, -, -, hst, -, -, -, -, -, -, hstart, hcnt, hrows⟩ := hrel
  simp only [foundOf, refRows, Prod.mk.injEq] at hf
  obtain ⟨-, hs, hr⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hR
    rw [hst]
    cases h : (B.startLine && s.started) <;> rw [h] at hs
    · cases hR' : (ref B w).start <;> rw [hR'] at hs hR <;> simp_all
    · simp only [Bool.and_eq_true] at h; exact h.2
  · intro o' l hR
    rw [hR] at hs
    cases h : (B.startLine && s.started) <;> rw [h] at hs <;> simp at hs
    rw [← hs]; exact hstart
  · rw [hcnt, hr, List.length_map]
  · intro i hi
    have hi' : i < s.rows.length := by rw [hr, List.length_map]; exact hi
    obtain ⟨hix, hR⟩ := hrows i hi'
    refine ⟨by simpa [Array.to_slice] using hix, ?_⟩
    have : s.rows[i]'hi' = rowM ((ref B w).fields[i]'hi).1 ((ref B w).fields[i]'hi).2 := by
      simp [hr]
    rw [← this]
    simpa [Array.to_slice] using hR

/-- Where a scan that settled the octets `w` left the scanner: the model's
state it stands for, with the reference's lines and where the scanner stopped
(`Halt`). -/
def StopAt {L : Usize} (B : LB) (q w : Bytes) (f : http1.lines.Found) (st : http1.lines.Scanner)
    (rows : Std.Array http1.lines.Row L) : Prop :=
  ∃ s, Rel st rows s ∧ foundOf B (outOf f, s) = refRows B w ∧ q.length ≤ s.pos ∧
    s.pos ≤ w.length ∧ Halt B w (outOf f, s) ∧ (B.startLine = false → s.started = true) ∧
    (∀ m, (outOf f = .done m ∨ outOf f = .doneOver m) → s.pos = m)

theorem StopAt.within {L : Usize} {B : LB} {q : Bytes} {rest : Slice U8}
    {found : http1.lines.Found} {st : http1.lines.Scanner} {rows : Std.Array http1.lines.Row L}
    {taken : Usize} (stop : StopAt B q (sb rest) found st rows)
    (count : taken.val ≤ rest.val.length ∨ taken = st.at) : taken.val ≤ rest.val.length := by
  rcases count with small | rfl
  · exact small
  obtain ⟨s, rel, _, _, limit, _⟩ := stop
  rw [rel.1]
  simpa only [Http1Rfc.sb_length] using limit

/-- The translated scanner, tracked as the model's (`Tracks`), meets `ScanSpec`,
for a section with a start-line or without one. -/
def scanSpec_tracks {L : Usize} (startLine : Bool) (bd : http1.lines.Bounds)
    (hB : Shape (lbOf startLine bd)) (hL : (lbOf startLine bd).maxSection < 3 * L.val) :
    ScanSpec L (lbOf startLine bd) bd where
  Inv := fun q st rows => Tracks (lbOf startLine bd) q st rows
  Stop := StopAt (lbOf startLine bd)
  fresh := fun st rows hst => by
    obtain ⟨st', hst', ht⟩ := new_tracks rows startLine bd
    rw [show (lbOf startLine bd).startLine = startLine from rfl] at hst
    rw [hst] at hst'
    simp only [Result.ok.injEq] at hst'
    subst hst'
    exact ht
  scan := fun q st rows bytes ht hq => by
    obtain ⟨f, st', rows', s', hscan, hrel, hfound, hq1, hle, hat, hmore, hhalt, hsd⟩ :=
      scan_step bd startLine hB hL q st rows ht bytes hq
    have hout : outOf f = (ref (lbOf startLine bd) (sb bytes)).out := by
      have := congrArg Prod.fst hfound
      simpa [foundOf, refRows] using this
    refine ⟨f, st', rows', hscan, fun hm => ?_, fun hm => ⟨hout, ?_, hat, ?_⟩⟩
    · have hf : f = .More := (outOf_more f).mp (by rw [hout, hm])
      exact ⟨hf, (hmore hf).2⟩
    · exact rowsOf_rel (lbOf startLine bd) (sb bytes) (outOf f) st' rows' s' hrel hfound
    · have hf : f ≠ .More := fun e => hm (by rw [← hout, e]; rfl)
      exact ⟨s', hrel, hfound, by rw [← hrel.1]; exact hq1, by rw [← hrel.1]; exact hle, hhalt hf,
        hsd, fun m hm => by rw [← hrel.1]; exact hat m hm⟩

/-- The server's head bounds, as the reference of the lines reads them. -/
theorem lbOf_server (limits : http1.head.Limits) (bd : http1.lines.Bounds) (lim : Limits)
    (h : http1.decoder.bounds limits true true = ok bd)
    (hT : limits.max_target.val = lim.maxTarget) (hM : limits.max_method.val = lim.maxMethod)
    (hH : limits.max_header.val = lim.maxHeader)
    (hF : limits.max_field_line.val = lim.maxFieldLine) : lbOf true bd = srvLB lim := by
  rw [Http1DecoderBody.bounds_eq] at h
  simp only [↓reduceIte, Result.ok.injEq] at h
  subst h
  simp [lbOf, srvLB, hT, hM, hH, hF]

/-- Every run of a request decoder after `request()` over the octets of a
stream cut into segments anywhere (`Http1DecoderRun.Runs`, called as
`rules.rs` calls `Decoder::step`), for a decoder built for the limits `lim`
(`fn bounds`, `fn fits`) and the strict choices `ch`:

* its first answer that reports anything reports `RequestHead` only when the
  stream begins with a complete request head the strict server accepts
  (`ServerAccepts`; `acceptedHead` of `Http1Decode` reads the same head,
  `acceptedHead_iff`), the octets it took by then are that head's,
  `w.length - ah.length` in all, and the decoder then holds the head as the
  spec reads it (`RequestHeadReads`, over `Decoder::octets` of that call's
  segment, one field row per field line);
* when the stream begins with such a head, its first answer reports
  `RequestHead`;
* when no answer reports anything, the stream holds no complete head.

Segments are slices, shorter than `usize::MAX`, and so is `HEAD`. -/
theorem run_request_head_segments {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true)
    (d0 d : http1.decoder.Decoder HEAD LINES) (hreq : http1.decoder.Decoder.impl.request d0 = ok d)
    (hsrv : d0.server = true)
    (hbnd : http1.decoder.bounds d0.config.limits true true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits true HEAD.val LINES.val)
    (hHu : HEAD.val < Usize.max)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    (hF : d0.config.limits.max_field_line.val = lim.maxFieldLine)
    (hmc : d0.config.max_content.val = ch.maxContent)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d false [] segs outs d') :
    let w := Http1ChunkLine.specBytes segs.flatten
    (∀ i x o s, outs[i]? = some (x, o, s) →
      (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') →
      o.event = some .RequestHead →
      ∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind ∧
        ((outs.take (i + 1)).map (fun e => Http1DecoderRun.took e.2.1)).sum = w.length - ah.length ∧
        ∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
          RequestHeadReads ch bytes s.request (Array.to_slice s.rows) rl fs kind ∧
          s.fields.val = fs.length) ∧
    ((∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind) →
      ∃ i o, FirstAnswer outs i o ∧ o.event = some .RequestHead) ∧
    ((∀ (j : Nat) y o s, outs[j]? = some (y, o, s) → Quiet o) →
      ∀ st fls ah, headOf ch true w ≠ .complete st fls ah) := by
  have hB := bounds_shape d0.config.limits true true d0.head_bounds hbnd
  have hL := bounds_capacity d0.config.limits true true d0.head_bounds HEAD.val LINES.val hfits hbnd
  have heq := lbOf_server d0.config.limits d0.head_bounds lim hbnd hT hM hH hF
  have S := scanSpec_tracks true d0.head_bounds hB hL
  rw [heq] at S
  obtain ⟨h1, -, -, h3, -, -, -⟩ := hfits
  exact run_request_head lim ch hS hinv hka S (by omega) h3 hHu d0 d hreq hsrv rfl hT hM hmc hsegs
    hrun

end Http1Rfc

#print axioms Http1Rfc.scanSpec_tracks
#print axioms Http1Rfc.run_request_head_segments
