import Http1Engine.PublicReturns
import Http1DecoderHeadScan
import Http1DecoderHeadTotal
import Http1TrailerPart.BreakAt

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1BridgeLines Http1Rfc Http1Rfc.Lines
open http1.decoder

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d : Decoder H L}

/-- The rows of a scanner waiting for more input are exactly the completed
lines of the prefix. No extra scan at the end of the stream is needed. -/
private theorem unfinished_rows {B : LB} {q : Bytes} (more : (ref B q).out = .more)
    (tracking : Tracks B q d.scanner d.rows) :
    HeadScanned B q d.scanner (Array.to_slice d.rows) := by
  refine tracking.elim fun s held => ?_
  refine held.elim fun rel facts => ?_
  obtain ⟨_, ready⟩ := facts
  obtain ⟨abs, pending, _⟩ := ready
  refine ((abs_iff B q s).mp abs).elim fun ls tail => ?_
  obtain ⟨t, splitAt, scan⟩ := tail
  refine scan.elim fun _ detail => ?_
  obtain ⟨_, _, lines, _⟩ := detail
  have firstNone := (first_none_iff B q).mpr pending
  have verdict : endVerdict B q = .more := by
    simpa only [ref, firstNone] using more
  apply rowsOf_rel B q .more _ _ s rel
  rw [found_eq B ls _ _ lines, refRows_of_none B q firstNone, verdict,
    linesAt_placed B q ls t _ splitAt (Or.inl rfl) (lastOk_of_noDec B q pending)
      (Or.inl (verdict_none_of_noDec B q pending))]

/-- Only an unfinished server request needs the saved rows at EOF. -/
def BufferedRequest (d : Decoder H L) : Prop :=
  d.filled.val ≤ H.val ∧ ∃ lim : Limits,
    lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296 ∧
    let q := Http1ChunkLine.specBytes (d.buffer.val.take d.filled.val)
    (ref (srvLB lim) q).out = .more ∧ Tracks (srvLB lim) q d.scanner d.rows

theorem buffered_request {lim : Limits} {bd : http1.lines.Bounds} {q : Bytes}
    {S : ScanSpec L (srvLB lim) bd}
    (scanner : ∀ w st rows, S.Inv w st rows → Tracks (srvLB lim) w st rows)
    (bound : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (head : HeadAt S d q) (buf : d.buffered = true) : BufferedRequest d := by
  rcases head.store with ⟨no, _⟩ | stored
  · rw [no] at buf
    contradiction
  · refine stored.elim fun _ detail => ?_
    obtain ⟨fill, saved, inv, fits⟩ := detail
    refine ⟨fill.le.trans fits, lim, bound, ?_⟩
    dsimp only
    rw [fill, saved]
    exact ⟨head.more, scanner q _ _ inv⟩

private theorem cut_returns (buf : d.buffered = true) (saved : BufferedRequest d)
    (rest : Slice U8) (out : Step) : Returns (d.request_done rest .More out) := by
  refine saved.elim fun fits detail => ?_
  obtain ⟨lim, bound, more, tracks⟩ := detail
  obtain ⟨bytes, part, value⟩ := Http1TrailerPart.part_buffer d.buffer d.filled fits
  have scan := unfinished_rows (d := d) more tracks
  rw [← value] at scan
  obtain ⟨len, small, ranges⟩ := rows_within lim bytes _ _ scan bound
  have read := request_head_total bytes d.scanner _ d.config .Cut d.request
    (Or.inr (Or.inr (Or.inr rfl))) len small ranges
  obtain ⟨_, _, done⟩ := request_done_of_head d rest bytes .More out .Cut rfl
    (fun _ h => by cases h) (by simp only [buf, ↓reduceIte]; exact part) read
  exact ⟨_, done⟩

theorem bind_returns {α β : Type} {m : Result α} {k : α → Result β}
    (first : Returns m) (rest : ∀ a, Returns (k a)) : Returns (Std.bind m k) := by
  obtain ⟨x, hx⟩ := first
  rw [hx, bind_ok]
  exact rest x

theorem decoder_end_returns
    (saved : d.state = .Head → d.server = true → d.buffered = true →
      d.filled ≠ 0#usize → BufferedRequest d) : Returns d.end := by
  rw [Http1DecoderBody.end_eq]
  cases state : d.state <;>
    simp only [Http1DecoderBody.finish_eq, Http1DecoderBody.stop_eq, lift, bind_ok,
      uncurry_apply_pair, core.option.Option.is_none]
  case Head =>
    split
    · rename_i cut
      simp only [Bool.and_eq_true, bne_iff_ne] at cut
      refine bind_returns (cut_returns cut.1.2 (saved state cut.1.1 cut.1.2 cut.2) _ _) ?_
      rintro ⟨next, out⟩
      simp only [uncurry_apply_pair]
      by_cases empty : out.stop.isNone = true <;> simp only [empty, ↓reduceIte] <;> exact ⟨_, rfl⟩
    · simp only [bind_ok, uncurry_apply_pair]
      exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

end Http1EngineReturns
