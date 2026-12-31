import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RankEvent

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts
open fictionet_proto_http1 http1.decoder

private theorem read_rank {piece : Held B} {i n : Usize}
    (seg : s.segment = some piece) (plus : piece.at + n = ok i)
    (pos : segmentLeft next.segment = segmentLeft (some { piece with «at» := i }))
    (idle : n.val = 0 → next.carry = s.carry ∧ readLeft next < readLeft s) :
    Less next s := by
  have sum := uadd_ok plus
  by_cases zero : n.val = 0
  · apply Less.read _ (idle zero).1 (idle zero).2
    rw [seg, pos]
    simp only [segmentLeft, sum, zero, Nat.add_zero]
  have last : i.val ≤ Usize.max := by scalar_tac
  apply Less.segment
  rw [seg, pos]
  simp only [segmentLeft]
  omega

private theorem finish_read (mode : readingMessages s.read = 1)
    (flags : next.reading = { s.reading with started := false, again := false })
    (done : s.reading.started = true ∨ readingMessages next.read = 0) :
    readLeft next < readLeft s := by
  have := messages_le next.read
  simp only [readLeft, flags, mode, Bool.false_eq_true, ↓reduceIte]
  rcases done with flag | closed
  · simp only [flag, ↓reduceIte]
    split_ifs <;> omega
  · rw [closed]
    split_ifs <;> omega

theorem read_step_less {start : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {piece : Held B} {bytes tail st d i started}
    (safe : WriterSafe start) (mode : readingMessages s.read = 1)
    (fresh : start.decoder.state ≠ .Head → s.reading.started = true)
    (settled : start.reading.settled = s.reading.settled)
    (span : start.carry = s.carry)
    (live : next.connection.live = true) (openLine : next.below ≠ .Failed)
    (guarded : ¬ (piece.at ≥ OctetsProofs.length piece.bytes) ∨ s.reading.again = true)
    (t : ReadMsgStepPost aR aM cB hH kK cC s start next piece bytes tail st d i started) :
    Less next s := by
  have path := (WriterSafe.watch (request := false) safe).ready
  have after := ((WriterSafe.watch (request := false) safe).decoder (path.step t.dec_step)).1
  have report := (path.offer.step t.dec_step).2
  let mid := { start with
                decoder := d, segment := some { piece with «at» := i },
                reading := { start.reading with
                   started := started,
                   again := core.option.Option.is_some st.event && core.option.Option.is_none st.stop } }
  have valid : WriterSafe mid := after
  have flags (stopped : st.stop ≠ none) :
      mid.reading = { s.reading with started := false, again := false } := by
    cases stop : st.stop
    · contradiction
    · simp [mid, t.b3_eq, stop, core.option.Option.is_none, settled]
  cases t.disp with
  | noneStay silent _ eq =>
    refine read_rank t.seg_eq t.consumed_add (by rw [eq]) ?_
    intro zero
    have repeatRead : s.reading.again = true := by
      rcases guarded with more | again
      · have lt : piece.at < OctetsProofs.length piece.bytes := lt_of_not_ge more
        have none : st.consumed = 0#usize := by scalar_tac
        simp [eq, readStalled, lt, none] at openLine
      · exact again
    refine ⟨by rw [eq]; exact span, ?_⟩
    have bound := messages_le start.read
    simp [eq, readLeft, silent, core.option.Option.is_some, repeatRead, settled, mode]
    split_ifs <;> omega
  | noneGaveUp silent close give =>
    have seen := WriterSafe.gaveUp aR aM cB hH kK cC give (trackInput valid true)
    have cursor : segmentLeft next.segment = segmentLeft mid.segment ∧ next.reading = mid.reading :=
      seen.right.right.left
    have carried : next.carry = mid.carry := seen.right.right.right.left
    refine read_rank t.seg_eq t.consumed_add cursor.1 fun zero => ⟨carried.trans span, ?_⟩
    have off := silent_close path t.dec_step zero silent close
    exact finish_read mode (cursor.2.trans (flags (by simp [close]))) (.inl (fresh off))
  | someEvent ev event call =>
    rw [event] at report
    have zeroEvent := fun zero => event_zero aR aM cB hH kK cC path t.dec_step event zero live call
    let keep := decide (st.consumed.val = 0)
    have free : ∀ sp, ev = .Content sp → (observeInput mid keep).carried = fun _ => True := by
      intro sp content
      have pos : st.consumed.val ≠ 0 := fun zero => (zeroEvent zero).2.1 sp content
      simp [observeInput, keep, pos]
    have seen := WriterSafe.decoded aR aM cB hH kK cC call report free (trackInput valid keep)
    have cursor : segmentLeft next.segment = segmentLeft mid.segment ∧ next.reading = mid.reading :=
      seen.right.right.left
    refine read_rank t.seg_eq t.consumed_add cursor.1 fun zero => ?_
    have carried := seen.right.right.right.left
    simp only [observeInput, keep, zero, decide_true, ↓reduceIte] at carried
    obtain ⟨stopped, _, progress⟩ := zeroEvent zero
    exact ⟨carried.trans span, finish_read mode (cursor.2.trans (flags stopped)) (progress.imp_left fresh)⟩

end Http1EngineReturns
