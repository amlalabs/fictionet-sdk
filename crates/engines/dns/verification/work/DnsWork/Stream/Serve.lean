import DnsEngine.Lemmas.Responder.Lift
import DnsWork.Answer.OrFail
import FictionetEngineDnsCounted.responder_stream_serve_loop
import ProtoDnsWork.Framing

/-! # The work to answer the messages of a TCP stream

Each turn of the loop takes a message from the stream, and the message pays for the turn: one with a whole header takes 14 octets of the stream or
more, and a shorter one costs next to nothing. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderStore DnsResponderLookupDone DnsResponderWrites DnsResponderLift
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s s' : responder.Server M Z R B O S X}

theorem wholeWork_frame (frame : DnsResponderBare.Frame MI s s') : wholeWork MI s' most = wholeWork MI s most := by
  obtain ⟨_, _, _, same⟩ := frame
  rw [same.eq]
  unfold wholeWork lookupWork
  rfl

/-- The steps to take a stream of `stream` octets from octet `first` up to octet `stop`, when a message with a whole header takes `whole`. -/
def streamWork (whole stream first stop : Nat) : Nat := ((stop - first) / 14 + 1) * whole + 2_000 * (stream - first) + 1_000

/-- There is always work for the message at which the call stops. -/
theorem stop_le {whole stream first message c : Nat} (inside : first + message + 2 ≤ stream) (turn : c ≤ messageWork whole message + 110) :
    c ≤ streamWork whole stream first first := by
  unfold messageWork at turn
  unfold streamWork
  split at turn <;> simp <;> omega

/-- A message pays for its turn. -/
theorem turn_le {whole stream first next stop message c d : Nat} (moved : next = first + message + 2) (inside : next ≤ stream) (after : next ≤ stop)
    (turn : c ≤ messageWork whole message + 110) (rest : d ≤ streamWork whole stream next stop) : c + d ≤ streamWork whole stream first stop := by
  unfold messageWork at turn
  unfold streamWork at *
  have turns : (stop - next) / 14 + 1 + (if message < 12 then 0 else 1) ≤ (stop - first) / 14 + 1 := by split <;> omega
  have := Nat.mul_le_mul_right whole turns
  rw [Nat.add_mul] at this
  split at turn <;> simp_all <;> omega

theorem serve_loop_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) {stream : Slice U8}
    (isStream : stream.length + 65600 ≤ Usize.max) (ask : responder.Ask) {whole turns : Nat} :
    ∀ {s : responder.Server M Z R B O S X} {out buffer : Slice U8} {i written turn : Usize}, turns = stream.length + 1 - turn.val →
      StoreGood MI config s → Seats MI s most → wholeWork MI s most = whole → buffer.length + 65600 ≤ Usize.max → i.val ≤ stream.length →
      Gives (Counted.responder.stream.serve_loop MI s stream out buffer ask i written turn) fun fin c =>
        i.val ≤ fin.1.val ∧ c ≤ streamWork whole stream.length i.val fin.1.val := by
  induction turns with
  | zero =>
    intro _ _ _ _ _ turn left _ _ _ _ _
    rw [Counted.responder.stream.serve_loop.eq_def]
    exact .ite (fun within => absurd ((UScalar.le_equiv _ _).mp within) (by rw [Slice.len_val]; omega)) fun _ => .pure ⟨le_rfl, Nat.zero_le _⟩
  | succ turns ih =>
  intro s out buffer i written turn left good seats isWhole isBuffer inStream
  rw [Counted.responder.stream.serve_loop.eq_def]
  refine .ite (fun _ => ?_) fun _ => .pure ⟨le_rfl, Nat.zero_le _⟩
  refine .after .tick fun _ t _ => .lift fun rest index => ?_
  refine .bind (.and (fictionet_proto_dns.Counted.dns_framing.StreamMessage.parse.work rest).gives
    (.plain fun _ => fictionet_proto_dns.Counted.dns_framing.StreamMessage.parse.erase ..)) ?_
  rintro (_ | ⟨⟨message⟩, tail⟩) p ⟨_, parsed⟩
  · exact .pure ⟨le_rfl, by unfold streamWork; omega⟩
  refine .lift fun taken isTaken => ?_
  have size : taken.val = message.length + 2 := by simpa using (Library.add_iff _ _ _).mp isTaken
  obtain ⟨-, inside, -⟩ := framed_deframe (.parse index parsed size) inStream
  have small : message.length + 65600 ≤ Usize.max := by omega
  refine .bind (.and (answer_or_fail_gives law content good seats small isBuffer ask)
    (.plain fun _ => Counted.responder.resolve.Server.answer_or_fail.erase ..)) ?_
  rintro ⟨outcome, s1, buffer1⟩ a ⟨few, run⟩
  rw [isWhole] at few
  have writes := answer_or_fail_writes law (DnsResponderLookup.storeGood_rowsShort MI law good) run
  -- The loop goes on after the message, which took `c` steps.
  have goes {out written} {next turn1 : Usize} (c : Nat) (cost : c ≤ messageWork whole message.length + 110) (moved : i + taken = ok next)
      (isNext : turn + 1#usize = ok turn1) : Gives (Counted.responder.stream.serve_loop MI s1 stream out buffer1 ask next written turn1)
        fun fin d => i.val ≤ fin.1.val ∧ c + d ≤ streamWork whole stream.length i.val fin.1.val := by
    have moved := (Library.add_iff _ _ _).mp moved
    have isNext := (Library.add_iff _ _ _).mp isNext
    refine (ih (by simp at isNext; omega) (writes.frame.good good) (seats.frame writes.frame) ((wholeWork_frame writes.frame).trans isWhole)
      (writes.length ▸ isBuffer) (by omega)).mono fun _ _ ⟨after, rest⟩ => ⟨by omega, turn_le (by omega) (by omega) after cost rest⟩
  cases outcome with
  | Dropped =>
    refine .lift fun _ moved => .lift fun _ isNext => (goes (t + p + a) (by omega) moved isNext).mono fun _ _ _ => by omega
  | NoRoom | Missing => exact .pure ⟨le_rfl, stop_le (message := message.length) (by omega) (by omega)⟩
  | Reply length =>
    refine .lift fun reply sliced => .lift ?_
    rintro ⟨room, back⟩ _
    have sent : reply.length ≤ length.val := by
      rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at sliced
      simp [Slice.length, DnsEffect.Responder.Write.to_val sliced, List.slice]
    have few : a + length.val ≤ messageWork whole message.length := few
    refine .after (fictionet_proto_dns.Counted.dns_framing.StreamMessage.write_to_prefix.work ..) ?_
    rintro ⟨written | _, _⟩ w copied
    all_goals have copied : w ≤ reply.length + 50 := copied
    · refine .lift fun _ _ => .lift fun _ moved => .lift fun _ isNext => ?_
      exact (goes (t + p + a + w) (by omega) moved isNext).mono fun _ _ _ => by omega
    · refine .lift fun _ _ => ?_
      exact .pure ⟨le_rfl, stop_le (message := message.length) (by omega) (by omega)⟩

theorem serve_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s) (seats : Seats MI s most)
    {stream out buffer : Slice U8} (isStream : stream.length + 65600 ≤ Usize.max) (isBuffer : buffer.length + 65600 ≤ Usize.max)
    (ask : responder.Ask) :
    Gives (Counted.responder.stream.serve MI s stream out buffer ask) fun answer c =>
      c ≤ streamWork (wholeWork MI s most) stream.length 0 answer.1.consumed.val + 1 := by
  unfold Counted.responder.stream.serve
  refine .after .tick fun _ _ _ => .bind (serve_loop_gives law content isStream ask rfl good seats rfl isBuffer (Nat.zero_le _)) ?_
  rintro ⟨_, _, _, _, _, _⟩ _ ⟨_, few⟩
  exact .pure (by change _ ≤ streamWork _ _ 0 _ at few; dsimp only [Slice.length] at *; omega)

end DnsWork
