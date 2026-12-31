import Http1Engine.Effect.Http1.RetryWriter

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns fictionet_core.piece

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem send_end_of_tail {trailers : Option (H × B)}
    (run : ∀ w, ∃ res, SendEndTail aR aM cB hH kK cC s w trailers res) :
    ∃ res, rules.Http1.send_end aR aM cB hH kK cC s trailers = ok res := by
  simp only [send_end_iff]
  cases hw : s.write with
  | Ready => exact ⟨_, .notBody (.inl hw) rfl⟩
  | Ended => exact ⟨_, .notBody (.inr hw) rfl⟩
  | Body w =>
    cases block : core.option.Option.is_some w.left || w.close.to_close with
    | true => exact ⟨_, .blocked w hw block rfl⟩
    | false =>
      cases guard : s.server || !w.expects || w.sent with
      | false => exact ⟨_, .expectsUnsent w hw block guard rfl⟩
      | true =>
        obtain ⟨_, tail⟩ := run w
        exact ⟨_, .run w hw block guard tail⟩

variable (trailers : H) (room : B)
  (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
  (roomView : ∃ view, aM.as_mut room = ok view)
  (heads : HeadCalls hH) (calls : TrailerCalls kK)

include refs roomView heads calls

private theorem send_end_tail_returns (held : RetryQueues s) (safe : WriterSafe s) (w : Sending) :
    ∃ res, SendEndTail aR aM cB hH kK cC s w (some (trailers, room)) res := by
  obtain ⟨⟨out, back⟩, writable⟩ := roomView
  refine (last_chunk_returns kK s.encoder out).elim fun result last => ?_
  obtain ⟨answer, start, buf⟩ := result
  cases answer with
  | Err err =>
    exact ⟨_, .someLastChunkErr trailers room rfl out buf back err start writable last rfl⟩
  | Ok u =>
    cases u
    refine (write_trailers_returns kK calls hH heads trailers
      (fun chunked => safe.encoderSafe.1 (.inl chunked)) last).elim fun result step => ?_
    obtain ⟨written, finish⟩ := step
    obtain ⟨good, e, buf1⟩ := result
    cases good with
    | false =>
      exact ⟨_, .someFieldsFalse trailers room rfl out buf buf1 back () start e
        writable last written rfl⟩
    | true =>
      refine (finish rfl).elim fun result finished => ?_
      obtain ⟨answer, enc, buf2⟩ := result
      cases answer with
      | Err err =>
        exact ⟨_, .someFinishErr trailers room rfl out buf buf1 buf2 back () start e enc err
          writable last written finished rfl⟩
      | Ok length =>
        have made : ∃ range, Piece.new aR (back buf2) = ok range := by
          obtain ⟨_, readable⟩ := refs (back buf2)
          unfold Piece.new
          rw [readable, bind_ok]
          exact ⟨_, rfl⟩
        obtain ⟨range, newPiece⟩ := made
        have truncated : ∃ bytes, Piece.truncate aR range length = ok bytes := by
          simp only [Piece.truncate, Piece.len, lift, bind_ok]
          split <;> exact ⟨_, rfl⟩
        obtain ⟨bytes, trunc⟩ := truncated
        obtain ⟨mid, sent⟩ := send_returns aR aM cB hH kK cC
          (s := { s with encoder := enc }) held (.Octets (.Range bytes) false)
        have queued := send_retryQueues aR aM cB hH kK cC (by exact held) sent
        have same := (send_core aR aM cB hH kK cC _ _ _ sent).1
        have fits : PendingFits mid.rules := by rw [same.rules]; exact safe.1
        obtain ⟨after, done⟩ := finish_sending_returns aR aM cB hH kK cC queued fits w
        exact ⟨_, .someOk trailers room rfl out buf buf1 buf2 back () start e enc length
          range bytes mid after writable last written finished newPiece trunc sent done rfl⟩

theorem send_end_with_returns (held : RetryQueues s) (safe : WriterSafe s) :
    ∃ res, rules.Http1.send_end aR aM cB hH kK cC s (some (trailers, room)) = ok res :=
  send_end_of_tail aR aM cB hH kK cC
    (send_end_tail_returns aR aM cB hH kK cC trailers room refs roomView heads calls held safe)

end Http1EnginePorts
