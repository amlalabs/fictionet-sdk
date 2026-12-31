import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetrySendEnd
import Http1Engine.Effect.Returns.Close
import Http1Engine.Effect.Returns.BodyEncoder

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns
open fictionet_core.byte_stream.octets

variable (held : RetryQueues s) (safe : WriterSafe s)

include held safe

private theorem plain_end (w : Sending) :
    ∃ res, SendEndTail aR aM cB hH kK cC s w none res := by
  obtain ⟨short, made⟩ : Returns Short.new := ⟨_, rfl⟩
  obtain ⟨⟨out, back⟩, room⟩ := short_room short
  refine (finish_body kK safe.encoderSafe out).elim fun result ended => ?_
  obtain ⟨answer, enc, data⟩ := result
  cases answer with
  | Err err =>
    exact ⟨_, .noneErr rfl short out data back err enc made room ended rfl⟩
  | Ok length =>
    obtain ⟨kept, keep⟩ := short_keep (back data) length
    obtain ⟨mid, sent⟩ := send_returns aR aM cB hH kK cC
      (s := { s with encoder := enc }) held (.Octets (.Short kept) false)
    have queued := send_retryQueues aR aM cB hH kK cC (by exact held) sent
    have same := (send_core aR aM cB hH kK cC _ _ _ sent).1
    have fits : PendingFits mid.rules := by rw [same.rules]; exact safe.1
    obtain ⟨after, done⟩ := finish_sending_returns aR aM cB hH kK cC queued fits w
    exact ⟨_, .noneOk rfl short kept out data back length enc mid after made room ended keep sent done rfl⟩

theorem finish_dispatch : ∃ after done,
    CommandStepRun aR aM cB hH kK cC s after .Finish done := by
  by_cases close : ∀ w, s.write = .Body w → w.close.to_close = false
  · obtain ⟨⟨_, _⟩, ended⟩ := send_end_of_tail aR aM cB hH kK cC
      (plain_end aR aM cB hH kK cC s held safe)
    exact ⟨_, _, .finishBody rfl close ended⟩
  · push Not at close
    obtain ⟨w, writing, closes⟩ := close
    obtain ⟨⟨_, _⟩, ended⟩ := close_delimited_returns aR aM cB hH kK cC s held
    exact ⟨_, _, .finishCloseDelim rfl w writing (by simpa using closes) ended⟩

end Http1EngineReturns
