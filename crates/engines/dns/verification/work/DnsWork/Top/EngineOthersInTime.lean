import DnsEngine.Top.Loaded.EngineCounts
import DnsWork.Stream.Serve
import DnsWork.Top.EngineInTime
import DnsWork.Top.StreamInTime
import DnsWork.Top.TruncatedInTime

/-! # The server that runs answers a stream in time, and truncates a reply in time -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupDone

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- No query makes the server that runs work on a truncated reply for longer than `answerSteps` says for 512 octets. -/
theorem engine_truncates_in_time (law : DnsResponderArena.MemoryLawful MI) :
    TruncatesInTime (engine MI) (fictionet_engine_dns.Counted.responder.resolve.Server.answer_truncated MI) where
  counts s query out ask := Counted.responder.resolve.Server.answer_truncated.erase MI s query out ask
  inTime {limits _ loads s} before {query out} ask isQuery isOut := by
    obtain ⟨_, good, -⟩ := (tables law before).good
    have content : DoneContent MI := DnsResponderLookupMeets.doneContent MI law
    obtain ⟨outcome, s', out', run, least⟩ := DnsWork.answer_truncated_returns law content good isQuery.short isOut.short ask
    obtain ⟨steps, run⟩ := (Counted.responder.resolve.Server.answer_truncated.erase MI s query out ask _).mp run
    refine ⟨outcome, s', out', steps, run, least, ?_⟩
    have few := (DnsWork.answer_truncated_work law content good (room_left law before).seats isQuery.short isOut.short ask).run_le run
    have lookup := lookupWork_le law before
    unfold answerSteps octetSteps
    linarith

/-- No stream makes the server that runs work for longer than `serveSteps` says. -/
theorem engine_serves_in_time (law : DnsResponderArena.MemoryLawful MI) :
    ServesInTime (engine MI) (fictionet_engine_dns.Counted.responder.stream.serve MI) where
  counts s stream out buffer ask := Counted.responder.stream.serve.erase MI s stream out buffer ask
  inTime {limits _ loads s} before {stream out buffer} ask isStream isOut isBuffer := by
    obtain ⟨_, good, -⟩ := (tables law before).good
    obtain ⟨served, s', out', buffer', run⟩ := serve_returns law good ask isStream.short isBuffer.short
    have inStream := (engine_counts before isStream isOut isBuffer run).1
    obtain ⟨steps, run⟩ := (Counted.responder.stream.serve.erase MI s stream out buffer ask _).mp run
    refine ⟨served, s', out', buffer', steps, run, inStream, ?_⟩
    have few := DnsWork.serve_gives law (DnsResponderLookupMeets.doneContent MI law) good (room_left law before).seats (out := out)
      isStream.short isBuffer.short ask
    unfold Counted.Gives at few
    have few := few _ _ run
    have whole : DnsWork.wholeWork MI s limits.reply_records.val ≤ answerSteps limits loads 0 longestMessage := by
      have lookup := lookupWork_le law before
      unfold DnsWork.wholeWork answerSteps octetSteps longestMessage
      omega
    have turns := Nat.mul_le_mul_left (served.consumed.val / 14 + 1) whole
    simp only [DnsWork.streamWork, Nat.sub_zero] at few
    rw [serveSteps]
    linarith

end DnsLoaded
