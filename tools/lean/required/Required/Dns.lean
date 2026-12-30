import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.Keeps
import DnsEngine.Top.Loaded.Witness
import DnsEngine.Top.Loaded.WrongAnswer
import DnsEngine.Top.Loaded.WrongReturns
import DnsEngine.Top.Loaded.WrongStream
import RestsOnFoundations

/-! The release theorems about a DNS server that a program has loaded, with a program that the server passes, and the wrong servers that
the three statements refuse. Each rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  DnsLoaded.engine_answers
  DnsLoaded.engine_keeps
  DnsLoaded.engine_returns
  DnsLoaded.Witness.answered

#rests_on_foundations
  DnsLoaded.WrongAnswer.other_address_refuted
  DnsLoaded.WrongAnswer.other_address_kept_refuted
  DnsLoaded.WrongAnswer.other_ttl_kept_refuted
  DnsLoaded.WrongAnswer.silence_refuted
  DnsLoaded.WrongAnswer.failure_refuted
  DnsLoaded.WrongAnswer.no_name_refuted
  DnsLoaded.WrongReturns.dropping_returns
  DnsLoaded.WrongReturns.endless_answer_refuted
  DnsLoaded.WrongReturns.panic_in_answer_refuted
  DnsLoaded.WrongReturns.endless_serve_refuted
  DnsLoaded.WrongReturns.panic_in_serve_refuted
  DnsLoaded.WrongStream.lost_refuted
  DnsLoaded.WrongStream.other_id_refuted
  DnsLoaded.WrongStream.part_taken_refuted
  DnsLoaded.WrongStream.waits_refuted
  DnsLoaded.WrongStream.out_full_refuted
  DnsLoaded.WrongStream.buffer_full_refuted
  DnsLoaded.WrongStream.endless_refuted
  DnsLoaded.WrongStream.panic_refuted
  DnsLoaded.WrongStream.missing_refuted
  DnsLoaded.WrongStream.not_asked_refuted
