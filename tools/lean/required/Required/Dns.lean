import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Record.Responder.Given
import DnsEngine.Top.Loaded.BuildReturns
import DnsEngine.Top.Loaded.EngineBroken
import DnsEngine.Top.Loaded.EngineCounts
import DnsEngine.Top.Loaded.EngineErrors
import DnsEngine.Top.Loaded.EngineHandles
import DnsEngine.Top.Loaded.EngineRefuses
import DnsEngine.Top.Loaded.EngineReplies
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.EngineServes
import DnsEngine.Top.Loaded.Explains
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.Keeps
import DnsEngine.Top.Loaded.LoadsReturn
import DnsEngine.Top.Loaded.LoopWays
import DnsEngine.Top.Loaded.NothingOwed
import DnsEngine.Top.Loaded.Truncates
import DnsEngine.Top.Loaded.Witness
import DnsEngine.Top.Loaded.WrongAnswer
import DnsEngine.Top.Loaded.WrongBroken
import DnsEngine.Top.Loaded.WrongCut
import DnsEngine.Top.Loaded.WrongErrors
import DnsEngine.Top.Loaded.WrongGiven
import DnsEngine.Top.Loaded.WrongHandles
import DnsEngine.Top.Loaded.WrongLoads
import DnsEngine.Top.Loaded.WrongMissing
import DnsEngine.Top.Loaded.WrongRefused
import DnsEngine.Top.Loaded.WrongRefuses
import DnsEngine.Top.Loaded.WrongReplies
import DnsEngine.Top.Loaded.WrongReports
import DnsEngine.Top.Loaded.WrongReturns
import DnsEngine.Top.Loaded.WrongServes
import DnsEngine.Top.Loaded.WrongStops
import DnsEngine.Top.Loaded.WrongStream
import DnsEngine.Top.Loaded.WrongTruncated
import DnsEngine.Top.Rate.Meets
import DnsEngine.Top.Rate.Wrong
import DnsName.Top.ReadsText
import DnsName.Top.WrongReaders
import DnsName.Top.WrongRefusals
import DnsWork.Top.EngineInTime
import DnsWork.Top.EngineOthersInTime
import DnsWork.Top.WrongInTime
import DnsWork.Top.WrongOthersInTime
import RestsOnFoundations

/-! The release theorems about a DNS server that a program has loaded, with a program that the server passes, and the wrong servers that
the statements refuse. Each rests on Lean's foundations alone (`RestsOnFoundations`).

`engine_loads` asks two things of the memory that a program gives the server: that it is lawful (`MemoryLawful`), and that its table of records
is one that Rust can hold (`engineInRust`).

`any_tries_every_type` is about the lookup within `answer`: when one RRset is to answer QTYPE ANY and none that it tried has room, it has
tried every TYPE that the server holds.

`nothing_owed` is about the rules for a reply, and `well_kept` about every server that a program has loaded: no answer is owed to a query that leads
into a loop. `engine_errs` says that a reply is an error only for a reason. `engine_errs_for_loop_or_room` says more of the reason, and refuses
a server that always fails. -/

#rests_on_foundations
  DnsLoaded.engine_answers
  DnsLoaded.engine_answers_from_loaded
  DnsLoaded.engine_answers_in_time
  DnsLoaded.engine_asks_for_what_it_needs
  DnsLoaded.engine_counts
  DnsLoaded.engine_errs
  DnsLoaded.engine_errs_for_loop_or_room
  DnsLoaded.engine_keeps
  DnsLoaded.engine_refuses_for_a_reason
  DnsLoaded.engine_refuses_what_it_does_not_give
  DnsLoaded.engine_replies
  DnsLoaded.engine_reports_what_is_missing
  DnsLoaded.engine_returns
  DnsLoaded.engine_says_what_is_wrong
  DnsLoaded.engine_serves_in_time
  DnsLoaded.engine_serves_what_it_answers
  DnsLoaded.engine_tells_zones_apart
  DnsLoaded.engine_loads
  DnsLoaded.engine_truncates
  DnsLoaded.engine_truncates_in_time
  DnsLoaded.engine_truncates_within
  DnsLoaded.build_in_returns
  DnsLoaded.nothing_owed
  DnsLoaded.well_kept
  DnsLoaded.Witness.answered
  DnsResponderLookupDone.QuestionTaken.any_tries_every_type

#rests_on_foundations
  DnsLoaded.LoopWays.two_aliases
  DnsLoaded.LoopWays.not_in_an_empty_answer
  DnsLoaded.WrongAnswer.other_address_refuted
  DnsLoaded.WrongAnswer.other_address_kept_refuted
  DnsLoaded.WrongAnswer.other_ttl_kept_refuted
  DnsLoaded.WrongAnswer.silence_refuted
  DnsLoaded.WrongAnswer.failure_refuted
  DnsLoaded.WrongAnswer.no_name_refuted
  DnsLoaded.WrongBroken.failing_refuted
  DnsLoaded.WrongCut.cut_refuted
  DnsLoaded.WrongErrors.refusing_refuted
  DnsLoaded.WrongErrors.refusing_refuted_for_room
  DnsLoaded.WrongErrors.failing_refuted
  DnsLoaded.WrongInTime.one_step_in_time
  DnsLoaded.WrongInTime.pairs_refuted
  DnsLoaded.WrongInTime.cuts_refuted
  DnsLoaded.WrongInTime.truncated_in_time
  DnsLoaded.WrongInTime.truncated_refuted
  DnsLoaded.WrongInTime.served_in_time
  DnsLoaded.WrongInTime.each_octet_refuted
  DnsLoaded.WrongInTime.each_message_refuted
  DnsLoaded.WrongGiven.lost_refuted
  DnsLoaded.WrongGiven.mixed_refuted
  DnsLoaded.WrongGiven.half_refused_refuted
  DnsLoaded.WrongLoads.refusing_returns
  DnsLoaded.WrongHandles.one_handle_refuted
  DnsLoaded.WrongLoads.endless_zone_refuted
  DnsLoaded.WrongLoads.panic_in_zone_refuted
  DnsLoaded.WrongLoads.endless_record_refuted
  DnsLoaded.WrongLoads.panic_in_record_refuted
  DnsLoaded.WrongLoads.endless_block_refuted
  DnsLoaded.WrongLoads.panic_in_block_refuted
  DnsLoaded.WrongRefused.full_refuted
  DnsLoaded.WrongRefused.conflict_refuted
  DnsLoaded.WrongRefused.lax_refuted
  DnsLoaded.WrongRefuses.empty_refuted
  DnsLoaded.WrongRefuses.failing_refuted
  DnsLoaded.WrongRefuses.missing_refuted
  DnsLoaded.WrongRefuses.unblocked_refuted
  DnsLoaded.WrongReplies.silent_refuted
  DnsLoaded.WrongReplies.echo_refuted
  DnsLoaded.WrongReplies.never_enough_refuted
  DnsLoaded.WrongReplies.greedy_refuted
  DnsLoaded.WrongReplies.unasked_refuted
  DnsLoaded.WrongReports.own_zone_refuted
  DnsLoaded.WrongReturns.dropping_returns
  DnsLoaded.WrongReturns.endless_answer_refuted
  DnsLoaded.WrongReturns.panic_in_answer_refuted
  DnsLoaded.WrongReturns.endless_serve_refuted
  DnsLoaded.WrongReturns.panic_in_serve_refuted
  DnsLoaded.WrongServes.failing_refuted
  DnsLoaded.WrongServes.refusing_refuted
  DnsLoaded.WrongServes.talking_refuted
  DnsLoaded.WrongServes.bad_version_refuted
  DnsLoaded.WrongServes.unknown_opcode_refuted
  DnsLoaded.WrongStops.out_allowed
  DnsLoaded.WrongStops.buffer_allowed
  DnsLoaded.WrongStops.out_refuted
  DnsLoaded.WrongStops.buffer_refuted
  DnsLoaded.WrongStream.lost_refuted
  DnsLoaded.WrongStream.other_id_refuted
  DnsLoaded.WrongStream.part_taken_refuted
  DnsLoaded.WrongStream.more_taken_refuted
  DnsLoaded.WrongStream.waits_refuted
  DnsLoaded.WrongStream.out_full_refuted
  DnsLoaded.WrongStream.buffer_full_refuted
  DnsLoaded.WrongStream.endless_refuted
  DnsLoaded.WrongStream.panic_refuted
  DnsLoaded.WrongStream.missing_refuted
  DnsLoaded.WrongStream.not_asked_refuted
  DnsLoaded.WrongStream.misled_refuted
  DnsLoaded.WrongStream.other_zone_refuted
  DnsLoaded.WrongMissing.wildcard_refuted
  DnsLoaded.WrongTruncated.right_kept
  DnsLoaded.WrongTruncated.tc_clear_refuted
  DnsLoaded.WrongTruncated.error_not_told_refuted
  DnsLoaded.WrongTruncated.tc_set_refuted
  DnsLoaded.WrongTruncated.whole_refuted
  DnsLoaded.WrongTruncated.opt_refuted
  DnsLoaded.WrongTruncated.option_refuted
  DnsLoaded.WrongTruncated.silence_refuted
  DnsLoaded.WrongTruncated.endless_refuted
  DnsLoaded.WrongTruncated.panic_refuted
  DnsLoaded.WrongTruncated.whole_longer_refuted
  DnsLoaded.WrongTruncated.unasked_opt_longer_refuted

/-! The rate limit of the DNS server keeps its rules, on every table that is lawful, as arrays, vectors and slices are. Then wrong rate limits
that the statement refuses. -/

#rests_on_foundations
  DnsRate.engine_limitsReplies
  DnsResponderArena.array_lawful
  DnsResponderArena.vec_lawful
  DnsResponderArena.mutSlice_lawful
  DnsRate.Wrong.open_refuted
  DnsRate.Wrong.forgetting_refuted
  DnsRate.Wrong.lax_refuted
  DnsRate.Wrong.closed_refuted
  DnsRate.Wrong.unlimited_refuted
  DnsRate.Wrong.shared_refuted
  DnsRate.Wrong.bottomless_refuted
  DnsRate.Wrong.stopped_refuted
  DnsRate.Wrong.mute_refuted
  DnsRate.Wrong.talking_refuted
  DnsRate.Wrong.unasked_refuted
  DnsRate.Wrong.refusing_refuted
  DnsRate.Wrong.endless_refuted

/-! `Name::from_text` returns the name that a text spells, and wrong readers that the statement refuses. -/

#rests_on_foundations
  DnsName.Text.from_text
  DnsName.Text.Wrong.leaves_escapes
  DnsName.Text.Wrong.reverses_labels
  DnsName.Text.Wrong.drops_last
  DnsName.Text.Wrong.accepts_empty
  DnsName.Text.Wrong.refuses_dot
