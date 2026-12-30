import DnsEngine.Record.Resolver.OwnMemory
import DnsEngine.Top.Resolver.Answered
import DnsEngine.Top.Resolver.BuildReturns
import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Choice
import DnsEngine.Top.Resolver.ClosingRuns
import DnsEngine.Top.Resolver.DataRfc
import DnsEngine.Top.Resolver.Found
import DnsEngine.Top.Resolver.Idle
import DnsEngine.Top.Resolver.Lookup
import DnsEngine.Top.Resolver.Over
import DnsEngine.Top.Resolver.PlaceRfc
import DnsEngine.Top.Resolver.QueryWire
import DnsEngine.Top.Resolver.ReadMessage
import DnsEngine.Top.Resolver.Reply
import DnsEngine.Top.Resolver.RoundTrip
import DnsEngine.Top.Resolver.SendUdp
import DnsEngine.Top.Resolver.Wakes
import DnsEngine.Top.Resolver.Witness
import DnsEngine.Top.Resolver.Wrong.Answers
import DnsEngine.Top.Resolver.Wrong.Asks
import DnsEngine.Top.Resolver.Wrong.Closes
import DnsEngine.Top.Resolver.Wrong.Limits
import DnsEngine.Top.Resolver.Wrong.Places
import DnsEngine.Top.Resolver.Wrong.Replies
import DnsEngine.Top.Resolver.Wrong.Rounds
import DnsEngine.Top.Resolver.Wrong.Sends
import DnsEngine.Top.Resolver.Wrong.Wakes
import DnsEngine.Top.Resolver.WrongRuns
import DnsEngine.Top.Responder.Names
import RestsOnFoundations

/-! The release theorems about a DNS resolver, with a resolver that a program makes and runs, the wrong runs that `resolver_rfc`
refuses, the answers of `wake` that `wake_rfc` refuses, the one of `give` that `place_rfc` refuses, and the wrong resolvers that the statements about single functions refuse. Each rests on
Lean's foundations alone (`RestsOnFoundations`).

`resolver_rfc`, `place_rfc`, `data_rfc`, `now_rfc` and `wake_rfc` ask three things of a program: its memory is lawful (`MemoryLawful`), as slices, arrays and the memory
of `Builder::build` are; the names it asks for are valid (`NameOk`), as every `Name` it can have is; and its settings are ones that `build_in`
takes (`SettingsOk`, by `built_rfc`). -/

#rests_on_foundations
  DnsResolver.resolver_rfc
  DnsResolver.place_rfc
  DnsResolver.data_rfc
  DnsResolver.now_rfc
  DnsResolver.wake_rfc
  DnsResolver.build_in_returns
  DnsResolver.build_in_shaped
  DnsResolver.step_returns
  DnsResolver.take_below_returns
  DnsResolver.take_above_returns
  DnsResolver.give_returns
  DnsResolver.wake_returns
  DnsResolver.now_returns
  DnsResolver.sliceMemory_lawful
  DnsResolver.arrayMemory_lawful
  DnsResolver.owned_lawful
  DnsResponderNames.root_ok
  DnsResponderNames.from_text_ok
  DnsResponderNames.from_wire_ok
  DnsResponderNames.with_case_ok
  DnsResponderNames.clone_ok

/-! What single functions do, against the rules for them. -/

#rests_on_foundations
  DnsResolver.answered_rfc
  DnsResolver.built_rfc
  DnsResolver.close_rfc
  DnsResolver.found_rfc
  DnsResolver.lookup_rfc
  DnsResolver.mean_rfc
  DnsResolver.next_rfc
  DnsResolver.out_of_use_rfc
  DnsResolver.over_rfc
  DnsResolver.read_rfc
  DnsResolver.reply_rfc
  DnsResolver.udp_rfc
  DnsQueryWire.query_wire_rfc

#rests_on_foundations
  DnsResolver.Witness.kept
  DnsResolver.Witness.followed_ok
  DnsResolver.Witness.alias_as_result_refuted
  DnsResolver.Witness.early_failure_refuted
  DnsResolver.Witness.one_try_refuted
  DnsResolver.Witness.failed_server_again_refuted
  DnsResolver.Witness.past_deadline_refuted
  DnsResolver.Witness.others_first_refuted
  DnsResolver.Witness.endless_refuted
  DnsResolver.Witness.data_from_nowhere_refuted
  DnsResolver.Witness.second_result_refuted
  DnsResolver.Witness.sends_ok
  DnsResolver.Witness.no_draw_refuted
  DnsResolver.Witness.low_port_refuted
  DnsResolver.Witness.other_address_refuted
  DnsResolver.Witness.other_port_refuted
  DnsResolver.Witness.other_host_port_refuted
  DnsResolver.Witness.other_id_refuted
  DnsResolver.Witness.other_question_refuted
  DnsResolver.Witness.loop_refuted
  DnsResolver.Witness.aborted_ok
  DnsResolver.Witness.early_close_refuted
  DnsResolver.Witness.unsent_close_refuted
  DnsResolver.Witness.cut_short_close_refuted
  DnsResolver.Witness.udp_after_close_refuted
  DnsResolver.Witness.old_abort_refuted
  DnsResolver.Witness.second_close_refuted
  DnsResolver.Witness.gone_close_refuted

/-! Each wrong resolver runs the translated function and changes one thing of what it does. -/

#rests_on_foundations
  DnsResolver.Wrong.any_id_refuted
  DnsResolver.Wrong.other_type_refuted
  DnsResolver.Wrong.transfer_refuted
  DnsResolver.Wrong.any_least_refuted
  DnsResolver.Wrong.any_first_refuted
  DnsResolver.Wrong.in_use_refuted
  DnsResolver.Wrong.uncounted_refuted
  DnsResolver.Wrong.absent_refuted
  DnsResolver.Wrong.over_udp_refuted
  DnsResolver.Wrong.without_edns_refuted
  DnsResolver.Wrong.kept_server_refuted
  DnsResolver.Wrong.from_opening_refuted
  DnsResolver.Wrong.anew_refuted
  DnsResolver.Wrong.any_port_refuted
  DnsResolver.Wrong.excluded_port_refuted
  DnsResolver.Wrong.no_wait_refuted
  DnsResolver.Wrong.never_refuted
  DnsResolver.Wrong.always_now_refuted
  DnsResolver.Wrong.hasty_refuted
