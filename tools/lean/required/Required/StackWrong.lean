import RestsOnFoundations
import StackProofs.Acceptance.LateWrong
import StackProofs.Acceptance.EchoWrong
import StackProofs.Acceptance.BegunBroadcast
import StackProofs.Acceptance.WrongAckInside
import StackProofs.Acceptance.WrongAfterR2
import StackProofs.Acceptance.ProbeWrongAfterR2
import StackProofs.Acceptance.LinkHandsNoFailure
import StackProofs.Acceptance.Met.Answered
import StackProofs.Acceptance.Met.Control
import StackProofs.Acceptance.Met.DatagramSizes
import StackProofs.Acceptance.Met.FirstHop
import StackProofs.Acceptance.Met.Kept
import StackProofs.Acceptance.Met.LeftAnswers
import StackProofs.Acceptance.Met.Logs
import StackProofs.Acceptance.Met.Opening
import StackProofs.Acceptance.Met.Read
import StackProofs.Acceptance.Met.Resets
import StackProofs.Acceptance.Met.Router6
import StackProofs.Acceptance.Met.Sends
import StackProofs.Acceptance.Met.Tcp
import StackProofs.Acceptance.Met.UdpClose
import StackProofs.Acceptance.Met.Unsent
import StackProofs.Acceptance.OnePairRight
import StackProofs.Acceptance.OnePairRun.Causeless
import StackProofs.Acceptance.OnePairRun.Frozen
import StackProofs.Acceptance.OnePairRun.Receives
import StackProofs.Acceptance.OnePairRun.RedialHost
import StackProofs.Acceptance.OnePairWrong
import StackProofs.Acceptance.WrongRefusedListener
import StackProofs.Acceptance.WrongTakenBack
import StackProofs.Acceptance.WrongTcpSizes
import StackProofs.Acceptance.FixedMemory
import StackProofs.Acceptance.SendsWhatFits
import StackProofs.Acceptance.WrongBackOff
import StackProofs.Acceptance.WrongWake
import StackProofs.Acceptance.WrongData
import StackProofs.Acceptance.WrongDatagramSizes
import StackProofs.Acceptance.WrongCrossed
import StackProofs.Acceptance.WrongFirstHop
import StackProofs.Acceptance.WrongLeftAnswers
import StackProofs.Acceptance.WrongSendRefused
import StackProofs.Acceptance.WrongEcho
import StackProofs.Acceptance.WrongKept
import StackProofs.Acceptance.WrongForgetful
import StackProofs.Acceptance.WrongAsksOnce
import StackProofs.Acceptance.WrongSource
import StackProofs.Acceptance.WrongSynLeft
import StackProofs.Acceptance.WrongArpLeft
import StackProofs.Acceptance.WrongLifetime
import StackProofs.Acceptance.WrongListen
import StackProofs.Acceptance.WrongListenerEnds.Refused
import StackProofs.Acceptance.WrongListeners
import StackProofs.Acceptance.WrongLost
import StackProofs.Acceptance.WrongGateway
import StackProofs.Acceptance.WrongHiddenOpen
import StackProofs.Acceptance.WrongHop6
import StackProofs.Acceptance.WrongInside
import StackProofs.Acceptance.WrongInsideSize
import StackProofs.Top.Accept.RestOnLink
import StackProofs.Acceptance.WrongJumboFragment
import StackProofs.Acceptance.WrongOldRoute
import StackProofs.Acceptance.WrongOption
import StackProofs.Acceptance.WrongQuestions
import StackProofs.Acceptance.WrongReads
import StackProofs.Acceptance.WrongRedial
import StackProofs.Acceptance.WrongRedirect
import StackProofs.Acceptance.WrongRefusal
import StackProofs.Acceptance.WrongRoutes
import StackProofs.Acceptance.WrongSilentHosts
import StackProofs.Acceptance.WrongSocket
import StackProofs.Acceptance.WrongTaught
import StackProofs.Acceptance.WrongUnit
import StackProofs.Acceptance.WrongUnreachable
import StackProofs.Acceptance.WrongUdpAnswer
import StackProofs.Acceptance.WrongUdpClose
import StackProofs.Acceptance.WrongUdpSizes
import StackProofs.Acceptance.WrongUnsent
import StackProofs.Acceptance.WrongUntold
import StackProofs.Acceptance.WrongWay
import StackProofs.Top.Accept.PassedOverRuns
import StackProofs.Top.Accept.ReadRefusedRuns

/-! The wrong stacks that `StackAccept.MeetsRfc`, the statement on the whole stack, refuses, and the right runs that its
clauses let pass; the last ones are for `StackAccept.OnePair.PairDelivers`, the statement on one connection between two hosts, for
`StackAccept.SendsWhatFits`, and for `StackAccept.PlacesKept`, which no statement uses yet. That the stack itself meets the
statement (`StackAccept.ProgramMeetsRfc`) is proved in `StackProofs.Top.Accept.Final` (`StackAccept.programMeetsRfc`). Each theorem here
rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  StackAccept.real_use
  StackAccept.right_answers
  StackAccept.waits_without_room
  StackAccept.right_with_one_kept
  StackAccept.blames_answers
  StackAccept.right_station
  StackAccept.replies_far
  StackAccept.first_excused
  StackAccept.room_no_reason
  StackAccept.room_no_reason_for_syn
  StackAccept.aborted_refused_wrongly
  StackAccept.right_unreachable
  StackAccept.right_unsent
  StackAccept.held_in_time
  StackAccept.after_r2
  StackAccept.lost_waits
  StackAccept.backedOff_waits
  StackAccept.replies_across
  StackAccept.no_routers
  StackAccept.routers
  StackAccept.swapped_joins
  StackAccept.swappedRoute_taken
  StackAccept.swappedPath_taken
  StackAccept.swappedUdp_joins
  StackAccept.swappedUdp_taken
  StackAccept.right_segments
  StackAccept.right_answered
  StackAccept.MadeAsAsked.keeps_memory
  StackAccept.MadeAsAsked.no_place
  StackAccept.now_every
  StackAccept.now_one
  StackAccept.rest_goes_on
  StackAccept.ack_came_inside

#rests_on_foundations
  StackAccept.refusesEvery_refuted
  StackAccept.other_memory_refuted
  StackAccept.refuses_every_tcp_opening_refuted
  StackAccept.memory_taken_away_refuted
  StackAccept.refused_opens_nothing
  StackAccept.refused_listener_leaves_nothing
  StackAccept.ListenerEnds.listenerEnds_refuted
  StackAccept.ListenerEnds.reclaimed_refuted
  StackAccept.refused_accept_keeps_listening
  StackAccept.left_listening_refuted
  StackAccept.refused_router_refuted
  StackAccept.readsZeros_refuted
  StackAccept.readsNone_refuted
  StackAccept.tookNone_refuted
  StackAccept.tookEverything_refuted
  StackAccept.queuedEvery_refuted
  StackAccept.closesEvery_refuted
  StackAccept.other_socket_refuted
  StackAccept.other_queues_refuted
  StackAccept.own_size_refuted
  StackAccept.small_refuses
  StackAccept.small_waits_refuted
  StackAccept.taken_away_refuted
  StackAccept.refuses_every_opening_refuted
  StackAccept.closes_another_refuted
  StackAccept.hidden_close_refuted
  StackAccept.closed_another_refuted
  StackAccept.sent_more_refuted
  StackAccept.took_second_refuted
  StackAccept.gives_up_after_taught_refuted
  StackAccept.held_after_taught_refuted
  StackAccept.taught_keeps_other_holds
  StackAccept.taught_keeps_others
  StackAccept.other_datagram_unsent_refuted
  StackAccept.other_unsent_error_refuted
  StackAccept.silent_unsent_refuted
  StackAccept.other_reason_refuted
  StackAccept.link_hands_no_failure
  StackAccept.ip_gets_no_advice
  StackAccept.jumbo_fragment_dropped_refuted
  StackAccept.refusesGroups_refuted
  StackAccept.alwaysNow_refuted
  StackAccept.aMicroLater_refuted
  StackAccept.answersForAll_refuted
  StackAccept.keepsData_refuted
  StackAccept.blames_refuted
  StackAccept.drops_refuted
  StackAccept.losesOne_refuted
  StackAccept.answersTwice_refuted
  StackAccept.swaps_refuted
  StackAccept.invents_refuted
  StackAccept.fromNinth_refuted
  StackAccept.answersEight_refuted
  StackAccept.garbles_refuted
  StackAccept.givesTos_refuted
  StackAccept.wrongHop_refuted
  StackAccept.wrong_station_after
  StackAccept.WrongRoutes.one_default_right
  StackAccept.WrongRoutes.dropped_default_refuted
  StackAccept.WrongRoutes.dropped_default6_refuted
  StackAccept.WrongRoutes.shorter_prefix_refuted
  StackAccept.WrongRoutes.later_default_refuted
  StackAccept.WrongRoutes.wrong_order_refuted
  StackAccept.WrongRoutes.wrong_router_refuted
  StackAccept.WrongRoutes.invented_router_refuted
  StackAccept.right_router
  StackAccept.wrongHop6_refuted
  StackAccept.second_default_refuted
  StackAccept.lateHop6_refuted
  StackAccept.asksEight_refuted
  StackAccept.byOldRoute_refuted
  StackAccept.hidesGroups_refuted
  StackAccept.hidesAddresses_refuted
  StackAccept.alwaysListens_refuted
  StackAccept.refusesListen_refuted
  StackAccept.forgetsNagle_refuted
  StackAccept.neverWakes_refuted
  StackAccept.ignoresReset_refuted
  StackAccept.dropsData_refuted
  StackAccept.oneSyn_refuted_by_a_second_dial
  StackAccept.given_up_at_the_old_limit_refuted
  StackAccept.staleRefusal_refuted
  StackAccept.neverSends_refuted
  StackAccept.stopsAt_refuted
  StackAccept.wrongSource_refuted
  StackAccept.leavesSyn_refuted
  StackAccept.LeavesArp.stands
  StackAccept.LeavesArp.refuted
  StackAccept.oneSyn_refuted
  StackAccept.lateForEver_refuted
  StackAccept.asksTooMuch_refuted
  StackAccept.saysNothing_refuted
  StackAccept.wrongCode_refuted
  StackAccept.quotesLess_refuted
  StackAccept.garblesQuote_refuted
  StackAccept.tellsEight_refuted
  StackAccept.asNine_refuted
  StackAccept.twice_refuted
  StackAccept.swapsErrors_refuted
  StackAccept.keepsLong_refuted
  StackAccept.neverOverrides_refuted
  StackAccept.stopsAtEveryEcho_refuted
  StackAccept.neverResends_refuted
  StackAccept.waitsForR2_refuted
  StackAccept.lost_silent_refuted
  StackAccept.expired_refuted
  StackAccept.backedOff_refuted
  StackAccept.outlivesR2_refuted
  StackAccept.onlyPutsOff_refuted
  StackAccept.crossedUnanswered_refuted
  StackAccept.neverNamesATime_refuted
  StackAccept.text_waits
  StackAccept.stalled_stands
  StackAccept.lost_stands
  StackAccept.held_stands
  StackAccept.keeps_stands
  StackAccept.probePutOff_stands
  StackAccept.expiresAgain_stands
  StackAccept.outlives_stands
  StackAccept.putOff_stands
  StackAccept.putsOff_stands
  StackAccept.crossed_stands
  StackAccept.backedOff_stands
  StackAccept.silent_stands
  StackAccept.expired_stands
  StackAccept.untold_refuted
  StackAccept.by_broadcast_refuted
  StackAccept.silent_refuted
  StackAccept.loses_refuted
  StackAccept.passes_by_refuted
  StackAccept.leaves_refuted
  StackAccept.early_refusal_refuted
  StackAccept.large_refusal_refuted
  StackAccept.inside_refusal_refuted
  StackAccept.kept_refuted
  StackAccept.waits_for_hop
  StackAccept.far_source_refuted
  StackAccept.zero_source_refuted
  StackAccept.WrongInside.comes_back
  StackAccept.WrongInside.lost_refused
  StackAccept.WrongInside.changed_refused
  StackAccept.WrongInside.unsent_refused
  StackAccept.WrongInside.twice_refused
  StackAccept.WrongInside.other_reassembly_refused
  StackAccept.WrongInside.on_link_refused
  StackAccept.WrongInside.link_sized_refuted
  StackAccept.WrongSizes.udp_lets_it_go
  StackAccept.WrongSizes.in_parts_refuted
  StackAccept.WrongSizes.too_long_refuted
  StackAccept.WrongSizes.silent_refuted
  StackAccept.WrongSizes.made_up_refuted
  StackAccept.WrongSizes.other_length_refuted
  StackAccept.WrongSizes.whole_mtu_refuted
  StackAccept.WrongInside.rest_follows_on_link
  StackGlue.Poll.PublicReached.rest_follows_on_link
  StackAccept.router_wrong
  StackAccept.every_wrong
  StackAccept.rest_wrong
  StackAccept.none_before
  StackAccept.first_wrong
  StackAccept.hidden_behind_ack_refuted
  StackAccept.swappedRoute_refuted
  StackAccept.swappedPath_refuted
  StackAccept.swappedUdp_refuted
  StackAccept.without_way_refuted
  StackAccept.fewer_refuted
  StackAccept.deaf_refuted
  StackAccept.unfinished_refuted
  StackAccept.left_closed_refuted
  StackAccept.left_closed_run
  StackAccept.turned_down_refuted
  StackAccept.kept_on_full_refuted
  StackAccept.place_left_empty_refuted
  StackAccept.later_first_refuted
  StackAccept.later_first_run
  StackAccept.spare_place_refuted
  StackAccept.one_left_open_refuted
  StackAccept.state_wrong_cases
  StackAccept.listens_run
  StackAccept.established_run

#rests_on_foundations
  StackAccept.OnePair.joined
  StackAccept.OnePair.streams
  StackAccept.OnePair.lost_and_again
  StackAccept.OnePair.refuses
  StackAccept.OnePair.wrongOctets_refuted
  StackAccept.OnePair.causeless_refused
  StackAccept.OnePair.frozen_refused
  StackAccept.OnePair.redial_moves
  StackAccept.OnePair.wide_refused
  StackAccept.OnePair.waiting_refused

#rests_on_foundations
  StackGlue.Poll.spoiled_unit_refuted

#rests_on_foundations
  StackAccept.takes_other_refuted

#rests_on_foundations
  StackAccept.Forgetful.forgetful_refuted
  StackAccept.Forgetful.pushed_out
  StackAccept.Forgetful.once_late
  StackAccept.Forgetful.forever_late
  StackAccept.Forgetful.failed_excuses_nothing
