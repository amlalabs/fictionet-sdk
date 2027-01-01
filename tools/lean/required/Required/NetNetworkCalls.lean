import RestsOnFoundations
import NetProofs.Acceptance.NetworkCallsWrong
import NetProofs.Acceptance.NetworkCallsWrongEthernet
import NetProofs.Acceptance.NetworkCallsWrongUse
import NetProofs.Acceptance.RoutesPutWrong
import NetProofs.Top.NetworkCalls
import NetProofs.Top.RoutesPut

/-! The wrong calls that `NetAccept.NetworkCallsMeet` refuses, a run of the real ones, and the statement for the calls that
run, `NetAccept.NetworkCallsAreTheStacks`, with its six parts. Each theorem here rests on Lean's foundations alone
(`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.network_calls_are_the_stacks
  NetAccept.polls_meet
  NetAccept.lists_meet
  NetAccept.settings_meet
  NetAccept.interface_reads_meet
  NetAccept.addresses_meet_their_use
  NetAccept.neighbour_meets_its_use

#rests_on_foundations
  NetAccept.set_routes_runs
  NetAccept.set_routes_puts
  NetAccept.none_wait
  NetAccept.set_routes_returns

#rests_on_foundations
  NetAccept.NetworkWrong.idle_refuted
  NetAccept.NetworkWrong.never_refuted
  NetAccept.NetworkWrong.neverDelay_refuted
  NetAccept.NetworkWrong.sleeps_waits
  NetAccept.NetworkWrong.sleeps_refuted
  NetAccept.NetworkWrong.reads_refuted
  NetAccept.NetworkWrong.leavesFrame_refuted
  NetAccept.NetworkWrong.refuses_refuted
  NetAccept.NetworkWrong.cuts_refuted
  NetAccept.NetworkWrong.takesNoRoute_refuted
  NetAccept.NetworkWrong.blamesTheTable_refuted
  NetAccept.NetworkWrong.forgets_refuted
  NetAccept.NetworkWrong.denies_refuted
  NetAccept.NetworkWrong.deaf_refuted
  NetAccept.NetworkWrong.anyGroup_refuted
  NetAccept.NetworkWrong.sameList_refuted
  NetAccept.NetworkWrong.crowds_refuted
  NetAccept.NetworkWrong.late_refuted
  NetAccept.NetworkWrong.leavesRecord_refuted
  NetAccept.NetworkWrong.untold_refuted
  NetAccept.NetworkWrong.real_use
  NetAccept.NetworkWrong.refusesAll_refuted
  NetAccept.NetworkWrong.homeless_refuted
  NetAccept.NetworkWrong.squats_refuted
  NetAccept.NetworkWrong.deafTcp_refuted
  NetAccept.NetworkWrong.untested_refuted
  NetAccept.NetworkWrong.knowsNothing_refuted
  NetAccept.RoutesPutWrong.lost_segment_refused
  NetAccept.RoutesPutWrong.lost_keep_alive_refused
