import RestsOnFoundations
import NetProofs.Acceptance.NetworkCallsWrong
import NetProofs.Acceptance.NetworkCallsWrongEthernet
import NetProofs.Acceptance.NetworkCallsWrongUse

/-! The wrong calls that `NetAccept.NetworkCallsMeet` refuses, and a run of the real ones. Each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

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
