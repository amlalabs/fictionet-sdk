import RestsOnFoundations
import StackProofs.Acceptance.ControlArrivalsWrong
import StackProofs.Acceptance.ControlFramesWrong

/-! The records of ICMP messages that `StackAccept.ControlRun` refuses: what arrived and what goes out. Each theorem rests on
Lean's foundations alone (`RestsOnFoundations`). They are apart from `Required.StackWrong`, as the two have names in common. -/

#rests_on_foundations
  StackAccept.ipsec_dropped_refuted
  StackAccept.unrecognized_dropped_refuted
  StackAccept.unrecognized_untold_refuted
  StackAccept.dropped_not_told
  StackAccept.interface_local_refuted
  StackAccept.padded_refuted
  StackAccept.group_echo_refuted
  StackAccept.fragment_keeps_live_reassemblies
  StackAccept.newer_given_up_refuted
  StackAccept.given_up_with_a_free_place_refuted

#rests_on_foundations
  StackAccept.dropped_refuted
  StackAccept.errorsInside_refuted
  StackAccept.sendsErrorTwice_refuted
  StackAccept.invented_refuted
  StackAccept.ignored_refuted
  StackAccept.swapped_refuted
  StackAccept.foreignSource_refuted
  StackAccept.answersByWrongHop_refuted
  StackAccept.wrongTos_refuted
  StackAccept.garbled_refuted
