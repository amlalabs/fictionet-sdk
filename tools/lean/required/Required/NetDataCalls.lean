import RestsOnFoundations
import NetProofs.Top.DataCalls
import NetProofs.Top.ReadsThrough
import NetProofs.Acceptance.DataCallsWrong

/-! The release theorems on the calls of `net` that move data, and the wrong calls they refuse. Each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.data_calls_are_the_stacks
  NetAccept.reads_through_are_the_same
  NetAccept.keepsDatagram_refuted
  NetAccept.hidesSender_refuted
  NetAccept.queuesNothing_refuted
  NetAccept.keepsOctets_refuted
  NetAccept.blankBuffer_refuted
  NetAccept.neverEnds_refuted
  NetAccept.allSent_refuted
  NetAccept.portLost_refuted
  NetAccept.swallows_refuted
  NetAccept.stuck_refuted
