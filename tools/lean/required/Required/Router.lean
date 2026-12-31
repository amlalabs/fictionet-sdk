import RestsOnFoundations
import RouterAcceptance
import RouterAcceptance.Planted.Asks

/-! The release theorem of the router (`RouterAccept.router_answers`), the allowed runs checked
against `RouterAccept.Contained`, and the planted wrong routers that `RouterAccept.Answers` and
`RouterAccept.Contained` refuse. Each rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  RouterAccept.router_answers

#rests_on_foundations
  RouterAccept.Planted.passes
  RouterAccept.Planted.tells
  RouterAccept.Planted.waitsAfterOtherMacNa_contained

#rests_on_foundations
  RouterAccept.Planted.loops_refused
  RouterAccept.Planted.anySteps_refused
  RouterAccept.Planted.neverRests_refused
  RouterAccept.Planted.otherPort_refused
  RouterAccept.Planted.stolenPacket_refused
  RouterAccept.Planted.oldRoute_refused
  RouterAccept.Planted.errorAboutError_refused
  RouterAccept.Planted.unasked_refused
  RouterAccept.Planted.handedTwice_refused
  RouterAccept.Planted.answersTwice_refused
  RouterAccept.Planted.unlimited_refused
  RouterAccept.Planted.sendsBack_refused
  RouterAccept.Planted.wrongOption_refused
  RouterAccept.Planted.offRoute_refused
  RouterAccept.Planted.holds_refused
  RouterAccept.Planted.asksForEver_refused
  RouterAccept.Planted.reportsAtOnce_refused
  RouterAccept.Planted.reportsLate_refused
  RouterAccept.Planted.failsBadChecksum_refused
  RouterAccept.Planted.failsOwnProbe_refused
  RouterAccept.Planted.solicitsFromTentative_refused
  RouterAccept.Planted.solicitsFromAnycast_refused
  RouterAccept.Planted.waitsAfterAllNodesConflict_refused
  RouterAccept.Planted.waitsAfterAllRoutersConflict_refused
  RouterAccept.Planted.waitsAfterSolicitedNodeConflict_refused
  RouterAccept.Planted.waitsWithoutProbe_refused
