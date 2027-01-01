import RouterProofs.Top.Connect
import RouterProofs.Top.BridgeTable
import RouterProofs.Top.BridgePlaces
import RouterProofs.Top.BridgePlacesPollWork
import RouterProofs.Top.BridgePollInv
import RouterProofs.Top.BridgePollReach
import RouterProofs.Top.BridgePollSettle
import RouterProofs.Top.GlueNonPoll
import RouterProofs.Top.GluePlaces
import RouterProofs.Top.GluePlacesFrameWork
import RouterProofs.Top.GlueSettle
import RouterProofs.Top.GluePollBounds

/-! # Final end-to-end assembly of `RouterAccept.Answers`

Connects all top-level totality, reachable-invariant, work-bound, and
quiet-poll settling bridges into a parameter-free proof of
`RouterAccept.Answers` at the exact `RouterAccept.stepsOf` and
`RouterAccept.roundsOf` bounds. -/

open Aeneas.Std fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

private theorem placesSettleLinkContract :
    PlacesSettleLinkContract PlacesTimersSettled where
  unanswered_none := placesSettleExtraLinkContract.unanswered_none
  unanswered_some := placesSettleExtraLinkContract.unanswered_some
  link_unblocked := placesSettleExtraLinkContract.link_unblocked
  link_advance := placesSettleExtraLinkContract.link_advance
  link_header := placesSettleExtraLinkContract.link_header
  link_wrap := placesSettleExtraLinkContract.link_wrap
  link_want := placesSettleExtraLinkContract.link_want
  link_deferred := placesSettleExtraLinkContract.link_deferred
  link_prepare_none := placesSettleExtraLinkContract.link_prepare_none
  link_prepare_some := placesSettleExtraLinkContract.link_prepare_some
  link_emit := placesSettleExtraLinkContract.link_emit

/-- With devices and a rule whose calls return, every call of the router does,
and it comes to rest. -/
theorem router_answers {D R Ports Routes Slots : Type} {MTU : Usize}
    {portRoom : room.Room Ports (Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {portsIn : Ports → List (Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    {driver : fictionet_stack.device.Device D} {rule : rules.Rule R} (slots : Slots)
    (working : Working driver) (replying : Replying rule)
    (ports : Keeps portRoom portsIn) (routes : Keeps routeRoom routesIn)
    (places : Keeps slotRoom slotsIn) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      (stepsOf (slotsIn slots).length MTU.val)
      (routeStepsOf (slotsIn slots).length MTU.val)
      (roundsOf (slotsIn slots).length) := by
  let hRec := recordingTableContract ports routes
  let hPlaces := pollPlacesContract_of_measures placesPollMeasures
  let hSimple := simplePlacesContract driver
  let hPollWork := placesPollWorkContract (Ports := Ports) (Routes := Routes) driver
  exact router_answers_connected_default driver portRoom routeRoom slotRoom
    portsIn routesIn slotsIn slots rule ports hRec
    (uncountedTotality_pollReachInv driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule ports routes places replying working hSimple hPlaces)
    (reachableInv_pollReachInv driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule ports routes places replying working hPlaces
      (nonPollBasePreserves driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule ports routes places))
    (remainingStepBounds_pollReachInv driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule
      placesPortNewCost_le placesSetIpAddrsCost_le
      placesFrameWorkContract_wrap_want_le
      placesPollWorkContract_budget_le_tight
      placesFrameWorkContract_arrive_v4_le
      placesFrameWorkContract_arrive_v6_le
      placesFrameWorkContract_arrive_done_le
      placesFrameWorkContract_arrive_b_le
      ports routes places replying working hSimple hPollWork hPlaces
      placesPollMeasures_unanswered_le hRec placesFrameWorkContract)
    (quietPollSettled_pollReachInv driver portRoom routeRoom slotRoom
      portsIn slotsIn slots rule ports places hRec placesSettleLinkContract)

end RouterProofs.Top
