import RestsOnFoundations
import NetProofs.Top.WakeTime
import NetProofs.Acceptance.CloneHeaps
import NetProofs.Acceptance.HeapOfAllocator
import NetProofs.Acceptance.MessagesLost
import NetProofs.Lemmas.Calls.GrowAlike
import NetProofs.Acceptance.WakeTimeWithoutIp
import NetProofs.Acceptance.WakeTimeWithoutLink
import NetProofs.Acceptance.WakeTimeWrong
import NetProofs.Top.Calls.SetOf
import NetProofs.Top.NewNetwork
import NetProofs.Acceptance.NewNetworkWrongHeap
import NetProofs.Acceptance.NewNetworkWrongLent
import NetProofs.Acceptance.NewNetworkWrongMemory
import NetProofs.Acceptance.NewNetworkWrongRefusal
import NetProofs.Acceptance.NewNetworkWrongSet

/-! The release theorems of the library `net`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetAccept.wakes_are_in_time
  NetAccept.never_refuted
  NetAccept.late_refuted
  NetAccept.always_refuted
  NetAccept.withoutLink_refuted
  NetAccept.withoutIp_refuted

#rests_on_foundations
  NetClone.owned_net_clone
  NetClone.owned_net_copies
  NetCalls.grow_tcp_alike
  NetCalls.grow_udp_alike
  NetClone.counted_net_copies
  NetClone.global_net_copies
  NetClone.counted_alike
  NetClone.anew_alike
  NetClone.another_refuted

#rests_on_foundations
  NetCalls.owned_tcp_memory
  NetCalls.owned_udp_memory
  NetAccept.noHeap_grows
  NetAccept.noHeap_later

#rests_on_foundations
  NetAccept.new_network_is_as_asked
  NetAccept.atZero_refuted
  NetAccept.fixedLimit_refuted
  NetAccept.dropsHardware_refuted
  NetAccept.anyStation_refuted
  NetAccept.dropsCookies_refuted
  NetAccept.sharesSecret_refuted
  NetAccept.swapsSecrets_refuted
  NetAccept.anyMtu_refuted
  NetAccept.changesDevice_refuted
  NetAccept.blamesDevice_refuted
  NetAccept.blamesMemory_refuted
  NetAccept.refusesDevice_refuted
  NetAccept.refusesAll_refuted
  NetAccept.refusesAcquiring_refuted
  NetAccept.oneNumber_refuted
  NetAccept.swapsPlaces_refuted
  NetAccept.blamesLayout_refuted
  NetAccept.limitsFirst_refuted
  NetAccept.swapsBuffers_refuted
  NetAccept.acquiringForgets_refuted
  NetAccept.cookieForIsn_refuted
  NetAccept.forgetsNeighbours_refuted
  NetAccept.noRows_refuted
  NetAccept.shortBuffer_refuted
  NetAccept.forgetsRuns_refuted
  NetAccept.shortFlights_refuted
  NetAccept.asksFirst_refuted
  NetAccept.asksLater_refuted
  NetAccept.heapThat_keeps
  NetAccept.counted_grows
  NetAccept.counted_counts
  NetAccept.on_allocator_grows
  NetAccept.on_allocator_counts
  NetAccept.on_allocator_records
  NetAccept.recorded_records
  NetAccept.recorded_grows
  NetAccept.recorded_places
  NetAccept.recorded_grow
  NetAccept.recorded_give_back
  NetAccept.losses_are_refusals
  NetAccept.lost_without_refusal
  NetAccept.lost_on_another_request
  NetAccept.shut_grows
  NetAccept.fitsAtStart_refuted
  NetAccept.keepsFirst_refuted
  NetAccept.losesFirst_refuted
  NetAccept.givesLonger_refuted
  NetAccept.losesRowsBlock_refuted
  NetAccept.keepsNeighbours_refuted
  NetAccept.losesNeighbours_refuted
  NetAccept.blamesStack_refuted
  NetAccept.lent_keeps
  NetAccept.lent_lends
  NetAccept.oneShort_refuted
  NetAccept.oneOver_refuted
  NetAccept.skipsSize_refuted
  NetAccept.sizeFirst_refuted
  NetAccept.firstGroup_refuted
  NetAccept.firstSizes_refuted
  NetAccept.swapsCapacities_refuted
