import RestsOnFoundations
import NetProofs.Top.Top
import NetProofs.Top.Concrete
import NetProofs.Top.WakeTime
import NetProofs.Acceptance.WakeTimeWithoutIp
import NetProofs.Acceptance.WakeTimeWithoutLink
import NetProofs.Acceptance.WakeTimeWrong
import NetProofs.Top.NewNetwork
import NetProofs.Acceptance.NewNetworkWrongMemory
import NetProofs.Acceptance.NewNetworkWrongSet

/-! The release theorems of the library `net`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetTop.net_meets_rfc
  NetTop.net_on_time
  NetTop.net_meets_rfc_open
  NetTop.net_on_time_open
  NetTop.net_meets_rfc_open_borrowed
  NetTop.net_on_time_open_borrowed
  NetTop.net_meets_rfc_open_vec
  NetTop.net_on_time_open_vec

#rests_on_foundations
  NetAccept.wakes_are_in_time
  NetAccept.never_refuted
  NetAccept.late_refuted
  NetAccept.always_refuted
  NetAccept.withoutLink_refuted
  NetAccept.withoutIp_refuted

#rests_on_foundations
  NetAccept.new_network_is_as_asked
  NetAccept.atZero_refuted
  NetAccept.anyPorts_refuted
  NetAccept.fixedLimit_refuted
  NetAccept.dropsHardware_refuted
  NetAccept.anyStation_refuted
  NetAccept.dropsCookies_refuted
  NetAccept.sharesSecret_refuted
  NetAccept.ownKey_refuted
  NetAccept.swapsSecrets_refuted
  NetAccept.anyMtu_refuted
  NetAccept.changesDevice_refuted
  NetAccept.blamesDevice_refuted
  NetAccept.blamesPorts_refuted
  NetAccept.refusesDevice_refuted
  NetAccept.refusesAll_refuted
  NetAccept.refusesAcquiring_refuted
  NetAccept.oneNumber_refuted
  NetAccept.swapsCapacities_refuted
  NetAccept.blamesLayout_refuted
  NetAccept.limitsFirst_refuted
  NetAccept.swapsBuffers_refuted
  NetAccept.acquiringForgets_refuted
  NetAccept.cookieForIsn_refuted
  NetAccept.noRows_refuted
  NetAccept.shortBuffer_refuted
  NetAccept.shortFlights_refuted
