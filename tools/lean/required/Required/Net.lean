import RestsOnFoundations
import NetProofs.Top.Top
import NetProofs.Top.Concrete
import NetProofs.Top.WakeTime
import NetProofs.Acceptance.WakeTimeWithoutIp
import NetProofs.Acceptance.WakeTimeWithoutLink
import NetProofs.Acceptance.WakeTimeWrong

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
