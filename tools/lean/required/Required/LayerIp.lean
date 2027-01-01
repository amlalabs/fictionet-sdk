import RestsOnFoundations
import IpHostErrorInFragmentsWitnesses
import IpHostTooLongWitnesses
import IpHostUnreachableWitnesses
import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Runs.SentTwice

/-! The release theorems of the library `layerIp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Whole.ErrorInFragmentsWitnesses.sound
  FictionetSpec.Ip.Host.Whole.ErrorInFragmentsWitnesses.not_dropped
  FictionetSpec.Ip.Host.Whole.TooLongWitnesses.too_long_offered4_refuted
  FictionetSpec.Ip.Host.Whole.TooLongWitnesses.too_long_offered6_refuted
  FictionetSpec.Ip.Host.Whole.UnreachableWitnesses.unreachable_leaves_router
  IpLayerTop.SentTwice.wholeExceptIds4_refuses_twice
  IpLayerTop.SentTwice.countedIds4_refuses_twice
