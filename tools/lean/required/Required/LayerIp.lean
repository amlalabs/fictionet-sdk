import RestsOnFoundations
import IpHostUnreachableWitnesses
import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Runs.SentTwice

/-! The release theorems of the library `layerIp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Whole.UnreachableWitnesses.unreachable_leaves_router
  IpLayerTop.SentTwice.wholeExceptIds4_refuses_twice
  IpLayerTop.SentTwice.countedIds4_refuses_twice
