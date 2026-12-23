import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Configure6.Answers
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import IpLayer.Top.HostAddresses
import IpLayer.Top.Multicast.CallAnswers
import IpLayer.Top.OptionBounds

/-! # The IP layer's proofs

The top theorem, `IpLayerTop.ip_meets_rfc`: the translated `Ip` meets
`rfc/ip`'s `Whole.whole` in the call form. The proofs are under `IpLayer/`, in
the six directories `Record/`, `Effect/`, `Inv/`, `Lemmas/`, `Step/` and
`Top/`. -/
