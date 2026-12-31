import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Configure6.Answers
import IpLayer.Top.Given.Chosen
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Same
import IpLayer.Top.Given.Split
import IpLayer.Top.HostAddresses
import IpLayer.Top.Multicast.CallAnswers
import IpLayer.Top.OptionBounds
import IpLayer.Top.OverPaddedReport
import IpLayer.Top.Unreported6
import IpLayer.Top.WrongHeader6

/-! # The IP layer's proofs

The top theorem, `IpLayerTop.ip_meets_rfc`: the translated `Ip` meets
`rfc/ip`'s host in the call form, the IPv4 Identifications by the counters' rule
(`Whole.wholeExceptIds4`). The proofs are under `IpLayer/`, in
the six directories `Record/`, `Effect/`, `Inv/`, `Lemmas/`, `Step/` and
`Top/`. -/
