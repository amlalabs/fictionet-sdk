import LinkLayer.Effect.Discovery.AllRouters
import LinkLayer.Lemmas.Arp.HintCoherence
import LinkLayer.Lemmas.Arp.HintCoherenceNd
import LinkLayer.Top.Nd.Bridge
import LinkLayer.Top.Nd.AssignedSource
import LinkLayer.Top.Address4
import LinkLayer.Top.Address6
import LinkLayer.Top.Constants
import LinkLayer.Top.Hardware
import LinkLayer.Top.Solicited

/-! # The link layer's proofs

The top theorem, `LinkLayerNdBridge.link_meets_rfc`: `Link<Arrays>` meets
`rfc/link`'s `Link.Calls.rfc`. The proofs are under `LinkLayer/`, in the six
directories `Record/`, `Effect/`, `Inv/`, `Lemmas/`, `Step/` and `Top/`. -/
