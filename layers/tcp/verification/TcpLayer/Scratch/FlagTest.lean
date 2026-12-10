import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Cookie.NoRebuilt
open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv
set_option autoImplicit false
example (inc : Inc Msg) (L : List (Entry Msg)) (cfg : EndpointConfig)
    (h : NoPendingEndpointObligations cfg inc.agreed (entries inc.log ++ L) inc.start.isReopened
      (inc.own.any Ev.isRebuilt)) :
    NoPendingEndpointObligations cfg (TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).agreed
      (entries inc.log ++ L) (TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).start.isReopened
      ((TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).own.any Ev.isRebuilt) := by
  refine TcpProtoSpec.NoPendingEndpointObligations.cookie_eq h ?_
  simp [TcpLayerTopFrame.Inc.appendOwn, List.any_append, TcpLayerCookie.any_isRebuilt_map_entry]
example (inc : Inc Msg) (L : List (Entry Msg)) (cfg : EndpointConfig)
    (h : NoPendingEndpointObligations cfg inc.agreed (entries inc.log ++ L) inc.start.isReopened
      (inc.own.any Ev.isRebuilt)) :
    NoPendingEndpointObligations cfg (TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).agreed
      (entries inc.log ++ L) (TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).start.isReopened
      ((TcpLayerTopFrame.Inc.appendOwn inc (L.map Ev.entry)).own.any Ev.isRebuilt) := by
  exact_flag h
