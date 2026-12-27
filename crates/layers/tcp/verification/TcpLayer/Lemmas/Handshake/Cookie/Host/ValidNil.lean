import RfcFormTcp

import RfcFormTcp.Theorems
/-!
# The empty protocol log meets the event rules

`ValidTraceUntimed` of the empty protocol log reads only the configuration
(segment sizes, the send window cap, the path limits), so it holds wherever
the rules hold of some log at the same network and agreement.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieHost

/-- The empty protocol log meets the event rules wherever some log does: its
rules read only the configuration. -/
theorem validNil_of_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (h : ValidTraceUntimed cfgOf secret net tolPpm a tr) :
    ValidTraceUntimed cfgOf secret net tolPpm a [] := by
  obtain ⟨_, h1, h2, h3, h4, h5, _, _, _, _, _⟩ := h
  refine ⟨by simp [ConnectionPortsOk], h1, h2,
    fun cap hc => ⟨by simp [sndState, withPrefix, withPrefixAux, SndState.init], (h3 cap hc).2⟩,
    h4, h5, trivial, fun _ hany => by simp [txs] at hany, fun hs => by simp [ourSyns, txs] at hs,
    ⟨fun n => by simp [acksSpent, withPrefix, withPrefixAux], fun pe hpe => by
      simp [withPrefix, withPrefixAux] at hpe⟩,
    fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩

end TcpLayerCookieHost
