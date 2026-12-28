import RfcFormTcpReading
import RfcFormTcpCalls.PathAndReceive

/-! # The rule on path limits across one refusal -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- `PathLimitOk` across one event that is a lawful size refusal under every
reading of the log before it. -/
theorem pathLimitOk_snoc_read {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {Message : Type} {L : List (CallsEv Message)} {x : CallsEv Message}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg L cookies)
    (hx : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog L) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog L) x) :
    PathLimitOk cfgOf secret tolPpm cfg (L ++ [x]) cookies :=
  pathLimitOk_iff.mpr ((pathLimitOk_iff.mp h).snoc hx)

end TcpLayerSizeRefusal
