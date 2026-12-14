import TcpProtoSpec.Endpoint.Mandatory
import TcpProtoSpec.Endpoint.RecommendedSignals
import TcpProtoSpec.Endpoint.RecommendedTimers

namespace TcpProtoSpec

variable {Message : Type}

/-- A log that follows the MUST rules (`EndpointTrace`), the protocol
spec's SHOULD rules (`TcpProtoSpec.RecommendedTrace`), and the
recommended endpoint rules above. -/
def EndpointRecommended {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  EndpointTrace cfgOf secret net tolPpm cfg a tr reopened ∧
  RecommendedTrace cfgOf secret net tolPpm a (proj tr) ∧
  cfg.Recommended ∧ R2LongOk a tr ∧ TimerManagedOk cfg.rto a tr ∧
  SenderSwsOk (cfgOf secret) cfg net a tr ∧ ReceiverSwsOk (cfgOf secret) cfg net a tr ∧
  ProbeTimingOk cfg a tr ∧
  ProbeTimingEffOk cfg a tr ∧
  KeepAliveEmptyOk cfg a tr ∧ DeliveryReportOk cfg a tr ∧ FastRetransmitUsedOk a tr ∧
  IdleRestartOk cfg.rto a tr ∧ TimeWaitReuseOk ((cfgOf secret).mmsSAtOpen net.version) a tr reopened ∧ QuietTimeOk tr ∧
  EcnNoIncreaseOk a tr ∧ IpFieldsRecommendedOk cfg tr ∧ IcmpRecommendedOk cfg a tr ∧
  MssFromSmallestMtuOk net tr ∧ ErrorReportsOffOk cfg tr

end TcpProtoSpec
