import TcpProtoSpec.Core.RecvAction

/-! # The fifth check's lower edge in SYN-RECEIVED -/

namespace TcpProtoSpec

/-- In SYN-RECEIVED the fifth check reads SND.UNA itself. -/
theorem ackCheckUna_of_synReceived (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (received : phase a p = .synReceived) : ackCheckUna cfg a p = (sndState a p).una := by
  simp [ackCheckUna, received]

end TcpProtoSpec
