import RfcFormTcp

namespace StackAccept

open TcpProtoSpec

/-- The SYN transmissions on the connection's record. -/
def recordedSyns {Message : Type} (log : List (Ev Message)) : List Tx :=
  (txs (proj (entries log))).filter (·.seg.isSyn)

end StackAccept
