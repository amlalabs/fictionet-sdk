import IpLayer.Top.Form.Groups
import RfcFormIpHost.State

/-! An IGMP or MLD message leaves in one frame, so it counts as one message owed. -/

open Aeneas Aeneas.Std
open IpLayerTop FictionetSpec.Ip Host.Whole

set_option autoImplicit false

namespace IpLayerMulticast

theorem igmpPacket_ends (kind : Igmp2Kind) (src dst group : U32) (hop : List UInt8) :
    endsMessage ⟨hop, igmpPacket kind src dst group, 0⟩ = true := by
  simp [endsMessage, igmpPacket, withChecksum, overwrite, byteAt, v4MF]

theorem mldPacket_ends (kind : Mld2RecordType) (src group : U128) (hop : List UInt8) :
    endsMessage ⟨hop, mldPacket kind src group, 0⟩ = true := by
  simp [endsMessage, mldPacket, byteAt, v6NextHeader]

end IpLayerMulticast
