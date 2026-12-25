import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollUdpRetainedBundlePull

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The queued occurrence can survive any native pull or give one separate
wildcard refusal. Every later pull then uses the ordinary retained state. -/
inductive ColdWildcardPulledState (mem : memory.Memory UM U P Rows Addr)
    (cfg : Cfg) (facts : Udp.Host.Facts) (n : Usize)
    (occ : ColdWildcardOccurrence) (wcLog : List ColdWildcardEvent) :
    UdpState → List RetainedUdpEvent → List UdpPullHistoryItem → Bool → Prop where
  | queued {u l h q tagged pos phase}
      (state : ColdWildcardTableState mem cfg facts n u l h q tagged occ pos phase wcLog)
      (phaseReady : phase = .unchecked ∨ phase = .syncedHeld)
      (idle : u.send_error = none) :
      ColdWildcardPulledState mem cfg facts n occ wcLog u l h false
  | refused {u l h q tagged}
      (state : RetainedUdpBundleState mem cfg facts n u l h q tagged) :
      ColdWildcardPulledState mem cfg facts n occ wcLog u l h true

end StackGlue.Poll
