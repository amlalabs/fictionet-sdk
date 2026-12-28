import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedOctets
import LinkLayer.Top.Written
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetFrame
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth

/-! # The source of a TCP frame the stack writes itself -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-- The plan has room for the Ethernet header, and the frame for the packet. -/
structure EthPlanFits (plan : tx.EthPlan) : Prop where
  header : 14 ≤ plan.hdr_len.val
  packet : plan.hdr_len.val ≤ plan.total.val
  frame : plan.total.val ≤ plan.frame_len.val

end StackGlue.Poll
