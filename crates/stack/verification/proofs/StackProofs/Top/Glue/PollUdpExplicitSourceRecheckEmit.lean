import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow
import UdpLayer.Top.NamedSource

/-! # A UDP datagram from a named source, through native `prepare` and `emit`

At the head of the row `prepare` selects, the datagram goes when it fits and a
check held its source, or its source is the interface's own address: the SEND
names exactly the caller's source, and `emit` writes the datagram from it and
takes the entry off its queue. An unchecked entry whose source is the
interface's goes without any check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitUdpEmit

/-- The SEND `prepare` asks IP for `occ`: from the source its caller named. -/
structure ExplicitUdpHeader (occ : ExplicitUdpOccurrence)
    (header : fictionet_core.layer.Header Rd) : Prop where
  len : header.len.val = 8 + occ.payload.length
  source : header.requested.source = occ.source
  destination : header.requested.destination = occ.remote
  tos : header.requested.tos = 0#u8
  hop : header.requested.hop_limit = occ.hop
  df : header.requested.df_mode = occ.df
  initializing : header.requested.initializing = false

end ExplicitUdpEmit

end StackGlue.Poll
