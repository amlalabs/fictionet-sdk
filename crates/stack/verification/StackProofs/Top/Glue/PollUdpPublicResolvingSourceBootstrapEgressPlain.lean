import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressDeferred
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmitNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendNative

/-! # The chosen datagram of a table that holds some queued from 0.0.0.0

Any row may be chosen, and its first entry may be any datagram. `BootstrapUdpPrepared`
is the case that it was queued from 0.0.0.0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
def BootstrapUdpTracked.datagram (t : BootstrapUdpTracked) : Udp.Datagram :=
  ⟨t.occ.srcPort.val, t.occ.dstPort.val, octs t.occ.payload⟩

/-- Native `prepare` at `now` on `u` took `t`, the first entry of its row, and answered
`unit`: the SEND from 0.0.0.0 to 255.255.255.255, marked as address acquisition. Only a
datagram whose permission stands gets here. -/
structure BootstrapUdpPrepared (mem : memory.Memory UM U P Rows Addr) (entries : List BootstrapUdpTracked)
    (u ready : UdpState) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (t : BootstrapUdpTracked) : Prop where
  queued : t ∈ entries
  head : t.pos = 0
  chosen : ready.chosen = t.occ.slot
  may : t.MayGo mem u
  len : unit.len.val = 8 + t.occ.payload.length
  source : unit.requested.source = bootstrapUdpZero
  destination : unit.requested.destination = .V4 t.occ.remote
  protocol : unit.requested.protocol = PROTOCOL
  tos : unit.requested.tos = 0#u8
  hop : unit.requested.hop_limit = t.occ.hop
  df : unit.requested.df_mode = t.occ.df
  initializing : unit.requested.initializing = true

/-- Whose datagram `prepare` took: a record's, or one queued otherwise. -/
def BootstrapUdpTaken (mem : memory.Memory UM U P Rows Addr) (entries : List BootstrapUdpTracked)
    (u ready : UdpState) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop :=
  (∃ t, BootstrapUdpPrepared mem entries u ready unit t) ∨
    unit.requested.initializing = false ∧ ∀ t ∈ entries, t.occ.slot = ready.chosen → t.pos ≠ 0

end StackGlue.Poll
