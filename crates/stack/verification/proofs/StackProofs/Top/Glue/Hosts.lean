import StackProofs.Top.Driven.States

/-! # The two transports as the stack's upper

A socket set answers the stack with its TCP and its UDP layer, and keeps entries of its own beside them.
`hosts` is what it does to the two layers alone. The proofs of a frame's delivery go through it: the set's
calls do to its layers what `hosts` does (`SocketDispatch`, `SocketUdpArrival`), and `hosts` does what core's
`Pair` of the two layers does (`TransportDispatch`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackDriven (Transports)

set_option autoImplicit false

namespace StackGlue

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- A record goes to the layer its protocol names, and to neither when it names no other. -/
def hosts.arrive (self : Transports T X B G C O U P D A) (now : U64)
    (above : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    Result (Option (layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))) ×
      Transports T X B G C O U P D A) := do
  let number ← fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol above
  if number = fictionet_layer_tcp.PROTOCOL then
    let (answer, t) ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      tcp self.tcp now above
    match answer with
    | .Refused why => ok (some (.Refused why), { self with tcp := t })
    | _ => ok (none, { self with tcp := t })
  else if number = fictionet_layer_udp.PROTOCOL then
    let (answer, u) ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      udp self.udp now above
    match answer with
    | .Refused why => ok (some (.Refused why), { self with udp := u })
    | _ => ok (none, { self with udp := u })
  else ok (some (.Neither above), self)

def hosts.unblocked (self : Transports T X B G C O U P D A) : Result (Transports T X B G C O U P D A) := do
  let t ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked tcp self.tcp
  let u ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked udp self.udp
  ok { tcp := t, udp := u }

def hosts.failed_v6 (self : Transports T X B G C O U P D A) (now : U64) (hop : U128) :
    Result (Transports T X B G C O U P D A) := do
  let t ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 tcp self.tcp now hop
  let u ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 udp self.udp now hop
  ok { tcp := t, udp := u }

/-- TCP's path lesson, or UDP's when TCP has none. -/
def hosts.too_big_taken (self : Transports T X B G C O U P D A) :
    Result (Option fictionet_interface_datagrams.TooBig × Transports T X B G C O U P D A) := do
  let (lesson, t) ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned tcp self.tcp
  match lesson with
  | none =>
    let (lesson, u) ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned udp self.udp
    ok (lesson, { tcp := t, udp := u })
  | some _ => ok (lesson, { self with tcp := t })

/-- A frame's delivery never pulls, so `pull` does nothing here. -/
abbrev hosts : Upper (Transports T X B G C O U P D A) where
  arrive := hosts.arrive tcp udp
  unblocked := hosts.unblocked tcp udp
  failed_v6 := hosts.failed_v6 tcp udp
  too_big_taken := hosts.too_big_taken tcp udp
  pull := fun s _ => ok s

end StackGlue
