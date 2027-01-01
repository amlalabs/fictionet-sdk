import IpLayer.Top.HeaderHop6

/-! # What the host asks of an IPv6 send: its protocol, its addresses, and an address the host sends from -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {view : IpAdmissionView}

/-- `rq` goes from `sa` to `da`, which both may stand in a packet, has no options of an IPv4 header, and names
no extension header as its protocol. `loopback` is the
host's setting. -/
structure Arguments6 (loopback : Bool) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (sa da : Std.Array U8 16#usize) :
    Prop where
  source : rq.source = .V6 sa
  destination : rq.destination = .V6 da
  bare : rq.options.len = 0#u8
  p0 : rq.protocol.val ≠ 0
  p43 : rq.protocol.val ≠ 43
  p44 : rq.protocol.val ≠ 44
  p46 : rq.protocol.val ≠ 46
  p50 : rq.protocol.val ≠ 50
  p51 : rq.protocol.val ≠ 51
  p59 : rq.protocol.val ≠ 59
  p60 : rq.protocol.val ≠ 60
  d0 : (core.num.U128.from_be_bytes da).val ≠ 0
  d1 : (core.num.U128.from_be_bytes da).val ≠ 1
  multicast : ¬ ((core.num.U128.from_be_bytes da).val / 2 ^ 120 = 255 ∧
    (((core.num.U128.from_be_bytes da).val / 2 ^ 112) % 16 = 0 ∨
      (((core.num.U128.from_be_bytes da).val / 2 ^ 112) % 16 = 1 ∧ loopback = false)))
  s1 : (core.num.U128.from_be_bytes sa).val ≠ 1
  unicast : (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255

/-- The host sends `rq` from `source`: from `::` in address initialization, else from an address it holds or takes in. -/
def SendsFrom6 (view : IpAdmissionView) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U128) : Prop :=
  source = 0#u128 ∧ initialization6 rq destination = ok true ∨ source ≠ 0#u128 ∧ view.sends6 source = true

end IpLayerTop
