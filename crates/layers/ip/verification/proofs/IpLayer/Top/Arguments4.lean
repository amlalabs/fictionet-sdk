import IpLayer.Effect.Initialization4
import IpLayer.Top.Admission.NextHop4

/-! # What the host asks of an IPv4 send: its addresses, its time to live, and an address the host sends from -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

/-- `rq` goes from `sa` to `da`, which a host may send to, and may be forwarded. `hopLimit` is the host's setting. -/
structure Arguments4 (hopLimit : U8) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (sa da : Std.Array U8 4#usize) :
    Prop where
  source : rq.source = .V4 sa
  destination : rq.destination = .V4 da
  lives : rq.hop_limit.getD hopLimit ≠ 0#u8
  defined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0
  outside : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127

/-- The host sends `rq` from `source` to `destination`: from `0.0.0.0` to every host in address initialization, else from an address
it holds or takes in. -/
def SendsFrom4 (view : IpAdmissionView) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U32) : Prop :=
  source = 0#u32 ∧ rq.initializing = true ∧ rq.protocol = UDP ∧ destination = core.num.U32.MAX ∨
    source.val / 2 ^ 24 ≠ 0 ∧ view.sends4 source = true

end IpLayerTop
