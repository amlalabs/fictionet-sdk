module

public import FictionetStack.Groups.Stack_deliver_short_eth_loop

@[expose] public section

/-! # DeliverFrameIp readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_frame_ip_eq
  {U : Type _} (UpperInst : Upper U) (self : Stack R MB) (upper : U)
  (frame : Slice Std.U8) :

  Stack.deliver_frame_ip UpperInst self upper frame =
    ((do
      let b ← core.slice.Slice.is_empty frame
      if b
      then ok (self, upper)
      else
        let i := Slice.len frame
        let i1 ←
          fictionet_layer_link.Link.impl.receive_limit
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            self.link
        if i <= i1
        then
          let i2 ← Slice.index_usize frame 0#usize
          let ver ← i2 >>> 4#i32
          if ver = 4#u8
          then
            let (o, i3, upper1) ←
              deliver_ip_packet UpperInst self.ip upper self.last_now
                (fictionet_interface_packets.ToIp.Packet
                (fictionet_interface_packets.IpInput.Ipv4 frame
                fictionet_interface_packets.LinkCast.Unicast))
            match o with
            | none => ok ({ self with ip := i3 }, upper1)
            | some why =>
              let l ←
                fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
                  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                  self.link self.last_now why
              ok ({ self with link := l, ip := i3 }, upper1)
          else
            if ver = 6#u8
            then Stack.deliver_frame_slow UpperInst self upper frame
            else ok (self, upper)
        else ok (self, upper)
    ) : Result (Stack R MB × U)) := rfl

end StackEffect
