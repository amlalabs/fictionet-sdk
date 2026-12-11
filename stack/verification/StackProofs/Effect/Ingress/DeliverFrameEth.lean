import FictionetStack.Groups.Stack_deliver_short_eth_loop

/-! # DeliverFrameEth readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_frame_eth_eq
  {U : Type _} (UpperInst : Upper U) (self : Stack R MB) (upper : U)
  (frame : Slice Std.U8) :

  Stack.deliver_frame_eth UpperInst self upper frame =
    ((do
      let i := Slice.len frame
      if i >= fictionet_layer_link.MIN_FRAME
      then
        let i1 := Slice.len frame
        if i1 <= 1996#usize
        then
          let i2 := Slice.len frame
          let i3 ←
            fictionet_layer_link.Link.impl.receive_limit
              fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
              self.link
          if i2 <= i3
          then
            let i4 ← Slice.index_usize frame 12#usize
            let i5 ← Slice.index_usize frame 13#usize
            let i6 ← Slice.index_usize frame 0#usize
            let i7 ← lift (i6 &&& 1#u8)
            let i8 ← Array.index_usize self.link.address 0#usize
            let i9 ← Slice.index_usize frame 1#usize
            let i10 ← Array.index_usize self.link.address 1#usize
            let i11 ← Slice.index_usize frame 2#usize
            let i12 ← Array.index_usize self.link.address 2#usize
            let i13 ← Slice.index_usize frame 3#usize
            let i14 ← Array.index_usize self.link.address 3#usize
            let i15 ← Slice.index_usize frame 4#usize
            let i16 ← Array.index_usize self.link.address 4#usize
            let i17 ← Slice.index_usize frame 5#usize
            let i18 ← Array.index_usize self.link.address 5#usize
            if ((((((((i4 = 8#u8) && (i5 = 0#u8)) && (i7 = 0#u8)) && (i6 = i8)) &&
              (i9 = i10)) && (i11 = i12)) && (i13 = i14)) && (i15 = i16)) && (i17 =
              i18)
            then
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) frame
                  { start := fictionet_layer_link.HEADER }
              let (o, i19, upper1) ←
                deliver_ip_packet UpperInst self.ip upper self.last_now
                  (fictionet_interface_packets.ToIp.Packet
                  (fictionet_interface_packets.IpInput.Ipv4 s
                  fictionet_interface_packets.LinkCast.Unicast))
              match o with
              | none => ok ({ self with ip := i19 }, upper1)
              | some why =>
                let l ←
                  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
                    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                    self.link self.last_now why
                ok ({ self with link := l, ip := i19 }, upper1)
            else Stack.deliver_frame_slow UpperInst self upper frame
          else Stack.deliver_frame_slow UpperInst self upper frame
        else Stack.deliver_frame_slow UpperInst self upper frame
      else Stack.deliver_frame_slow UpperInst self upper frame
    ) : Result (Stack R MB × U)) := rfl

end StackEffect
