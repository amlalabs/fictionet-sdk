import FictionetStack.Groups.Stack_deliver_short_eth_loop

/-! # DeliverFrame readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_frame_eq
  {U : Type _} (UpperInst : Upper U) (self : Stack R MB) (upper : U)
  (frame : Slice Std.U8) :

  Stack.deliver_frame UpperInst self upper frame =
    ((do
      let (m, b) ←
        match self.link.medium with
        | fictionet_layer_link.Medium.Ethernet =>
          ok (fictionet_layer_link.Medium.Ethernet, true)
        | fictionet_layer_link.Medium.Ip =>
          ok (fictionet_layer_link.Medium.Ip, false)
      if b
      then
        let b1 ← is_complete_short_eth frame
        if b1
        then
          Stack.deliver_short_eth UpperInst
            { self with link := { self.link with medium := m } } upper frame
        else
          let (a, link) ←
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
              fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
              { self.link with medium := m } self.last_now { bytes := frame }
          let (upper1, link1, ip) ←
            match a with
            | fictionet_core.layer.Arrival.Done =>
              do
              let upper2 ← UpperInst.link_resolved upper
              ok (upper2, link, self.ip)
            | fictionet_core.layer.Arrival.Up packet =>
              do
              let (o, ip1, upper2) ←
                deliver_ip_packet UpperInst self.ip upper self.last_now packet
              let l ←
                match o with
                | none => ok link
                | some why =>
                  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
                    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                    link self.last_now why
              ok (upper2, l, ip1)
            | fictionet_core.layer.Arrival.Held =>
              do
              let (link2, ip1, upper2) ←
                Stack.deliver_held UpperInst link self.ip upper self.last_now
              ok (upper2, link2, ip1)
            | fictionet_core.layer.Arrival.Refused _ => ok (upper, link, self.ip)
          let self1 ←
            if link1.owed_up_len > 0#usize
            then Stack.drain_link_up { self with link := link1, ip }
            else ok { self with link := link1, ip }
          let self2 ← Stack.sync_link_due self1
          ok (self2, upper1)
      else
        let (a, link) ←
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            { self.link with medium := m } self.last_now { bytes := frame }
        let (upper1, link1, ip) ←
          match a with
          | fictionet_core.layer.Arrival.Done =>
            do
            let upper2 ← UpperInst.link_resolved upper
            ok (upper2, link, self.ip)
          | fictionet_core.layer.Arrival.Up packet =>
            do
            let (o, ip1, upper2) ←
              deliver_ip_packet UpperInst self.ip upper self.last_now packet
            let l ←
              match o with
              | none => ok link
              | some why =>
                fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
                  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                  link self.last_now why
            ok (upper2, l, ip1)
          | fictionet_core.layer.Arrival.Held =>
            do
            let (link2, ip1, upper2) ←
              Stack.deliver_held UpperInst link self.ip upper self.last_now
            ok (upper2, link2, ip1)
          | fictionet_core.layer.Arrival.Refused _ => ok (upper, link, self.ip)
        let self1 ←
          if link1.owed_up_len > 0#usize
          then Stack.drain_link_up { self with link := link1, ip }
          else ok { self with link := link1, ip }
        let self2 ← Stack.sync_link_due self1
        ok (self2, upper1)
    ) : Result (Stack R MB × U)) := rfl

end StackEffect
