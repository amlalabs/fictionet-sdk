import FictionetLayerTcp.Groups.Tcp_arrive_slow
import TcpLayer.Effect.Tcp.TakeWithMtu

/-! # `Tcp::arrive_slow`, the one place proofs read it

`Tcp.arrive_slow_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.arrive_slow`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::arrive_slow` as the translation writes it. -/
theorem Tcp.arrive_slow_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8))) (mtu : U32) :
    Tcp.arrive_slow memoryMemoryInst self now below mtu =
      ((do
      match below with
      | fictionet_interface_datagrams.Up.Upward u =>
        match u with
        | fictionet_interface_datagrams.Upward.Transport _ d =>
          let (dd, b) ←
            match d.delivery with
            | fictionet_interface_datagrams.DatagramDelivery.Unicast =>
              ok (fictionet_interface_datagrams.DatagramDelivery.Unicast, true)
            | fictionet_interface_datagrams.DatagramDelivery.Broadcast =>
              ok (fictionet_interface_datagrams.DatagramDelivery.Broadcast, false)
            | fictionet_interface_datagrams.DatagramDelivery.Multicast =>
              ok (fictionet_interface_datagrams.DatagramDelivery.Multicast, false)
          if b
          then
            let b1 ← destination_group d.endpoints
            if b1
            then
              let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
              ok (fictionet_core.layer.Arrival.Done, self1)
            else
              let network ← transport_network d.endpoints
              let syns ← source_syns d.source_class
              let i ← lift (d.traffic_class &&& 3#u8)
              let s ←
                fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
                  { d with delivery := dd }
              let (_, self1) ←
                Tcp.take_with_mtu memoryMemoryInst self network s syns (i = 3#u8) now
                  mtu
              ok (fictionet_core.layer.Arrival.Done, self1)
          else
            let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
            ok (fictionet_core.layer.Arrival.Done, self1)
        | fictionet_interface_datagrams.Upward.Error _ e =>
          let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
          let self2 ← Tcp.report memoryMemoryInst self1 e
          ok (fictionet_core.layer.Arrival.Done, self2)
      | fictionet_interface_datagrams.Up.ProbeDue _ _ =>
        let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
        ok (fictionet_core.layer.Arrival.Done, self1)
      ) : Result _) := rfl


end TcpEffect
