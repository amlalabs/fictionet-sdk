import FictionetLayerTcp.Groups.Tcp_arrive_slow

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
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8))) :
    Tcp.arrive_slow memoryMemoryInst self now below 0#u32 =
      ((do
      match below with
      | fictionet_interface_datagrams.Up.Upward u =>
        match u with
        | fictionet_interface_datagrams.Upward.Transport _ d =>
          let b ←
            fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
              d
          let network ←
            if b
            then
              do
              let (source, destination) ←
                fictionet_interface_datagrams.DatagramSharedASliceU8.ipv6_endpoints
                  d
              let i ← destination >>> 120#i32
              if i = 255#u128
              then ok none
              else
                ok (some (fictionet_proto_tcp.segment.Network.V6 source
                  destination))
            else
              do
              let (source, destination) ←
                fictionet_interface_datagrams.DatagramSharedASliceU8.ipv4_endpoints
                  d
              let i ← destination >>> 28#i32
              if (i != 14#u32) && (destination != core.num.U32.MAX)
              then
                ok (some (fictionet_proto_tcp.segment.Network.V4 source
                  destination))
              else ok none
          match network with
          | none =>
            let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
            ok (fictionet_core.layer.Arrival.Done, self1)
          | some network1 =>
            let (lc, b1) ←
              match d.link with
              | fictionet_interface_packets.LinkCast.Unicast =>
                ok (fictionet_interface_packets.LinkCast.Unicast, true)
              | fictionet_interface_packets.LinkCast.Multicast =>
                ok (fictionet_interface_packets.LinkCast.Multicast, false)
              | fictionet_interface_packets.LinkCast.Broadcast =>
                ok (fictionet_interface_packets.LinkCast.Broadcast, false)
            if (¬ d.directed_broadcast) && b1
            then
              let syns ←
                if d.source_directed_broadcast || d.source_anycast
                then ok Syns.Ignored
                else ok Syns.Taken
              let b2 ← ce_of network1 { d with link := lc }
              if b2
              then
                let s ←
                  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
                    { d with link := lc }
                let (_, self1) ←
                  Tcp.take_with_ce memoryMemoryInst self network1 s syns true now
                ok (fictionet_core.layer.Arrival.Done, self1)
              else
                let s ←
                  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
                    { d with link := lc }
                let (_, self1) ←
                  Tcp.take memoryMemoryInst self network1 s syns now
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
      ) : Result ((fictionet_core.layer.Arrival (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError) (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice Std.U8)))) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  cases below with
  | ProbeDue _ _ => rfl
  | Upward up =>
    cases up with
    | Error _ _ => rfl
    | Transport _ d =>
      simp only [Tcp.arrive_slow, Tcp.take_with_mtu, ↓reduceIte, Tcp.take_with_ce]
      apply congrArg (fun k => Std.bind _ k)
      funext ipv6
      apply congrArg (fun k => Std.bind _ k)
      funext network
      cases network with
      | none => rfl
      | some network =>
        apply congrArg (fun k => Std.bind _ k)
        funext link
        obtain ⟨cast, unicast⟩ := link
        simp only [uncurry_apply_pair]
        split
        · apply congrArg (fun k => Std.bind _ k)
          funext syns
          apply congrArg (fun k => Std.bind _ k)
          funext ce
          cases ce <;> rfl
        · rfl

end TcpEffect
