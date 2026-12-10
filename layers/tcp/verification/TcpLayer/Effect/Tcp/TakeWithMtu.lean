import FictionetLayerTcp.Groups.Tcp_take_general_with_mtu

/-! # `Tcp::take_with_mtu`, the one place proofs read it

`take_with_mtu` takes a segment with the route MTU `mtu`. With `mtu = 0` it
is `take_with_ce`. Otherwise a segment of at least the fixed header with SYN
set, or shorter, goes to `take_general_with_mtu`. A non-SYN segment goes to
`take_with_ce` while this host has sent no cookie (`cookie_sent_at` is
`none`) or when its flags are not ACK without RST; an ACK without RST after a
cookie goes to `take_general_with_mtu` when CE-marked and to
`take_unmarked_with_mtu` otherwise, so a cookie confirmation gets the route
MSS.

`Tcp.take_with_mtu_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.take_with_mtu`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take_with_mtu` as the translation writes it. -/
theorem Tcp.take_with_mtu_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns) (ce : Bool) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.take_with_mtu memoryMemoryInst self network bytes syns ce now mtu =
      ((do
      if mtu = 0#u32
      then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
      else
        let i := Slice.len bytes
        if i >= fictionet_proto_tcp.segment.FIXED_LEN
        then
          let i1 ← Slice.index_usize bytes 13#usize
          let i2 ← lift (i1 &&& arrive.SYN)
          if i2 = 0#u8
          then
            let b := core.option.Option.is_none self.cookie_sent_at
            if b
            then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
            else
              let i3 ← lift (arrive.ACK ||| arrive.RST)
              let i4 ← lift (i1 &&& i3)
              if i4 != arrive.ACK
              then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
              else
                if ce
                then
                  Tcp.take_general_with_mtu memoryMemoryInst self network bytes
                    syns ce now mtu
                else
                  Tcp.take_unmarked_with_mtu memoryMemoryInst self network bytes
                    syns now mtu
          else
            Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns ce
              now mtu
        else
          Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns ce now
            mtu
      ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  unfold fictionet_layer_tcp.Tcp.take_with_mtu; rfl

end TcpEffect
