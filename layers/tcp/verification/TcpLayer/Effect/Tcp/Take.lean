import TcpLayer.Effect.Tcp.TakeUnmarkedWithMtu

/-! # `Tcp::take`, the one place proofs read it

`take` is `take_unmarked_with_mtu` with no route MTU (`mtu = 0`), so every
fallback goes to the general path with the existing lookup. `Tcp.take_eq_unmarked` states that and is
the only proof that unfolds `fictionet_layer_tcp.Tcp.take`; `Tcp.take_eq`
writes the call out, read from `Tcp.take_unmarked_with_mtu_eq`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take` is `take_unmarked_with_mtu` with route MTU 0. -/
theorem Tcp.take_eq_unmarked
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.take memoryMemoryInst self network bytes syns now =
      fictionet_layer_tcp.Tcp.take_unmarked_with_mtu memoryMemoryInst self network bytes syns now 0#u32 := by
  unfold fictionet_layer_tcp.Tcp.take; rfl

/-- `Tcp::take` written out: `take_unmarked_with_mtu` with every `mtu = 0` test taken. -/
theorem Tcp.take_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (now : Std.U64) :
  fictionet_layer_tcp.Tcp.take memoryMemoryInst self network bytes syns now =
    ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      let i := Slice.len bytes
      if i >= 20#usize
      then
        let w0 ← be32 bytes 0#usize
        let i1 ← w0 >>> 16#i32
        let source_port ← lift (UScalar.cast .U16 i1)
        let i2 ← lift (w0 &&& 65535#u32)
        let destination_port ← lift (UScalar.cast .U16 i2)
        let seq_wire ← be32 bytes 4#usize
        let ack_wire ← be32 bytes 8#usize
        let w3 ← be32 bytes 12#usize
        let i3 ← w3 >>> 28#i32
        let data_offset ← lift (UScalar.cast .Usize i3)
        let i4 ← w3 >>> 16#i32
        let i5 ← lift (i4 &&& 255#u32)
        let flags ← lift (UScalar.cast .U8 i5)
        let i6 ← lift (w3 &&& 65535#u32)
        let window ← lift (UScalar.cast .U16 i6)
        let w4 ← be32 bytes 16#usize
        let header_len ← data_offset * 4#usize
        let i7 := Slice.len bytes
        let i8 ← lift (arrive.SYN ||| arrive.RST)
        let i9 ← lift (i8 ||| arrive.FIN)
        let i10 ← lift (i9 ||| arrive.URG)
        let i11 ← lift (i10 ||| arrive.ECE)
        let i12 ← lift (i11 ||| arrive.CWR)
        let i13 ← lift (i12 ||| arrive.ACK)
        let i14 ← lift (flags &&& i13)
        if (((data_offset = 5#usize) || (data_offset = 8#usize)) && (header_len <=
          i7)) && (i14 = arrive.ACK)
        then
          let o ←
            Tcp.find_filed memoryMemoryInst self1 network source_port
              destination_port
          match o with
          | none =>
            Tcp.take_scanned memoryMemoryInst self1 network bytes syns source_port
              destination_port seq_wire ack_wire w3 w4 data_offset header_len flags
              window now1 0#u32
          | some «at» =>
            let (o1, self2) ←
              Tcp.take_fast memoryMemoryInst self1 «at» bytes seq_wire ack_wire
                w3 w4 data_offset header_len flags window now1
            match o1 with
            | none =>
              Tcp.take_general_looked memoryMemoryInst self2 network bytes syns
                false now1 0#u32 (Lookup.Found «at»)
            | some taken => ok (taken, self2)
        else
          Tcp.take_general_looked memoryMemoryInst self1 network bytes syns false
            now1 0#u32 Lookup.Unlooked
      else
        Tcp.take_general_looked memoryMemoryInst self1 network bytes syns false
          now1 0#u32 Lookup.Unlooked
    ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := by
  rw [Tcp.take_eq_unmarked, Tcp.take_unmarked_with_mtu_eq]
  rfl

end TcpEffect
