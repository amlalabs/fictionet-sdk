import FictionetLayerTcp.Groups.Tcp_take_fast_ack_state

/-! # `Tcp::take_scanned`, the one place proofs read it

The scan (`find_for`) for a segment no filed row holds, then the header-predicted
branch on the row it names, which is then filed; with no row, or when the predicted
branch declines, the general path carries the existing lookup and route MTU. It
reads the header words again from `bytes`, which `take` checked.

`Tcp.take_scanned_mtu_eq` states the call as the translation writes it;
`Tcp.take_scanned_eq` is its form at `mtu = 0`, the one `take` makes. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take_scanned` as the translation writes it. -/
theorem Tcp.take_scanned_mtu_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (now : Std.U64) (mtu : Std.U32) :
  fictionet_layer_tcp.Tcp.take_scanned memoryMemoryInst self network bytes syns now mtu =
    ((do
      let w0 ← be32 bytes 0#usize
      let i ← w0 >>> 16#i32
      let source_port ← lift (UScalar.cast .U16 i)
      let i1 ← lift (w0 &&& 65535#u32)
      let destination_port ← lift (UScalar.cast .U16 i1)
      let seq_wire ← be32 bytes 4#usize
      let ack_wire ← be32 bytes 8#usize
      let w3 ← be32 bytes 12#usize
      let i2 ← w3 >>> 28#i32
      let data_offset ← lift (UScalar.cast .Usize i2)
      let i3 ← w3 >>> 16#i32
      let i4 ← lift (i3 &&& 255#u32)
      let flags ← lift (UScalar.cast .U8 i4)
      let i5 ← lift (w3 &&& 65535#u32)
      let window ← lift (UScalar.cast .U16 i5)
      let w4 ← be32 bytes 16#usize
      let header_len ← data_offset * 4#usize
      let o ←
        Tcp.find_for memoryMemoryInst self network source_port destination_port
      match o with
      | none =>
        Tcp.take_general_looked memoryMemoryInst self network bytes syns false now
          mtu Lookup.Missing
      | some «at» =>
        let (o1, self1) ←
          Tcp.take_fast memoryMemoryInst self «at» bytes seq_wire ack_wire w3 w4
            data_offset header_len flags window now
        match o1 with
        | none =>
          Tcp.take_general_looked memoryMemoryInst self1 network bytes syns false
            now mtu (Lookup.Found «at»)
        | some taken =>
          let b ←
            match taken with
            | Arrived.Untaken => ok false
            | Arrived.Dropped => ok false
            | Arrived.Ignored => ok false
            | Arrived.Row _ => ok true
            | Arrived.Closed => ok false
            | Arrived.Cookie => ok false
          if b
          then
            let i6 ← flow_of destination_port source_port
            let self2 ← Tcp.file memoryMemoryInst self1 «at» i6
            ok (taken, self2)
          else ok (taken, self1)
    ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := rfl

/-- `Tcp::take_scanned` at route MTU 0. -/
theorem Tcp.take_scanned_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (now : Std.U64) :
  fictionet_layer_tcp.Tcp.take_scanned memoryMemoryInst self network bytes syns now 0#u32 =
    ((do
      let w0 ← be32 bytes 0#usize
      let i ← w0 >>> 16#i32
      let source_port ← lift (UScalar.cast .U16 i)
      let i1 ← lift (w0 &&& 65535#u32)
      let destination_port ← lift (UScalar.cast .U16 i1)
      let seq_wire ← be32 bytes 4#usize
      let ack_wire ← be32 bytes 8#usize
      let w3 ← be32 bytes 12#usize
      let i2 ← w3 >>> 28#i32
      let data_offset ← lift (UScalar.cast .Usize i2)
      let i3 ← w3 >>> 16#i32
      let i4 ← lift (i3 &&& 255#u32)
      let flags ← lift (UScalar.cast .U8 i4)
      let i5 ← lift (w3 &&& 65535#u32)
      let window ← lift (UScalar.cast .U16 i5)
      let w4 ← be32 bytes 16#usize
      let header_len ← data_offset * 4#usize
      let o ←
        Tcp.find_for memoryMemoryInst self network source_port destination_port
      match o with
      | none =>
        Tcp.take_general_looked memoryMemoryInst self network bytes syns false now
          0#u32 Lookup.Missing
      | some «at» =>
        let (o1, self1) ←
          Tcp.take_fast memoryMemoryInst self «at» bytes seq_wire ack_wire w3 w4
            data_offset header_len flags window now
        match o1 with
        | none =>
          Tcp.take_general_looked memoryMemoryInst self1 network bytes syns false
            now 0#u32 (Lookup.Found «at»)
        | some taken =>
          let b ←
            match taken with
            | Arrived.Untaken => ok false
            | Arrived.Dropped => ok false
            | Arrived.Ignored => ok false
            | Arrived.Row _ => ok true
            | Arrived.Closed => ok false
            | Arrived.Cookie => ok false
          if b
          then
            let i6 ← flow_of destination_port source_port
            let self2 ← Tcp.file memoryMemoryInst self1 «at» i6
            ok (taken, self2)
          else ok (taken, self1)
    ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := by
  rw [Tcp.take_scanned_mtu_eq]

end TcpEffect
