import FictionetLayerTcp.Groups.ring_Ring_copy_into_free

/-! # `Tcp::take_scanned`, the one place proofs read it

The scan (`find_for`) for a segment no filed row holds, then the header-predicted
branch on the row it names, which is then filed; with no row, or when the predicted
branch declines, `take_general` (route MTU `mtu = 0`) or `take_general_with_mtu`.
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
  (syns : Syns) (source_port : Std.U16) (destination_port : Std.U16)
  (seq_wire : Std.U32) (ack_wire : Std.U32) (w3 : Std.U32) (w4 : Std.U32)
  (data_offset : Std.Usize) (header_len : Std.Usize) (flags : Std.U8)
  (window : Std.U16) (now : Std.U64) (mtu : Std.U32) :
  fictionet_layer_tcp.Tcp.take_scanned memoryMemoryInst self network bytes syns source_port destination_port seq_wire ack_wire w3 w4 data_offset header_len flags window now mtu =
    ((do
      let o ←
        Tcp.find_for memoryMemoryInst self network source_port destination_port
      match o with
      | none =>
        if mtu = 0#u32
        then Tcp.take_general memoryMemoryInst self network bytes syns false now
        else
          Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns false
            now mtu
      | some «at» =>
        let (o1, self1) ←
          Tcp.take_fast memoryMemoryInst self «at» bytes seq_wire ack_wire w3 w4
            data_offset header_len flags window now
        match o1 with
        | none =>
          if mtu = 0#u32
          then Tcp.take_general memoryMemoryInst self1 network bytes syns false now
          else
            Tcp.take_general_with_mtu memoryMemoryInst self1 network bytes syns
              false now mtu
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
            let i ← flow_of destination_port source_port
            let self2 ← Tcp.file memoryMemoryInst self1 «at» i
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
  (syns : Syns) (source_port : Std.U16) (destination_port : Std.U16)
  (seq_wire : Std.U32) (ack_wire : Std.U32) (w3 : Std.U32) (w4 : Std.U32)
  (data_offset : Std.Usize) (header_len : Std.Usize) (flags : Std.U8)
  (window : Std.U16) (now : Std.U64) :
  fictionet_layer_tcp.Tcp.take_scanned memoryMemoryInst self network bytes syns source_port destination_port seq_wire ack_wire w3 w4 data_offset header_len flags window now 0#u32 =
    ((do
      let o ←
        Tcp.find_for memoryMemoryInst self network source_port destination_port
      match o with
      | none =>
        Tcp.take_general memoryMemoryInst self network bytes syns false now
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
            let i ← flow_of destination_port source_port
            let self2 ← Tcp.file memoryMemoryInst self1 «at» i
            ok (taken, self2)
          else ok (taken, self1)
    ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := by
  rw [Tcp.take_scanned_mtu_eq]
  rfl

end TcpEffect
