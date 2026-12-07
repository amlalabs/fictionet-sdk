import FictionetLayerTcp.Groups.Tcp_take_owed

/-! # `Tcp::write_reset`, the one place proofs read it

Writes the first reset owed into `out`, 20 octets (or 32 with `TSopt`).

`Tcp.write_reset_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.write_reset`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::write_reset` as the translation writes it. -/
theorem Tcp.write_reset_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (out : Slice Std.U8) :
    fictionet_layer_tcp.Tcp.write_reset memoryMemoryInst self out =
      ((do
      let (owed, self1) ← Tcp.take_owed memoryMemoryInst self
      let options ← fictionet_proto_tcp.segment.Summary.absent
      let (options1, header_len) ←
        if owed.ts_present
        then
          do
          let header_len1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
          ok
            ({
               options
                 with
                 timestamps := (some { value := owed.ts_val, echo := owed.ts_ecr })
             }, header_len1)
        else ok (options, fictionet_proto_tcp.segment.FIXED_LEN)
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (_, out1) ←
        fictionet_proto_tcp.segment.write owed.ends.network
          {
            source_port := owed.ends.local_port,
            destination_port := owed.ends.remote_port,
            sequence := owed.seq,
            acknowledgment := owed.ack,
            flags := owed.flags,
            window := 0#u16,
            urgent := 0#u16,
            options := options1
          } s header_len out
      ok (self1, out1)
      ) : Result ((Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) × (Slice Std.U8))) := rfl

end TcpEffect
