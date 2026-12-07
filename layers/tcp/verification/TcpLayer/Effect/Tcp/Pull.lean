import FictionetLayerTcp.Groups.Tcp_take_owed

/-! # `Tcp::pull`, the one place proofs read it

Chooses the next segment and writes it into the start of `out`. Its length
and addresses, or `None` when nothing is owed or `out` is too short.

`Tcp.pull_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.pull`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::pull` as the translation writes it. -/
theorem Tcp.pull_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (out : Slice Std.U8) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.pull memoryMemoryInst self out now =
      ((do
      let (o, self1) ← Tcp.choose memoryMemoryInst self now
      match o with
      | none => ok (none, self1, out)
      | some p =>
        let (len, _) := p
        let i := Slice.len out
        if i < len
        then ok (none, { self1 with prepared := Prepared.Nothing }, out)
        else
          let (s, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
              { «end» := len }
          let (self2, s1) ← Tcp.write_chosen memoryMemoryInst self1 now s
          let out1 := index_mut_back s1
          ok (o, self2, out1)
      ) : Result ((Option (Std.Usize × fictionet_proto_tcp.segment.Network)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) × (Slice Std.U8))) := rfl

end TcpEffect
