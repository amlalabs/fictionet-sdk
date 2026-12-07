import FictionetLayerTcp.Groups.Tcp_choose_len_loop0

/-! # `Tcp::choose`, the one place proofs read it

`Tcp.choose_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.choose`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::choose` as the translation writes it. -/
theorem Tcp.choose_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.choose memoryMemoryInst self now =
      ((do
      let (o, self1) ← Tcp.choose_len memoryMemoryInst self now
      match o with
      | none => ok (none, self1)
      | some len =>
        match self1.prepared with
        | Prepared.Nothing => ok (none, self1)
        | Prepared.Reset =>
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              self1.owed
          let o1 ← Slice.index_usize s self1.owed_start
          ok (some (len, o1.ends.network), self1)
        | Prepared.Row «at» =>
          let o1 ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              self1.rows «at»
          match o1 with
          | none => ok (none, self1)
          | some row => ok (some (len, row.incarnation.ends.network), self1)
      ) : Result ((Option (Std.Usize × fictionet_proto_tcp.segment.Network)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
