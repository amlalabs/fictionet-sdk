import FictionetLayerTcp.Groups.Tcp_row_reusable

/-! # `Tcp::row_reusable`, the one place proofs read it

Checks whether row `at` can be reused for a new OPEN (a generation left to
give, no unread upward report, and any pending abort reset can be flushed
into `self.owed`).

`Tcp.row_reusable_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.row_reusable`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::row_reusable` as the translation writes it. -/
theorem Tcp.row_reusable_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.row_reusable memoryMemoryInst self «at» =
      ((do
      let o ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          self.rows «at»
      match o with
      | none => ok false
      | some row =>
        if (self.generation = core.num.U64.MAX) || row.reports.pending
        then ok false
        else
          let b ←
            match row.reset with
            | conn.Reset.None => ok true
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok false
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              self.owed
          let i := Slice.len s
          if (¬ b) && (self.owed_len >= i)
          then ok false
          else ok true
      ) : Result Bool) := rfl

end TcpEffect
