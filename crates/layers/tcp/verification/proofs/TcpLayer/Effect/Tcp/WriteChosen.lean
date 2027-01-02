import FictionetLayerTcp.Groups.Tcp_take_owed
import FictionetLayerTcp.Groups.Tcp_write_chosen
import FictionetLayerTcp.Groups.Tcp_write_reset

/-! # `Tcp::write_chosen`, the one place proofs read it

Writes the segment `choose` chose into `out`, as long as it said, and
records that it went.

`Tcp.write_chosen_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.write_chosen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::write_chosen` as the translation writes it. -/
theorem Tcp.write_chosen_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (out : Slice Std.U8) :
    fictionet_layer_tcp.Tcp.write_chosen memoryMemoryInst self now out =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      match self1.prepared with
      | Prepared.Nothing => ok (self1, out)
      | Prepared.Reset =>
        let (self2, out1) ← Tcp.write_reset memoryMemoryInst self1 out
        ok ({ self2 with reply_last := true, prepared := Prepared.Nothing }, out1)
      | Prepared.Row row =>
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self1.rows row
        let (t, out1) ←
          match o with
          | none => let t1 := row_mut_back none
                    ok (t1, out)
          | some conn =>
            do
            let (b, out2) ←
              output.Conn.write
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn
                self1.built out
            if b
            then
              let i ← if now1 > conn.now
                        then ok now1
                        else ok conn.now
              let conn1 ←
                output.Conn.sent
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  { conn with now := i } self1.built now1
              let t1 := row_mut_back (some conn1)
              ok (t1, out2)
            else let t1 := row_mut_back o
                 ok (t1, out2)
        let next ← row + 1#usize
        let i ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            t
        if next < i
        then
          ok ({ self1 with rows := t, reply_last := false, turn := next, prepared := Prepared.Nothing },
            out1)
        else
          ok
            ({ self1 with rows := t, reply_last := false, turn := 0#usize, prepared := Prepared.Nothing
             }, out1)
      ) : Result ((Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) × (Slice Std.U8))) := rfl

end TcpEffect
