import FictionetLayerTcp.Groups.output_Conn_arm_deferred_first
import FictionetLayerTcp.Groups.Tcp_deferred_chosen
import FictionetLayerTcp.Groups.alive_Conn_put_off
import FictionetLayerTcp.Groups.output_Conn_start_wait

/-! # `Tcp::deferred_chosen`, the one place proofs read it

The segment `choose` chose cannot go yet: the layer below answered
`Sending::Later` at `now`. Marks that row (or the owed reset it chose) deferred
at `now` until time advances or `Layer::unblocked` fires, so `earliest`
stops returning `0` while the layer below resolves and `turn` advances so
other rows can still send. At the clock's ceiling (`now >= FAR - 1`)
no later time comes to wait for, so the owed reset it chose is dropped as
one the layer below refused (`Tcp::unsent_chosen`).

`Tcp.deferred_chosen_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.deferred_chosen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::deferred_chosen` as the translation writes it. -/
theorem Tcp.deferred_chosen_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.deferred_chosen memoryMemoryInst self now =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      match self1.prepared with
      | Prepared.Nothing => ok self1
      | Prepared.Reset =>
        let i ← seq.FAR - 1#u64
        if now1 < i
        then
          let i1 ← Tcp.chosen_owed memoryMemoryInst self1
          let i2 ← lift (self1.deferred_mask ||| DEFERRED_OWED)
          ok
            {
              self1
                with
                owed_behind := i1,
                prepared := Prepared.Nothing,
                deferred_mask := i2,
                deferred_at := now1
            }
        else
          let (_, self2) ← Tcp.take_owed memoryMemoryInst self1
          ok { self2 with reply_last := true, prepared := Prepared.Nothing }
      | Prepared.Row row =>
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self1.rows row
        let (t, b) ←
          match o with
          | none => let t1 := row_mut_back none
                    ok (t1, self1.built)
          | some c =>
            do
            let c1 ←
              output.Conn.arm_deferred_first
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c
                self1.built.plan now1
            let c2 ←
              output.Conn.start_wait
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c1
            let c3 ←
              alive.Conn.put_off
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c2 true
            let t1 := row_mut_back (some { c3 with owes := false })
            ok (t1, self1.built)
        let i ← lift (self1.deferred_mask ||| DEFERRED_ROWS)
        let next ← row + 1#usize
        let i1 ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            t
        if next < i1
        then
          ok
            {
              self1
                with
                rows := t,
                turn := next,
                prepared := Prepared.Nothing,
                built := b,
                deferred_mask := i,
                deferred_at := now1
            }
        else
          ok
            {
              self1
                with
                rows := t,
                turn := 0#usize,
                prepared := Prepared.Nothing,
                built := b,
                deferred_mask := i,
                deferred_at := now1
            }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
