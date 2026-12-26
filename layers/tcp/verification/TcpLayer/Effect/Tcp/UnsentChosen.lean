import FictionetLayerTcp.Groups.output_Conn_refused_after_sent
import FictionetLayerTcp.Groups.Tcp_unsent_chosen

/-! # `Tcp::unsent_chosen`, the one place proofs read it

The segment `choose` chose can never go: IP answered its SEND with an error
(RFC 1122 3.4). It is recorded as sent, as one lost on the way: a reset is
not owed again (RFC 9293 3.10.7.1 answers the next segment), and a row's
segment goes again on its retransmission timer, which gives up as the
connection's timeouts say (RFC 9293 3.8.3, R2).

`Tcp.unsent_chosen_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.unsent_chosen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::unsent_chosen` as the translation writes it. -/
theorem Tcp.unsent_chosen_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.unsent_chosen memoryMemoryInst self now =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      match self1.prepared with
      | Prepared.Nothing => ok self1
      | Prepared.Reset =>
        let (_, self2) ← Tcp.take_owed memoryMemoryInst self1
        ok { self2 with prepared := Prepared.Nothing }
      | Prepared.Row row =>
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self1.rows row
        let t ←
          match o with
          | none => ok (row_mut_back none)
          | some conn =>
            do
            let i ← if now1 > conn.now
                      then ok now1
                      else ok conn.now
            let conn1 ←
              output.Conn.sent
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                { conn with now := i, incarnation := { conn.incarnation with wait_v6 := 0#u128 } }
                self1.built now1
            let conn2 ←
              output.Conn.refused_after_sent
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn1
                self1.built.plan
            ok (row_mut_back (some conn2))
        let next ← row + 1#usize
        let i ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            t
        if next < i
        then
          ok { self1 with rows := t, turn := next, prepared := Prepared.Nothing }
        else
          ok
            { self1 with rows := t, turn := 0#usize, prepared := Prepared.Nothing }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
