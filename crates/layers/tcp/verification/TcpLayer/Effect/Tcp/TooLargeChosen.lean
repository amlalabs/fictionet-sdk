import FictionetLayerTcp.Groups.output_Conn_refused_after_sent
import FictionetLayerTcp.Groups.Tcp_too_large_chosen
import FictionetLayerTcp.Groups.Tcp_unsent_chosen

/-! # `Tcp::too_large_chosen`, the one place proofs read it

IP refused the segment `choose` chose as larger than the path to its
destination carries. The limit supplies the segment size or the path MTU
(RFC 1191 section 6.4 and
RFC 8201 section 5.4: TCP uses the PMTU IP holds for the destination,
however IP learned it; RFC 9293 section 3.7.1: `MMS_S` is the path's MTU
less the IP header). The row's send MSS is recomputed from the typed limit. When that
lowers it, the segment is chosen again at the new size, as after
`Sending::Later`: nothing of it was sent, so SND.NXT stays (RFC 9293 section
3.3.1), and the clock is stepped to `now`. Otherwise the refusal is taken as `unsent_chosen` takes it.

`Tcp.too_large_chosen_eq` states the call as the translation writes it. It
is the only proof that unfolds `fictionet_layer_tcp.Tcp.too_large_chosen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::too_large_chosen` as the translation writes it. -/
theorem Tcp.too_large_chosen_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (limit : icmp.Limit) :
    fictionet_layer_tcp.Tcp.too_large_chosen memoryMemoryInst self now limit =
      ((do
      match self.prepared with
      | Prepared.Nothing => Tcp.unsent_chosen memoryMemoryInst self now
      | Prepared.Reset => Tcp.unsent_chosen memoryMemoryInst self now
      | Prepared.Row row =>
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self.rows row
        match o with
        | none =>
          let t := row_mut_back none
          Tcp.unsent_chosen memoryMemoryInst { self with rows := t } now
        | some conn =>
          let conn1 ←
            icmp.Conn.limit_segment
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn limit 0#u16
              0#u16
          if conn1.incarnation.agreed.send_mss < conn.incarnation.agreed.send_mss
          then
            let t := row_mut_back (some conn1)
            let (_, self1) ←
              Tcp.step_clock memoryMemoryInst
                { self with rows := t, prepared := Prepared.Nothing } now
            ok self1
          else
            let t := row_mut_back (some conn1)
            Tcp.unsent_chosen memoryMemoryInst { self with rows := t } now
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
