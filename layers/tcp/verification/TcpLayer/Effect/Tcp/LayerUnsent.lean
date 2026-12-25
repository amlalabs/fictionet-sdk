import TcpLayer.Effect.Tcp.PreparedIsRow
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_unsent

/-! # `Tcp::unsent`, the one place proofs read it

`Tcp.layer_unsent_eq` states the call. The host can get a route or the source
address at any time, so a row's segment refused for want of one is put off, as
one the layer below answers "later" for. It is the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::unsent`, by the refusal. -/
theorem Tcp.layer_unsent_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (why : fictionet_interface_datagrams.SendRefusal) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent memoryMemoryInst self now why =
      match why with
      | .TooLarge limit => Tcp.too_large_chosen memoryMemoryInst self now (.Segment limit)
      | .Arguments | .NoRoute =>
        match self.prepared with
        | .Row _ => Tcp.deferred_chosen memoryMemoryInst self now
        | .Nothing | .Reset => Tcp.unsent_chosen memoryMemoryInst self now
      | .LocalNetwork => Tcp.unsent_chosen memoryMemoryInst self now
      | .AddressUnreachable6 => (do
        let (rows, prepared, reports) ←
          match self.prepared with
          | .Nothing => ok (self.rows, Prepared.Nothing, self.reports_owed)
          | .Reset => ok (self.rows, Prepared.Reset, self.reports_owed)
          | .Row row => do
            let (slot, put) ←
              memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows row
            let (rows, reports) ←
              match slot with
              | none => ok (put none, self.reports_owed)
              | some conn => do
                let conn ← icmp.Conn.resolution_failed_v6
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn
                ok (put (some conn), self.reports_owed || conn.reports.pending)
            ok (rows, self.prepared, reports)
        Tcp.unsent_chosen memoryMemoryInst
          { self with rows := rows, prepared := prepared, reports_owed := reports } now) := by
  cases why with
  | Arguments | NoRoute =>
    obtain ⟨isRow, read, iff⟩ := Tcp.prepared_is_row_spec memoryMemoryInst self
    unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    simp only [read, bind_ok]
    cases chosen : self.prepared <;> simp_all
  | _ => rfl

end TcpEffect
