import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare

/-! # `Tcp::prepare`, the one place proofs read it

`Tcp.layer_prepare_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::prepare` as the translation writes it. -/
theorem Tcp.layer_prepare_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare memoryMemoryInst self now =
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
          let requested ← send_of_owed o1 len
          ok (some { len, requested, least := 0#usize }, self1)
        | Prepared.Row «at» =>
          let o1 ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              self1.rows «at»
          match o1 with
          | none => ok (none, self1)
          | some row =>
            let i ← lift (row.incarnation.cold_mask &&& conn.COLD_TX)
            let (b, (tos, hop_limit)) ←
              if i != 0#u8
              then
                do
                let p ←
                  tx_ip_fields
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
                    self1.built.plan
                ok (self1.built, p)
              else ok (self1.built, (0#u8, none))
            let requested ←
              send_of_with row.incarnation.ends.network len tos hop_limit
            ok (some { len, requested, least := 0#usize },
              { self1 with built := b })
      ) : Result ((Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend Std.U32 Unit))) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
