import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckQuiet
import StackProofs.Lemmas.StandardMessages

/-! # Native scheduling of the reverse FIN after the first ACK's writeback -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- The real first pass clears the owed marker in the acknowledged client
row, then proceeds with the preserved server and listener. -/
theorem loopback_fin_ack_prepare_normalize (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (owes : client.owes = true)
    (owedLen : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8) (turn : host.turn = 1#usize)
    (fields : LoopbackFinWaitTwoQuietFields client) :
    let quietClient : LoopbackTcpRow := { client with owes := false }
    let quietHost : AppVecTcpHost := { host with rows := loopbackTcpRowsOf server quietClient extra }
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory quietHost 0#u64 := by
  let quietClient : LoopbackTcpRow := { client with owes := false }
  let quietHost : AppVecTcpHost := { host with rows := loopbackTcpRowsOf server quietClient extra }
  have quietAt : quietHost.rows.slice.val[(1#usize).val]? = some quietClient := by cases extra <;> rfl
  have quiet := loopback_tcp_row_prepare_quiet_at quietHost quietClient 1#usize quietAt
    (loopback_restore_tcp_row quietHost.rows 1#usize quietClient quietAt) clock fields.wake rfl
  have skip := loopback_native_fin_wait_two_skip host server client extra rows clock owes fields
  exact loopback_prepare_with_client_skip host quietHost server client quietClient extra rows rfl
    owedLen owedLen deferred deferred turn turn skip quiet

#print axioms loopback_fin_ack_prepare_normalize
end StackGlue.Poll
