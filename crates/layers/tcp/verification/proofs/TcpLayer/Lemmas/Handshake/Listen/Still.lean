import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFinNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec

/-! # A listener has nothing to send

A row in LISTEN and a row that just accepted a SYN hold no text and no FIN, so nothing on them starts to wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

theorem listener_still {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs l} {at_ : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s at_ row)
    (listens : row.state = .Listen) :
    row.send_buffer.len = 0#usize ∧ row.incarnation.send.fin = .None :=
  ⟨(rows.slot_wf at_ row slot).unconnected_empty.listen listens, ((rows.pre_sync_clean at_ row slot).2.1 listens).1⟩

theorem accepted_still (laws : TcpStorageLaws mem) {row accepted : conn.Conn Bf Rn} {mss : Option U16}
    {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row mss ws sack seg ends now mtu = ok accepted) :
    accepted.send_buffer.len = 0#usize ∧ accepted.incarnation.send.fin = .None := by
  obtain ⟨_, run', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec _ _ _ _ (bufLaw laws) row mss ws sack seg ends now mtu
  cases Library.ok_inj (run.symm.trans run')
  exact ⟨empty, TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_send_fin_none run⟩

end TcpLayerListenMtu
