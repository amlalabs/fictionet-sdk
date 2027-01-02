import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Join.RowsKept

/-! # What the host's invariant gives of a row's send buffer, and of a RECEIVE -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : _} {h : _}

/-- A row holds no more octets to send than its memory has, also when it gave its memory back. -/
theorem unsent_fits (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length := by
  obtain ⟨_, reads, ⟨rows, _⟩, notBefore, -⟩ := inv.witness
  have wf := rows.slot_wf i row slot
  by_cases gone : LetGo row
  · rw [TcpLayerTopCloseArriveCommon.letGo_empty reads rows notBefore slot gone]
    exact Nat.zero_le _
  · exact (wf.send_wf gone).stored ▸ wf.send_ring.2.1

/-- A RECEIVE returns, for every name. -/
theorem receive_returns (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) :
    ∃ r, Tcp.host_call mem s now (.ReceiveRead nm count) = ok r := by
  obtain ⟨_, _, ⟨rows, _⟩, _⟩ := inv.witness
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok]
  obtain ⟨_, _, ran, _⟩ := TcpLayerTopDataUser.tcp_host_receive_spec mem laws
    { s with clock := TcpLayerStepClock.effNow s now } (TcpLayerStepClock.effNow s now) nm count fun row read =>
      have slot := TcpLayerTopJoin.slotSome_of_read laws (rows.count_ok.imp fun _ => And.left) read
      ⟨fun own => (rows.slot_wf nm.row row slot).recv_wf (LetGo.not_of_held own.2), TcpLayerTopDataRecv.receive_row rows slot⟩
  exact ⟨_, ran⟩

end TcpTop
