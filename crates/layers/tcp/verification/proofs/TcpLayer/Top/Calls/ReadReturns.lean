import TcpLayer.Lemmas.Data.Recv.ReadTaken
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RowsKept

/-! # A RECEIVE in place returns -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s t : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- `read_recv_at` returns, at every place and whatever room it is given, also before the host has its device MTU. -/
theorem read_recv_at_returns (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (set : Tcp.set_device_mtu mem t deviceMtu = ok s) (now : U64) (place : Usize) (out : Slice U8) :
    ∃ answer t' filled, stream.Tcp.read_recv_at mem t now place out = ok (answer, t', filled) := by
  cases Library.ok_inj set
  obtain ⟨found, back, read, select⟩ := laws.rows.1 t.rows place
  by_cases gone : ∀ row, found = some row → row.orphaned = true
  · exact ⟨_, _, _, read_recv_at_absent select gone out⟩
  obtain ⟨row, rfl, owned⟩ : ∃ row, found = some row ∧ row.orphaned = false := by
    simpa only [not_forall, exists_prop, Bool.not_eq_true] using gone
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · exact ⟨_, _, _, read_recv_at_nothing select owned (UScalar.eq_of_val_eq zero) out⟩
  by_cases room : out.length = 0
  · exact ⟨_, _, _, read_recv_at_no_room select owned unread room⟩
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨window, scale⟩ := TcpLayerTopDataRecv.receive_row rows.rows slot
  obtain ⟨_, _, _, ran, -⟩ := TcpLayerTopDataRecv.read_taken laws t now select owned unread room
    ((rows.rows.slot_wf _ row slot).recv_wf (LetGo.not_of_held owned)) window scale
  exact ⟨_, _, _, ran⟩

end TcpTop
