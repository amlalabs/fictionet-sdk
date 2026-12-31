import TcpLayer.Top.Calls.IoAnswersCore

/-! # The buffers of a row are short enough for a window -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (TcpHostConfig rowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {l : List TcpLayerTopJoin.TcpSettleEv} {h : List TcpLayerTopJoin.LayerEvSettle}

/-- Neither buffer is longer than half the address space. -/
theorem row_sizes_of_rel (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {slot : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row)) :
    (rowPlaces mem s.rows slot.val).receive_bytes.val ≤ Usize.max / 2 ∧
      (rowPlaces mem s.rows slot.val).send_bytes.val ≤ Usize.max / 2 := by
  obtain ⟨send, receive, -⟩ := row_wf_of_rel rel read
  rw [TcpLayerTopStart.rowPlaces_of_read laws read]
  exact ⟨(Slice.len_val _).trans_le receive.1, (Slice.len_val _).trans_le send.1⟩

end TcpTop
